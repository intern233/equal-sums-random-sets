#!/usr/bin/env python3
"""Release verifier for the EqualSumsRandomSets Lean 4 formalization.

Checks:
  1. Source inventory (all project .lean files, exact byte sizes, SHA-256 hashes,
     direct project imports, acyclicity, and 100% reachability from `EqualSumsRandomSets`).
  2. Pinned toolchain (`leanprover/lean4:v4.33.1`) and Mathlib revision
     (`0df444a360eaa60ab8c11dca51a86af692955474`).
  3. Comment- and string-stripped lexical scan across all project `.lean` files
     confirming zero occurrences of `sorry`, `admit`, `axiom`, `native_decide`,
     `unsafe`, `opaque`, `partial`, `implemented_by`, and `extern`.
  4. Strict Lean build (`lake --wfail build EqualSumsRandomSets`) unless `--skip-build`.
  5. Independent kernel gate (`lake env lean -DwarningAsError=true tools/FinalAudit.lean`)
     verifying the negative control, all 23 closed headline theorem types, and 100%
     module-ownership axiom auditing restricted strictly to
     `[propext, Classical.choice, Quot.sound]`.
"""
from __future__ import annotations

import argparse
from datetime import datetime, timezone
import hashlib
import json
import os
from pathlib import Path
import re
import subprocess
import sys
import time

ROOT = Path(__file__).resolve().parents[1]
TOOLCHAIN = "leanprover/lean4:v4.33.1"
MATHLIB_REV = "0df444a360eaa60ab8c11dca51a86af692955474"
FORBIDDEN_TOKENS = (
    "sorry",
    "admit",
    "axiom",
    "native_decide",
    "unsafe",
    "opaque",
    "partial",
    "implemented_by",
    "extern",
)
FORBIDDEN_RE = re.compile(r"\b(" + "|".join(FORBIDDEN_TOKENS) + r")\b")


def utc() -> str:
    return datetime.now(timezone.utc).isoformat()


def sha256_file(path: Path) -> str:
    digest = hashlib.sha256()
    with path.open("rb") as f:
        for chunk in iter(lambda: f.read(1024 * 1024), b""):
            digest.update(chunk)
    return digest.hexdigest()


def require(cond: bool, msg: str) -> None:
    if not cond:
        raise ValueError(msg)


def strip_comments_and_strings(text: str) -> str:
    """Strip Lean nested block comments `/- ... -/`, line comments `-- ...`,
    and string literals `\"...\"` while preserving newlines."""
    out: list[str] = []
    i = 0
    n = len(text)
    depth = 0
    in_str = False
    while i < n:
        ch = text[i]
        if depth > 0:
            if text.startswith("/-", i):
                depth += 1
                i += 2
            elif text.startswith("-/", i):
                depth -= 1
                i += 2
            else:
                if ch == "\n":
                    out.append("\n")
                i += 1
        elif in_str:
            if ch == "\\" and i + 1 < n:
                i += 2
            elif ch == '"':
                in_str = False
                out.append(" ")
                i += 1
            else:
                if ch == "\n":
                    out.append("\n")
                i += 1
        else:
            if text.startswith("/-", i):
                depth = 1
                out.append(" ")
                i += 2
            elif text.startswith("--", i):
                while i < n and text[i] != "\n":
                    i += 1
            elif ch == '"':
                in_str = True
                out.append(" ")
                i += 1
            else:
                out.append(ch)
                i += 1
    return "".join(out)


def header_imports(path: Path) -> list[str]:
    imports: list[str] = []
    depth = 0
    with path.open(encoding="utf-8") as stream:
        for raw in stream:
            i = 0
            visible: list[str] = []
            while i < len(raw):
                if raw.startswith("/-", i):
                    depth += 1
                    i += 2
                elif depth and raw.startswith("-/", i):
                    depth -= 1
                    i += 2
                elif depth:
                    i += 1
                elif raw.startswith("--", i):
                    break
                else:
                    visible.append(raw[i])
                    i += 1
            line = "".join(visible).strip()
            if not line or line in {"prelude", "module"}:
                continue
            m = re.fullmatch(r"(?:public\s+)?import\s+(?:all\s+)?(.+)", line)
            if not m:
                break
            imports.extend(m.group(1).split())
    return imports


def discover_project_files(root: Path = ROOT) -> list[str]:
    rels: set[str] = set()
    if (root / "EqualSumsRandomSets.lean").exists():
        rels.add("EqualSumsRandomSets.lean")
    pkg = root / "EqualSumsRandomSets"
    if pkg.is_dir():
        for p in pkg.rglob("*.lean"):
            rels.add(p.relative_to(root).as_posix())
    return sorted(rels)


def generate_inventory(root: Path = ROOT) -> dict:
    rels = discover_project_files(root)
    source_files: dict[str, dict] = {}
    graph: dict[str, list[str]] = {}
    total_bytes = 0
    total_lines = 0
    for rel in rels:
        path = root / rel
        raw = path.read_bytes()
        nbytes = len(raw)
        nlines = raw.count(b"\n") + (0 if raw.endswith(b"\n") or nbytes == 0 else 1)
        mod = rel.removesuffix(".lean").replace("/", ".")
        proj_imports = [
            name
            for name in header_imports(path)
            if name == "EqualSumsRandomSets" or name.startswith("EqualSumsRandomSets.")
        ]
        proj_imports = list(dict.fromkeys(proj_imports))
        source_files[rel] = {
            "module": mod,
            "bytes": nbytes,
            "lines": nlines,
            "sha256": hashlib.sha256(raw).hexdigest(),
            "project_imports": proj_imports,
        }
        graph[mod] = proj_imports
        total_bytes += nbytes
        total_lines += nlines

    # Check 100% reachability from entrypoint
    covered: set[str] = set()
    stack = ["EqualSumsRandomSets"]
    while stack:
        m = stack.pop()
        require(m in graph, f"Unknown project import: {m}")
        if m in covered:
            continue
        covered.add(m)
        stack.extend(graph[m])
    require(covered == set(graph), f"Unreachable modules: {sorted(set(graph) - covered)}")

    # Check acyclicity (Kahn / DFS)
    state: dict[str, int] = {}
    def dfs(u: str) -> None:
        state[u] = 1
        for v in graph[u]:
            require(state.get(v, 0) != 1, f"Import cycle involving {u} -> {v}")
            if state.get(v, 0) == 0:
                dfs(v)
        state[u] = 2
    for m in sorted(graph):
        if state.get(m, 0) == 0:
            dfs(m)

    inv = {
        "entrypoint": "EqualSumsRandomSets",
        "toolchain": TOOLCHAIN,
        "mathlib_revision": MATHLIB_REV,
        "module_count": len(source_files),
        "total_source_bytes": total_bytes,
        "total_source_lines": total_lines,
        "source_files": source_files,
    }
    inv_path = root / "docs" / "source_inventory.json"
    inv_path.parent.mkdir(parents=True, exist_ok=True)
    inv_path.write_text(json.dumps(inv, indent=2) + "\n", encoding="utf-8")
    return inv


def scan_forbidden_tokens(root: Path = ROOT) -> dict:
    hits: list[dict] = []
    files = discover_project_files(root)
    for rel in files:
        text = (root / rel).read_text(encoding="utf-8")
        cleaned = strip_comments_and_strings(text)
        for lineno, line in enumerate(cleaned.splitlines(), start=1):
            for m in FORBIDDEN_RE.finditer(line):
                hits.append({"file": rel, "line": lineno, "token": m.group(1)})
    return {"files_scanned": len(files), "forbidden_tokens": list(FORBIDDEN_TOKENS), "hits": hits}


def source_preflight(root: Path = ROOT) -> dict:
    inv_path = root / "docs" / "source_inventory.json"
    require(inv_path.exists(), f"Missing inventory: {inv_path}")
    inv = json.loads(inv_path.read_text(encoding="utf-8"))
    sources = inv["source_files"]
    actual = set(discover_project_files(root))
    require(actual == set(sources), "Inventory and actual project source files differ")

    graph: dict[str, list[str]] = {}
    total_bytes = 0
    for rel, expected in sources.items():
        path = root / rel
        require(path.resolve().is_relative_to(root.resolve()), "Source path escapes repo")
        require(path.stat().st_size == expected["bytes"], f"Size mismatch: {rel}")
        require(sha256_file(path) == expected["sha256"], f"SHA-256 mismatch: {rel}")
        mod = rel.removesuffix(".lean").replace("/", ".")
        require(mod == expected["module"], f"Module mismatch: {rel}")
        imports = [
            name
            for name in header_imports(path)
            if name == "EqualSumsRandomSets" or name.startswith("EqualSumsRandomSets.")
        ]
        require(set(imports) == set(expected["project_imports"]), f"Imports mismatch: {rel}")
        graph[mod] = list(dict.fromkeys(imports))
        total_bytes += expected["bytes"]

    require(len(graph) == inv["module_count"], "Module count mismatch")
    require(total_bytes == inv["total_source_bytes"], "Total bytes mismatch")

    covered: set[str] = set()
    stack = [inv["entrypoint"]]
    while stack:
        m = stack.pop()
        require(m in graph, f"Unknown import: {m}")
        if m in covered:
            continue
        covered.add(m)
        stack.extend(graph[m])
    require(covered == set(graph), "Entrypoint does not cover all modules")

    require((root / "lean-toolchain").read_text(encoding="utf-8").strip() == TOOLCHAIN,
            "Unexpected lean-toolchain")
    manifest = json.loads((root / "lake-manifest.json").read_text(encoding="utf-8"))
    mathlib = [p for p in manifest["packages"] if p["name"] == "mathlib"]
    require(len(mathlib) == 1 and mathlib[0]["rev"] == MATHLIB_REV,
            "Unexpected mathlib revision")

    scan = scan_forbidden_tokens(root)
    require(len(scan["hits"]) == 0, f"Forbidden tokens detected: {scan['hits'][:5]}")

    return {
        "module_count": len(graph),
        "total_source_bytes": total_bytes,
        "total_source_lines": inv["total_source_lines"],
        "inventory_sha256": sha256_file(inv_path),
        "lakefile_toml_sha256": sha256_file(root / "lakefile.toml"),
        "lake_manifest_sha256": sha256_file(root / "lake-manifest.json"),
        "final_audit_sha256": sha256_file(root / "tools" / "FinalAudit.lean"),
        "toolchain": TOOLCHAIN,
        "mathlib_revision": MATHLIB_REV,
        "forbidden_token_hits": 0,
    }


def main() -> int:
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--generate-inventory", action="store_true",
                        help="Generate docs/source_inventory.json and exit")
    parser.add_argument("--jobs", type=int, default=4,
                        help="LEAN_NUM_THREADS value (default: 4)")
    parser.add_argument("--skip-build", action="store_true",
                        help="Skip `lake --wfail build EqualSumsRandomSets`")
    parser.add_argument("--write-validation", type=Path, default=None,
                        help="Write validation receipt JSON to this path")
    args = parser.parse_args()

    if args.generate_inventory:
        inv = generate_inventory(ROOT)
        print(f"Generated docs/source_inventory.json ({inv['module_count']} modules, "
              f"{inv['total_source_lines']} lines, {inv['total_source_bytes']} bytes)")
        return 0

    env = os.environ.copy()
    env["LEAN_NUM_THREADS"] = str(args.jobs)

    receipt: dict = {
        "start_utc": utc(),
        "toolchain": TOOLCHAIN,
        "mathlib_revision": MATHLIB_REV,
        "runtime_workers": args.jobs,
        "skip_build": args.skip_build,
        "verifier_sha256": sha256_file(Path(__file__)),
        "checks": [],
    }
    try:
        receipt["git_head"] = subprocess.check_output(
            ["git", "rev-parse", "HEAD"], cwd=ROOT, stderr=subprocess.DEVNULL, text=True
        ).strip()
    except (OSError, subprocess.CalledProcessError):
        receipt["git_head"] = None

    failed = False
    try:
        receipt["sources"] = source_preflight(ROOT)
        print("RELEASE_SOURCE_PREFLIGHT_PASSED", flush=True)
    except Exception as err:
        receipt["preflight_error"] = f"{type(err).__name__}: {err}"
        failed = True
        print("RELEASE_SOURCE_PREFLIGHT_FAILED:", err, flush=True)

    def run_step(label: str, cmd: list[str], required_markers: list[str]) -> str:
        nonlocal failed
        t0 = time.monotonic()
        proc = subprocess.run(cmd, cwd=ROOT, env=env, stdout=subprocess.PIPE,
                              stderr=subprocess.STDOUT, text=True)
        elapsed = round(time.monotonic() - t0, 2)
        out = proc.stdout
        markers_ok = all(m in out for m in required_markers)
        ok = (proc.returncode == 0) and markers_ok
        rec = {
            "name": label,
            "command": cmd,
            "exit_code": proc.returncode,
            "status": "passed" if ok else "failed",
            "seconds": elapsed,
            "required_markers_present": markers_ok,
        }
        receipt["checks"].append(rec)
        if not ok:
            failed = True
            print(f"{label}: FAILED (exit {proc.returncode})", flush=True)
            print(out[-4000:], flush=True)
        else:
            print(f"{label}: passed ({elapsed}s)", flush=True)
        return out

    if not failed:
        ver_out = run_step("LeanVersion", ["lake", "env", "lean", "--version"], ["4.33.1"])
        receipt["lean_version"] = ver_out.strip()
        if not args.skip_build:
            run_step("StrictBuild", ["lake", "--wfail", "build", "EqualSumsRandomSets"], [])
        audit_out = run_step(
            "FinalAudit",
            ["lake", "env", "lean", "-DwarningAsError=true", "tools/FinalAudit.lean"],
            ["FINAL_AUDIT_NEGATIVE_CONTROL_PASSED", "OWNED_AXIOM_AUDIT_PASSED", "FINAL_AUDIT_PASSED"],
        )
        m_own = re.search(r"OWNED_AXIOM_AUDIT_PASSED modules=(\d+) declarations=(\d+)", audit_out)
        if m_own:
            receipt["audited_modules"] = int(m_own.group(1))
            receipt["audited_declarations"] = int(m_own.group(2))
        m_thm = re.findall(r"FINAL_AUDIT_CLOSED_TYPE_CHECKED:", audit_out)
        receipt["headline_closed_theorems_checked"] = len(m_thm)
        receipt["allowed_axioms"] = ["propext", "Classical.choice", "Quot.sound"]

        try:
            require(source_preflight(ROOT) == receipt["sources"],
                    "Source tree changed during verification")
            receipt["final_source_integrity"] = "passed"
        except Exception as err:
            failed = True
            receipt["final_source_integrity"] = f"failed: {err}"

    receipt["finished_utc"] = utc()
    receipt["exit_code"] = 1 if failed else 0
    receipt["status"] = "failed" if failed else "passed"

    if args.write_validation is not None:
        out_path = args.write_validation if args.write_validation.is_absolute() else ROOT / args.write_validation
        out_path.parent.mkdir(parents=True, exist_ok=True)
        out_path.write_text(json.dumps(receipt, indent=2) + "\n", encoding="utf-8")
        print(f"Wrote validation receipt to {out_path}", flush=True)

    print("RELEASE_VERIFICATION_PASSED" if not failed else "RELEASE_VERIFICATION_FAILED", flush=True)
    return receipt["exit_code"]


if __name__ == "__main__":
    sys.exit(main())
