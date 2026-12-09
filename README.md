# Disproof of the Ford–Green–Koukoulopoulos conjecture and bounds on equal sums in random sets

**English** | [简体中文](README.zh-CN.md)

This repository contains the paper *Disproof of the Ford–Green–Koukoulopoulos conjecture and bounds on equal sums in random sets* and its complete Lean 4 formalization.

All 23 closed headline theorems in [EqualSumsRandomSets.lean](EqualSumsRandomSets.lean)—including the disproof of Ford–Green–Koukoulopoulos (*Invent. Math.* **232** (2023), Conjecture 1), existence of the limit $\zeta = \lim_{k\to\infty}\frac{\log k}{\log(1/\beta_k)}$, the strict bounds $0.3554943 < \zeta \le 193/500 = 0.386$ and $\beta_k \le k^{-500/193}$, the clipped-bin counterexample to FGK (5.24) and complete-bin strict-entropy repair, and unconditional exponential tail, tightness, small fractional moment, and $\mathbb E[\log\Delta]$ upper bounds for typical integers $\Delta(n)$, uniform permutations $\Delta_{\mathrm{cyc}}(\pi)$, and monic finite-field polynomials $\Delta_q(f)$—compile cleanly under strict `-DwarningAsError=true` settings across all 101 modules (59,947 source lines, 9,631 audited declarations) and reduce strictly to Lean's three standard axioms `propext`, `Classical.choice`, and `Quot.sound`. [Formalization status and validation record](docs/FORMALIZATION_STATUS.md)

## Background and paper

Ford, Green, and Koukoulopoulos (*Equal sums in random sets and the concentration of divisors*, *Inventiones mathematicae* **232** (2023), 1027–1160, [DOI](https://doi.org/10.1007/s00222-022-01177-y)) studied the random set $\mathcal A \subseteq \mathbb N^+$ in which each positive integer $a \ge 1$ is included independently with probability $1/a$, defined $\beta_k$ as the threshold exponent $c \in (0,1)$ below which $\mathcal A \cap [D^c, D]$ asymptotically almost surely contains $k$ distinct subsets with equal sums, proved $\liminf_{k\to\infty}\frac{\log k}{\log(1/\beta_k)} \ge \eta = 0.3533227727\ldots$, and conjectured in **Conjecture 1** (p. 1032) that $\lim_{k\to\infty}\frac{\log k}{\log(1/\beta_k)} = \eta$.

| File | Contents |
| --- | --- |
| [Paper PDF](paper/equal-sums-random-sets.pdf) | Complete English manuscript with proofs and Appendix A Lean 4 alignment (32 pages) |
| [LaTeX source](paper/equal-sums-random-sets.tex) | Source of the English manuscript |

## Main statements and scope

All declarations below reside in the `EqualSumsRandomSets` namespace and are exported as closed named propositions in [EqualSumsRandomSets.lean](EqualSumsRandomSets.lean).

| Paper statement | Formal declaration | Scope |
| --- | --- | --- |
| Theorem 1.2 (Disproof of Conjecture 1, limit existence, and global upper bound) | `FGKConjecture1`, `main_not_FGK_conjecture1`, `main_disproof_FGK_conjecture1`, `main_beta_upper_bound` | Unconditional: $\zeta$ exists, $0.3554943 < \zeta \le 193/500 = 0.386$, $\eta < \zeta$, and $\beta_k \le k^{-500/193}$ for all $k \ge 2$. |
| Theorem 1.3(1) (Clipped-bin counterexample to FGK (5.24)) | `main_clipped_bin_counterexample` | Unconditional: for every $\alpha \in (0,1)$ and $q \in \mathbb N$, $\exists D > e^{q/(1-\alpha)}$ with $De^{-q} - D^\alpha = 4$, and on $\{u,u+1,u+2,u+3\}$ ($u \ge 2$), $\mathbb P(E_{\mathrm{coll}} \mid E_3) = 1/2$. |
| Theorem 1.3(2) (Complete-bin strict-entropy repair of FGK Theorem 7) | `main_complete_bin_strict_entropy` | Unconditional: any flag system satisfying the strict entropy condition with an integral adapted basis satisfies $c_{r+1} \le \beta_k$. |
| Theorem 1.4(1) (Four-state renewal path disproof) | `main_fourState_disproof`, `main_fourState_beta_lower_bound`, `main_fourState_exponent_separation` | Unconditional: $\beta_{k_n} \ge 16^{-3}\cdot\frac{1}{50}\cdot(57/100)^{n-1}$ and $\eta < 0.3534 < 0.3548 < \frac{\log(1.22074)}{\log(100/57)}$. |
| Theorem 1.4(2) ($(28,23)$ renewal forest lower bound) | `main_forest28_beta_lower_bound`, `main_forest28_exponent_separation` | Unconditional: $\beta_{K_T} \ge 16^{-27}\cdot\frac{1}{100}\cdot(926149646268/10^{12})^{T-1}$ and $0.3554943 < \zeta$. |
| Theorem 1.5(1) (Typical integers $\Delta(n)$) | `main_hooleyDelta_exp_tail`, `_tight`, `_small_moments`, `_log_expectation` | Unconditional, with Mertens estimates, Selberg sieve, smooth counts, and smooth domination proved internally from Mathlib. |
| Theorem 1.5(2) (Uniform permutations $\Delta_{\mathrm{cyc}}(\pi)$) | `main_permCycleDelta_exp_tail`, `_tight`, `_small_moments`, `_log_expectation` | Unconditional, with Cauchy's formula and smooth/rough permutation bounds proved internally from Mathlib. |
| Theorem 1.5(3) (Finite-field polynomials $\Delta_q(f)$) | `main_polyDivisorDelta_exp_tail`, `_tight`, `_small_moments`, `_log_expectation` | Unconditional and universe-polymorphic, with constants independent of both $q \ge 2$ and $N \ge 2$. |
| Corollary 1.6 (Hooley $\Delta(n)$ lower bound) | `main_hooleyDelta_lower_conditional` | Explicitly conditional on `FGKTheorem3Hyp` (external `[FGK23, Theorem 3]`); tested against `MainHooleyDeltaLowerUnconditional` as a negative control in `tools/FinalAudit.lean`. |

## Reproduce the build and audits

The environment is pinned to Lean `4.33.1` and Mathlib commit `0df444a360eaa60ab8c11dca51a86af692955474` in [lean-toolchain](lean-toolchain) and [lake-manifest.json](lake-manifest.json).

```bash
git clone https://github.com/intern233/equal-sums-random-sets.git
cd equal-sums-random-sets
elan toolchain install leanprover/lean4:v4.33.1
lake exe cache get
python3 tools/verify_release.py
```

`tools/verify_release.py` performs:
1. Source-inventory integrity checks across all 101 modules (byte sizes, SHA-256 hashes, direct project imports, acyclicity, and 100% reachability from `EqualSumsRandomSets`);
2. A comment- and string-stripped lexical scan across all 101 source files verifying 0 occurrences of `sorry`, `admit`, `axiom`, `native_decide`, `unsafe`, `opaque`, `partial`, `implemented_by`, and `extern`;
3. Strict compilation via `lake --wfail build EqualSumsRandomSets`;
4. The independent kernel completion gate `lake env lean -DwarningAsError=true tools/FinalAudit.lean`, verifying the negative control, exact closed types of all 23 headline theorems, and a 100% module-ownership axiom audit over all 101 modules and 9,631 declarations confirming only `[propext, Classical.choice, Quot.sound]`.

## Source and validation record

- [docs/source_inventory.json](docs/source_inventory.json): exact byte sizes, line counts, SHA-256 digests, and direct import graph of all 101 modules.
- [docs/validation.json](docs/validation.json): machine-readable server verification receipt (`status: "passed"`, `exit_code: 0`, `audited_modules: 101`, `audited_declarations: 9631`, `headline_closed_theorems_checked: 23`, `forbidden_token_hits: 0`).
- [docs/FORMALIZATION_STATUS.md](docs/FORMALIZATION_STATUS.md): detailed module-by-module summary and scope disclosures.
