# Ford–Green–Koukoulopoulos 猜想的反证与随机集等和子集界

[English](README.md) | **简体中文**

本仓库包含英文论文 *Disproof of the Ford–Green–Koukoulopoulos conjecture and bounds on equal sums in random sets* 及配套的完整 Lean 4 形式化代码。

[EqualSumsRandomSets.lean](EqualSumsRandomSets.lean) 导出的全部 23 条闭合主定理——涵盖对 Ford–Green–Koukoulopoulos（*Invent. Math.* **232** (2023), Conjecture 1）的反证、极限 $\zeta = \lim_{k\to\infty}\frac{\log k}{\log(1/\beta_k)}$ 的存在性、严格双侧界 $0.3554943 < \zeta \le 193/500 = 0.386$ 及全局上界 $\beta_k \le k^{-500/193}$、FGK (5.24) 的截断格反例与完整格严格熵修补定理，以及典型整数 $\Delta(n)$、均匀随机置换 $\Delta_{\mathrm{cyc}}(\pi)$ 与任意有限域首一多项式 $\Delta_q(f)$ 的无条件指数尾界、紧性、小分数阶矩与对数期望上界——均已在全部 101 个模块（59,947 行源码、9,631 个审计声明）上通过严格 `-DwarningAsError=true` 编译，且公理审计严格归约至 Lean 三大标准公理 `propext`、`Classical.choice` 与 `Quot.sound`。[形式化状态与验证记录](docs/FORMALIZATION_STATUS.md)

## 问题背景与论文

Ford、Green 与 Koukoulopoulos（*Equal sums in random sets and the concentration of divisors*, *Inventiones mathematicae* **232** (2023), 1027–1160，[DOI](https://doi.org/10.1007/s00222-022-01177-y)）研究每个正整数 $a \ge 1$ 以概率 $1/a$ 独立入选的随机集 $\mathcal A \subseteq \mathbb N^+$，定义 $\beta_k$ 为使 $\mathcal A \cap [D^c, D]$ 以趋于 $1$ 的概率包含 $k$ 个两两不同等和子集的指数 $c \in (0,1)$ 之上确界，证明了 $\liminf_{k\to\infty}\frac{\log k}{\log(1/\beta_k)} \ge \eta = 0.3533227727\ldots$，并在第 1032 页 **Conjecture 1** 中猜想该极限存在且等于 $\eta$。

| 文件 | 内容 |
| --- | --- |
| [论文 PDF](paper/equal-sums-random-sets.pdf) | 完整英文论文终稿及附录 A 的 Lean 4 逐项对应表（32 页） |
| [LaTeX 源码](paper/equal-sums-random-sets.tex) | 英文论文排版源码 |

## 主要命题与范围

以下声明均位于命名空间 `EqualSumsRandomSets` 下，并在 [EqualSumsRandomSets.lean](EqualSumsRandomSets.lean) 中以闭合命题形式导出。

| 论文命题 | Lean 形式化声明 | 证明范围 |
| --- | --- | --- |
| 定理 1.2（FGK 猜想 1 反证、极限存在性与全局上界） | `FGKConjecture1`、`main_not_FGK_conjecture1`、`main_disproof_FGK_conjecture1`、`main_beta_upper_bound` | 无条件证明 $\zeta$ 存在、$0.3554943 < \zeta \le 193/500 = 0.386$、$\eta < \zeta$，且对所有 $k \ge 2$ 有 $\beta_k \le k^{-500/193}$。 |
| 定理 1.3(1)（FGK (5.24) 截断格反例） | `main_clipped_bin_counterexample` | 无条件证明对任意 $\alpha \in (0,1)$ 与 $q \in \mathbb N$ 存在 $D > e^{q/(1-\alpha)}$ 使 $De^{-q} - D^\alpha = 4$，且在 $\{u,u+1,u+2,u+3\}$（$u \ge 2$）上条件碰撞概率恰为 $1/2$。 |
| 定理 1.3(2)（完整格严格熵修补定理） | `main_complete_bin_strict_entropy` | 无条件证明任意满足严格熵条件且具整数适配基的旗系统均满足 $c_{r+1} \le \beta_k$。 |
| 定理 1.4(1)（四状态更新路径反证） | `main_fourState_disproof`、`main_fourState_beta_lower_bound`、`main_fourState_exponent_separation` | 无条件证明 $\beta_{k_n} \ge 16^{-3}\cdot\frac{1}{50}\cdot(57/100)^{n-1}$ 及 $\eta < 0.3534 < 0.3548 < \frac{\log(1.22074)}{\log(100/57)}$。 |
| 定理 1.4(2)（$(28,23)$ 更新森林下界） | `main_forest28_beta_lower_bound`、`main_forest28_exponent_separation` | 无条件证明 $\beta_{K_T} \ge 16^{-27}\cdot\frac{1}{100}\cdot(926149646268/10^{12})^{T-1}$ 及 $0.3554943 < \zeta$。 |
| 定理 1.5(1)（典型整数 $\Delta(n)$） | `main_hooleyDelta_exp_tail`、`_tight`、`_small_moments`、`_log_expectation` | 无条件证明；Mertens 估计、Selberg 筛、光滑数衰减与光滑部支配均在库内自 Mathlib 从头证出。 |
| 定理 1.5(2)（均匀随机置换 $\Delta_{\mathrm{cyc}}(\pi)$） | `main_permCycleDelta_exp_tail`、`_tight`、`_small_moments`、`_log_expectation` | 无条件证明；Cauchy 轮换公式及光滑/粗糙置换界均在库内自 Mathlib 从头证出。 |
| 定理 1.5(3)（有限域多项式 $\Delta_q(f)$） | `main_polyDivisorDelta_exp_tail`、`_tight`、`_small_moments`、`_log_expectation` | 无条件且宇宙多态，常数对所有有限域规模 $q \ge 2$ 与次数 $N \ge 2$ 一致成立。 |
| 推论 1.6（Hooley $\Delta(n)$ 下界） | `main_hooleyDelta_lower_conditional` | 显式以 `FGKTheorem3Hyp`（外部文献 `[FGK23, Theorem 3]`）为前提，并在 `tools/FinalAudit.lean` 中以 `MainHooleyDeltaLowerUnconditional` 作为负对照检验。 |

## 复现编译与审计

环境固定于 Lean `4.33.1` 与 Mathlib 提交 `0df444a360eaa60ab8c11dca51a86af692955474`（见 [lean-toolchain](lean-toolchain) 与 [lake-manifest.json](lake-manifest.json)）。

```bash
git clone https://github.com/intern233/equal-sums-random-sets.git
cd equal-sums-random-sets
elan toolchain install leanprover/lean4:v4.33.1
lake exe cache get
python3 tools/verify_release.py
```

`tools/verify_release.py` 依次执行：
1. 全部 101 个模块的源码清单完整性检查（字节数、SHA-256 哈希、直接项目导入、无环性以及自 `EqualSumsRandomSets` 出发的 100% 可达性）；
2. 剔除注释与字符串字面量后的全库词法扫描，确认 `sorry`、`admit`、`axiom`、`native_decide`、`unsafe`、`opaque`、`partial`、`implemented_by`、`extern` 均为 0 命中；
3. 严格编译 `lake --wfail build EqualSumsRandomSets`；
4. 独立内核门禁 `lake env lean -DwarningAsError=true tools/FinalAudit.lean`，检验负对照、23 条闭合主定理的精确类型，并对全部 101 个模块、9,631 个声明执行 100% 模块归属公理审计，确认仅依赖 `[propext, Classical.choice, Quot.sound]`。

## 源码清单与验证记录

- [docs/source_inventory.json](docs/source_inventory.json)：全部 101 个模块的字节数、行数、SHA-256 摘要与导入依赖图。
- [docs/validation.json](docs/validation.json)：服务器验证回执（`status: "passed"`、`exit_code: 0`、`audited_modules: 101`、`audited_declarations: 9631`、`headline_closed_theorems_checked: 23`、`forbidden_token_hits: 0`）。
- [docs/FORMALIZATION_STATUS.md](docs/FORMALIZATION_STATUS.md)：逐模块形式化状态与范围说明。
