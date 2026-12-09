import EqualSumsRandomSets
import Lean.Util.CollectAxioms
import Lean.Meta.Basic

/-!
# Independent Kernel Completion Gate and 100% Module-Ownership Axiom Audit

Verifies three independent properties directly inside the Lean 4 kernel:

1. **Negative control**: `EqualSumsRandomSets.main_hooleyDelta_lower_conditional`
   (which explicitly requires `FGKTheorem3Hyp`) is NOT accepted as the unconditional
   statement `EqualSumsRandomSets.MainHooleyDeltaLowerUnconditional`.
2. **Exact closed-type and 3-axiom checks** for all 23 headline theorems exported by
   `EqualSumsRandomSets.lean`, enforcing `!cinfo.isUnsafe`, exact closed expression
   identity (preserving universe polymorphism where applicable), and transitive axioms
   strictly contained in `#[`propext, `Classical.choice, `Quot.sound]`.
3. **100% Module-Ownership Axiom Audit** across all 101 project modules
   (including `private` declarations and modules with zero declarations), verifying
   zero uninventoried `EqualSumsRandomSets*` modules, zero `unsafe` declarations,
   zero custom `axiom` declarations, zero `sorryAx`, zero `Lean.ofReduceBool` /
   `Lean.trustCompiler` (`native_decide`), and strictly the three standard axioms.
-/

set_option autoImplicit false

private def auditOwnerModules : Array Lean.Name := #[
  `EqualSumsRandomSets,
  `EqualSumsRandomSets.BinaryScalarProducts,
  `EqualSumsRandomSets.BinaryScalarProductsCore,
  `EqualSumsRandomSets.BooleanAffineForms,
  `EqualSumsRandomSets.ClippedBinCounterexample,
  `EqualSumsRandomSets.CompleteBinCondMoment,
  `EqualSumsRandomSets.CompleteBinConfigs,
  `EqualSumsRandomSets.CompleteBinMoment,
  `EqualSumsRandomSets.CompleteBinSetup,
  `EqualSumsRandomSets.CompleteBinTools,
  `EqualSumsRandomSets.EmpiricalPivotBridge,
  `EqualSumsRandomSets.EmpiricalPivotCore,
  `EqualSumsRandomSets.EmpiricalPivotLemma,
  `EqualSumsRandomSets.FGKConstant,
  `EqualSumsRandomSets.FinEntropyTools,
  `EqualSumsRandomSets.FlagDefs,
  `EqualSumsRandomSets.LatticeAmplification,
  `EqualSumsRandomSets.LatticeCoords,
  `EqualSumsRandomSets.LatticeWindows,
  `EqualSumsRandomSets.LimitExistence,
  `EqualSumsRandomSets.LogBounds,
  `EqualSumsRandomSets.PrefixTreeBounds,
  `EqualSumsRandomSets.PrefixTreeCore,
  `EqualSumsRandomSets.PrimeEstimates,
  `EqualSumsRandomSets.ProductLaw,
  `EqualSumsRandomSets.RandomModel,
  `EqualSumsRandomSets.RenewalForestCerts,
  `EqualSumsRandomSets.RenewalForestCore,
  `EqualSumsRandomSets.RenewalForestFlag,
  `EqualSumsRandomSets.RenewalForestLaw,
  `EqualSumsRandomSets.RenewalForestRecurrence,
  `EqualSumsRandomSets.RenewalPathCerts,
  `EqualSumsRandomSets.RenewalPathCore,
  `EqualSumsRandomSets.RenewalPathFlag,
  `EqualSumsRandomSets.StrictEntropyGap,
  `EqualSumsRandomSets.StrictEntropySummation,
  `EqualSumsRandomSets.SubflagElimination,
  `EqualSumsRandomSets.TypicalIntegers,
  `EqualSumsRandomSets.TypicalObjects,
  `EqualSumsRandomSets.TypicalPerms,
  `EqualSumsRandomSets.TypicalPolys,
  `EqualSumsRandomSets.UpperCertCore,
  `EqualSumsRandomSets.UpperCertHighRank,
  `EqualSumsRandomSets.UpperCertLowRank.Chunk123,
  `EqualSumsRandomSets.UpperCertLowRank.Chunk4_0_0,
  `EqualSumsRandomSets.UpperCertLowRank.Chunk4_0_1,
  `EqualSumsRandomSets.UpperCertLowRank.Chunk4_0_2,
  `EqualSumsRandomSets.UpperCertLowRank.Chunk4_0_3,
  `EqualSumsRandomSets.UpperCertLowRank.Chunk4_1_0,
  `EqualSumsRandomSets.UpperCertLowRank.Chunk4_1_1,
  `EqualSumsRandomSets.UpperCertLowRank.Chunk4_1_2,
  `EqualSumsRandomSets.UpperCertLowRank.Chunk4_1_3,
  `EqualSumsRandomSets.UpperCertLowRank.Chunk4_2_0,
  `EqualSumsRandomSets.UpperCertLowRank.Chunk4_2_1,
  `EqualSumsRandomSets.UpperCertLowRank.Chunk4_2_2,
  `EqualSumsRandomSets.UpperCertLowRank.Chunk4_2_3,
  `EqualSumsRandomSets.UpperCertLowRank.Chunk4_3_0,
  `EqualSumsRandomSets.UpperCertLowRank.Chunk4_3_1,
  `EqualSumsRandomSets.UpperCertLowRank.Chunk4_3_2,
  `EqualSumsRandomSets.UpperCertLowRank.Chunk4_3_3,
  `EqualSumsRandomSets.UpperCertLowRank.Chunk4_4_0,
  `EqualSumsRandomSets.UpperCertLowRank.Chunk4_4_1,
  `EqualSumsRandomSets.UpperCertLowRank.Chunk4_4_2,
  `EqualSumsRandomSets.UpperCertLowRank.Chunk4_4_3,
  `EqualSumsRandomSets.UpperCertLowRank.Chunk4_5_0,
  `EqualSumsRandomSets.UpperCertLowRank.Chunk4_5_1,
  `EqualSumsRandomSets.UpperCertLowRank.Chunk4_5_2,
  `EqualSumsRandomSets.UpperCertLowRank.Chunk4_5_3,
  `EqualSumsRandomSets.UpperCertLowRank.Chunk4_6_0,
  `EqualSumsRandomSets.UpperCertLowRank.Chunk4_6_1,
  `EqualSumsRandomSets.UpperCertLowRank.Chunk4_6_2,
  `EqualSumsRandomSets.UpperCertLowRank.Chunk4_6_3,
  `EqualSumsRandomSets.UpperCertLowRank.Chunk4_7_0,
  `EqualSumsRandomSets.UpperCertLowRank.Chunk4_7_1,
  `EqualSumsRandomSets.UpperCertLowRank.Chunk4_7_2,
  `EqualSumsRandomSets.UpperCertLowRank.Chunk4_7_3,
  `EqualSumsRandomSets.UpperCertLowRank.ExpTable,
  `EqualSumsRandomSets.UpperCertLowRank.Master,
  `EqualSumsRandomSets.UpperCertLowRank.Orbits,
  `EqualSumsRandomSets.UpperCertLowRank.Orbits4Chunk0,
  `EqualSumsRandomSets.UpperCertLowRank.Orbits4Chunk1,
  `EqualSumsRandomSets.UpperCertLowRank.Orbits4Chunk2,
  `EqualSumsRandomSets.UpperCertLowRank.Orbits4Chunk3,
  `EqualSumsRandomSets.UpperCertLowRank.Orbits4Common,
  `EqualSumsRandomSets.UpperCertLowRank.OrbitsData,
  `EqualSumsRandomSets.UpperCertLowRank.VarCore,
  `EqualSumsRandomSets.UpperCertShapes.ShapesMaster,
  `EqualSumsRandomSets.UpperCertShapes.ShapesTables,
  `EqualSumsRandomSets.UpperCertTables,
  `EqualSumsRandomSets.UpperCertTransfer.Hist0,
  `EqualSumsRandomSets.UpperCertTransfer.Hist1,
  `EqualSumsRandomSets.UpperCertTransfer.Hist2,
  `EqualSumsRandomSets.UpperCertTransfer.Hist3,
  `EqualSumsRandomSets.UpperCertTransfer.Ratios0,
  `EqualSumsRandomSets.UpperCertTransfer.Ratios1,
  `EqualSumsRandomSets.UpperCertTransfer.Ratios2,
  `EqualSumsRandomSets.UpperCertTransfer.Ratios3,
  `EqualSumsRandomSets.UpperCertTransfer.RatiosAll,
  `EqualSumsRandomSets.UpperCertTransfer.TransferCore,
  `EqualSumsRandomSets.UpperCertTransfer.TransferMaster,
  `EqualSumsRandomSets.UpperCertTransfer.Weights
]

open Lean Elab Command Meta in
run_cmd do
  let env ← getEnv
  let allowed : Array Name := #[`propext, `Classical.choice, `Quot.sound]

  -- 1. Negative control: conditional Hooley lower bound must NOT pass as unconditional.
  let uncondGoal := mkConst `EqualSumsRandomSets.MainHooleyDeltaLowerUnconditional
  let condProof := `EqualSumsRandomSets.main_hooleyDelta_lower_conditional
  let some condInfo := env.find? condProof
    | throwError "FINAL_AUDIT_CONTROL_MISSING: {condProof}"
  if condInfo.isUnsafe then
    throwError "FINAL_AUDIT_UNSAFE: negative control {condProof} is unsafe"
  let .thmInfo condThm := condInfo
    | throwError "FINAL_AUDIT_CONTROL_MISSING: {condProof} is not a theorem"
  let falselyAccepted ← liftTermElabM do Meta.isDefEq condThm.type uncondGoal
  if falselyAccepted then
    throwError "FINAL_AUDIT_CONTROL_FAILED: conditional {condProof} passed as unconditional"
  logInfo m!"FINAL_AUDIT_NEGATIVE_CONTROL_PASSED: {condProof} is not unconditional MainHooleyDeltaLowerUnconditional"

  -- 2. Exact closed-type and 3-axiom checks for all 23 headline theorems.
  let checks : Array (Name × Name) := #[
    (`EqualSumsRandomSets.main_disproof_FGK_conjecture1, `EqualSumsRandomSets.MainDisproofFGKConjecture1),
    (`EqualSumsRandomSets.main_not_FGK_conjecture1, `EqualSumsRandomSets.MainNotFGKConjecture1),
    (`EqualSumsRandomSets.main_fourState_disproof, `EqualSumsRandomSets.MainFourStateDisproof),
    (`EqualSumsRandomSets.main_beta_upper_bound, `EqualSumsRandomSets.MainBetaUpperBound),
    (`EqualSumsRandomSets.main_clipped_bin_counterexample, `EqualSumsRandomSets.MainClippedBinCounterexample),
    (`EqualSumsRandomSets.main_complete_bin_strict_entropy, `EqualSumsRandomSets.MainCompleteBinStrictEntropy),
    (`EqualSumsRandomSets.main_fourState_beta_lower_bound, `EqualSumsRandomSets.MainFourStateBetaLowerBound),
    (`EqualSumsRandomSets.main_fourState_exponent_separation, `EqualSumsRandomSets.MainFourStateExponentSeparation),
    (`EqualSumsRandomSets.main_forest28_beta_lower_bound, `EqualSumsRandomSets.MainForest28BetaLowerBound),
    (`EqualSumsRandomSets.main_forest28_exponent_separation, `EqualSumsRandomSets.MainForest28ExponentSeparation),
    (`EqualSumsRandomSets.main_hooleyDelta_exp_tail, `EqualSumsRandomSets.MainHooleyDeltaExpTail),
    (`EqualSumsRandomSets.main_hooleyDelta_tight, `EqualSumsRandomSets.MainHooleyDeltaTight),
    (`EqualSumsRandomSets.main_hooleyDelta_small_moments, `EqualSumsRandomSets.MainHooleyDeltaSmallMoments),
    (`EqualSumsRandomSets.main_hooleyDelta_log_expectation, `EqualSumsRandomSets.MainHooleyDeltaLogExpectation),
    (`EqualSumsRandomSets.main_hooleyDelta_lower_conditional, `EqualSumsRandomSets.MainHooleyDeltaLowerConditional),
    (`EqualSumsRandomSets.main_permCycleDelta_exp_tail, `EqualSumsRandomSets.MainPermCycleDeltaExpTail),
    (`EqualSumsRandomSets.main_permCycleDelta_tight, `EqualSumsRandomSets.MainPermCycleDeltaTight),
    (`EqualSumsRandomSets.main_permCycleDelta_small_moments, `EqualSumsRandomSets.MainPermCycleDeltaSmallMoments),
    (`EqualSumsRandomSets.main_permCycleDelta_log_expectation, `EqualSumsRandomSets.MainPermCycleDeltaLogExpectation),
    (`EqualSumsRandomSets.main_polyDivisorDelta_exp_tail, `EqualSumsRandomSets.MainPolyDivisorDeltaExpTail),
    (`EqualSumsRandomSets.main_polyDivisorDelta_tight, `EqualSumsRandomSets.MainPolyDivisorDeltaTight),
    (`EqualSumsRandomSets.main_polyDivisorDelta_small_moments, `EqualSumsRandomSets.MainPolyDivisorDeltaSmallMoments),
    (`EqualSumsRandomSets.main_polyDivisorDelta_log_expectation, `EqualSumsRandomSets.MainPolyDivisorDeltaLogExpectation)
  ]
  for (proof, goal) in checks do
    let some cinfo := env.find? proof
      | throwError "FINAL_AUDIT_MISSING: {proof}"
    if cinfo.isUnsafe then
      throwError "FINAL_AUDIT_UNSAFE: {proof} is unsafe"
    let .thmInfo info := cinfo
      | throwError "FINAL_AUDIT_NOT_THEOREM: {proof}"
    let some ginfo := env.find? goal
      | throwError "FINAL_AUDIT_MISSING_GOAL: {goal}"
    if info.levelParams.length != ginfo.levelParams.length then
      throwError "FINAL_AUDIT_UNIVERSE_MISMATCH: {proof} vs {goal}"
    let expectedExpr := mkConst goal (info.levelParams.map Level.param)
    if info.type.consumeMData != expectedExpr then
      throwError "FINAL_AUDIT_WRONG_TYPE: {proof} : {info.type}; expected {expectedExpr}"
    let axioms ← collectAxioms proof
    for ax in axioms do
      unless allowed.contains ax do
        throwError "FINAL_AUDIT_UNAPPROVED_AXIOM: {ax} in {proof}"
    logInfo m!"FINAL_AUDIT_CLOSED_TYPE_CHECKED: {proof} : {goal}; axioms = {axioms}"

  -- 3. 100% Module-ownership axiom audit across every project module & declaration.
  let owners : NameSet := auditOwnerModules.foldl (fun s n => s.insert n) {}
  for name in auditOwnerModules do
    unless env.header.moduleNames.contains name do
      throwError "OWNED_MODULE_MISSING: {name}"
  for name in env.header.moduleNames do
    if (`EqualSumsRandomSets).isPrefixOf name then
      unless owners.contains name do
        throwError "OWNED_INVENTORY_INCOMPLETE: imported project module {name} not inventoried"
  let mut groups : Array (Array Name) := Array.replicate env.header.moduleNames.size #[]
  let mut expected : Nat := 0
  for (name, _) in env.constants do
    let some owner := env.getModuleIdxFor? name | continue
    let moduleName := env.header.moduleNames[owner.toNat]!
    unless owners.contains moduleName do continue
    groups := groups.modify owner.toNat (·.push name)
    expected := expected + 1
  let mut checked : Nat := 0
  let mut moduleCount : Nat := 0
  for i in [:env.header.moduleNames.size] do
    let moduleName := env.header.moduleNames[i]!
    unless owners.contains moduleName do continue
    moduleCount := moduleCount + 1
    let names := groups[i]!
    for name in names do
      let some info := env.find? name
        | throwError "OWNED_DECLARATION_MISSING: {name}"
      if info.isUnsafe then
        throwError "OWNED_UNSAFE_DECLARATION: {name} in {moduleName}"
      if info.isAxiom then
        throwError "OWNED_AXIOM_DECLARATION: {name} in {moduleName}"
      for ax in ← collectAxioms name do
        unless allowed.contains ax do
          throwError "OWNED_UNAPPROVED_AXIOM: {ax} in {name} (module {moduleName})"
      checked := checked + 1
  unless moduleCount == auditOwnerModules.size do
    throwError "OWNED_MODULE_COUNT_MISMATCH: {moduleCount}/{auditOwnerModules.size}"
  unless checked == expected do
    throwError "OWNED_DECLARATION_COUNT_MISMATCH: {checked}/{expected}"
  if checked == 0 then
    throwError "OWNED_AUDIT_EMPTY: no declarations checked"
  logInfo m!"OWNED_AXIOM_AUDIT_PASSED modules={moduleCount} declarations={checked} allowed={allowed}"
  logInfo "FINAL_AUDIT_PASSED"
