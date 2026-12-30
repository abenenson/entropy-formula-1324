import EntropyFormula1324
import Lean.Elab.Command
import Lean.Util.CollectAxioms

/-! # Axiom reports for the paper

The 61 declarations follow the paper's table in order. The root estimates end
with `root_error` and its accuracy threshold `root_accuracy`. The checker in
`scripts/check_axioms.py` compares names and order and checks each axiom list.
-/

/- Ordinary imports give this audit access to private declarations too.
   Check every library constant, including those outside the paper's table. -/
open Lean

run_cmd do
  let env ← getEnv
  let mut modules := 0
  let mut sawPrivate := false
  for modName in env.header.moduleNames, data in env.header.moduleData do
    if modName.getRoot == `EntropyFormula1324 then
      modules := modules + 1
      for info in data.constants do
        if modName == `EntropyFormula1324.RootError && isPrivateName info.name &&
            (info.name matches .str _ "root_coefficient") then
          sawPrivate := true
        for ax in ← collectAxioms info.name do
          unless #[``propext, ``Classical.choice, ``Quot.sound].contains ax do
            logError s!"{info.name} in {modName} depends on forbidden axiom {ax}"
  unless modules == 150 do
    throwError s!"expected 150 library modules, found {modules}"
  unless sawPrivate do
    throwError "private declaration root_coefficient missing from the audit"

#print axioms EntropyFormula1324.stationary_growth
#print axioms EntropyFormula1324.TraceIdentities.reading_staircase
#print axioms EntropyFormula1324.Plot.code_exists
#print axioms EntropyFormula1324.Strip.root_limit
#print axioms EntropyFormula1324.Strip.root_supremum
#print axioms EntropyFormula1324.Strip.a_le_pow
#print axioms EntropyFormula1324.TraceIdentities.reading_recovery
#print axioms EntropyFormula1324.RowLaw.stationary_Q
#print axioms EntropyFormula1324.RowLaw.continuous_prob_Q
#print axioms EntropyFormula1324.RowLaw.occurrence_bound
#print axioms EntropyFormula1324.ProjectedEntropy.window_bounds
#print axioms EntropyFormula1324.ProjectedEntropy.projected_rate
#print axioms EntropyFormula1324.TraceIdentities.tested_infimum
#print axioms EntropyFormula1324.ProjectedEntropy.upperSemicontinuous_score
#print axioms EntropyFormula1324.RowLaw.compact_feasible
#print axioms EntropyFormula1324.ProjectedEntropy.attained
#print axioms EntropyFormula1324.BlockLaws.complete_blocks
#print axioms EntropyFormula1324.PaperExamples.score_limit
#print axioms EntropyFormula1324.PaperExamples.shuffle_limit
#print axioms EntropyFormula1324.PaperExamples.isolated_first
#print axioms EntropyFormula1324.PaperExamples.unequal_rows_strict
#print axioms EntropyFormula1324.PaperExamples.independent_forests
#print axioms EntropyFormula1324.PaperExamples.without_closing_strict
#print axioms EntropyFormula1324.PaperExamples.without_grouping_strict
#print axioms EntropyFormula1324.PaperExamples.L_le_sqrt_240
#print axioms EntropyFormula1324.PaperExamples.L_lt_sixteen
#print axioms EntropyFormula1324.EdgeBound.cond_le_of_equal_marginals
#print axioms EntropyFormula1324.Strip.finite_bound
#print axioms EntropyFormula1324.Strip.log_strip_bound
#print axioms EntropyFormula1324.TraceIdentities.source_gaps
#print axioms EntropyFormula1324.Cuts.encode_valid
#print axioms EntropyFormula1324.Cuts.decode_encode
#print axioms EntropyFormula1324.ReflectedEdge.exists_law
#print axioms EntropyFormula1324.BlockLaws.counting_and_completing
#print axioms EntropyFormula1324.log_deficit_bounds
#print axioms EntropyFormula1324.L_le_sixteen
#print axioms EntropyFormula1324.root_error
#print axioms EntropyFormula1324.root_accuracy
#print axioms EntropyFormula1324.JoinMatrix.root_le
#print axioms EntropyFormula1324.JoinMatrix.rho_pos
#print axioms EntropyFormula1324.JoinMatrix.log_error
#print axioms EntropyFormula1324.JoinMatrix.root_limit
#print axioms EntropyFormula1324.JoinMatrix.root_supremum
#print axioms EntropyFormula1324.Fragments.C_plus
#print axioms EntropyFormula1324.FragmentGluing.join
#print axioms EntropyFormula1324.Fragments.one_cut
#print axioms EntropyFormula1324.FragmentGluing.iterated_bounds
#print axioms EntropyFormula1324.BlockLaws.reverse_inequality
#print axioms EntropyFormula1324.integral_scores_eq_stationary_scores
#print axioms EntropyFormula1324.attainedGrowth
#print axioms EntropyFormula1324.IntervalCoding.T_iterate_rank
#print axioms EntropyFormula1324.IntervalCoding.F_forward
#print axioms EntropyFormula1324.IntervalCoding.G_forward
#print axioms EntropyFormula1324.IntervalCoding.F_converse
#print axioms EntropyFormula1324.IntervalCoding.G_converse
#print axioms EntropyFormula1324.RowClocks.map_B
#print axioms EntropyFormula1324.RowClocks.ruleTwo_of_rank
#print axioms EntropyFormula1324.GrowthReduction.ruleOne_iff
#print axioms EntropyFormula1324.ScanBalance.ruleThree_iff
#print axioms EntropyFormula1324.PaperExamples.maximizer_unique_iff
#print axioms EntropyFormula1324.PaperExamples.mixture_admissible
