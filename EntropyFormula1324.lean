import EntropyFormula1324.Statement
import EntropyFormula1324.Attained
import EntropyFormula1324.RealScores
import EntropyFormula1324.Comparison
import EntropyFormula1324.BlockLaws
import EntropyFormula1324.TraceIdentities
import EntropyFormula1324.FiniteCorollary
import EntropyFormula1324.RootError
import EntropyFormula1324.JoinMatrix
import EntropyFormula1324.PaperExamples

/-! # The growth rate of 1324-avoiding permutations

* Theorem 2 (`EntropyFormula1324.stationary_growth`) identifies the logarithm of the
  limit of the nth roots of the counts with the greatest stationary score.
  `Admissible` imposes stationarity, equal letter masses, grouping, closing and
  agreement of the conditioned row laws. Row 0 in `ProjectedEntropy.score` is the
  paper's first row. On `RowLaw.uniformLaws`, stationarity and equal masses suffice
  for the projected entropy limit and upper semicontinuity of the score.
* Theorem 22 (`EntropyFormula1324.integral_scores_eq_stationary_scores`) identifies the
  real scores of `Feasible` choices with the stationary scores. `EntropyFormula1324.attainedGrowth`
  says that the counting roots converge to the greatest element of `values`, the set
  of exponentiated feasible scores.
* Corollary 15 (`EntropyFormula1324.log_deficit_bounds`) bounds the logarithmic deficit
  at positive lengths. `L_le_sixteen` and `root_error` give the elementary strip bound
  and the resulting root estimate. `root_accuracy` gives a sufficient length for any
  positive tolerance.
* Corollary 17 bounds the logarithmic error for the legal join matrices
  (`JoinMatrix.log_error`). The roots of their spectral radii converge to the
  growth rate (`JoinMatrix.root_limit`) and have it as their supremum
  (`JoinMatrix.root_supremum`).
* `PaperExamples.without_grouping_strict` gives a score above the optimum
  when grouping is dropped. `PaperExamples.mixture_admissible` exhibits an
  admissible equal mixture of two laws that each fail row agreement.

The conditional maximizer lemma `ProjectedEntropy.attained` assumes that
`RowLaw.matching` is nonempty. The uniqueness equivalence
`PaperExamples.maximizer_unique_iff` relates uniqueness of the maximizing law
to uniqueness of the maximizing weight lists up to almost-everywhere equality.
-/
