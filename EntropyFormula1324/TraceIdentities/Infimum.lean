import EntropyFormula1324.ProjectedEntropy

/-! The entropy identity before grouping, closing or row agreement.
The first projection in the paper corresponds to `i = 0`. -/

namespace EntropyFormula1324.TraceIdentities
open Filter Topology ProjectedEntropy

/-- For P in `RowLaw.uniformLaws` and either row i, residual entropy per input letter
converges to one quarter of the score. This limit is the infimum of
`(residual P i T + log (T + 1)) / T` over positive window lengths T. -/
theorem tested_infimum (P : RowLaw.uniformLaws) (i : Fin 2) :
    Tendsto (fun T : ℕ => residual P i T / T) atTop (𝓝 (score P i / 4)) ∧
    score P i / 4 = ⨅ T : {t : ℕ // 0 < t},
      (residual P i T.val + Real.log (T.val + 1 : ℝ)) / T.val := by
  have factor : score P i / 4 = difference P i := by
    unfold score difference
    ring
  rw [factor]
  let f := fun T : {t : ℕ // 0 < t} => approxRate i T.val P
  have lowerBound (T) : difference P i ≤ f T := difference_le P i T.property
  have bounded : BddBelow (Set.range f) := by
    refine ⟨difference P i, ?_⟩
    rintro _ ⟨T, rfl⟩
    exact lowerBound T
  let _ : Nonempty {t : ℕ // 0 < t} := ⟨⟨1, by decide⟩⟩
  refine ⟨residual_rate P i, le_antisymm (le_ciInf lowerBound) ?_⟩
  apply ge_of_tendsto (approxRate_limit P i)
  filter_upwards [eventually_gt_atTop (0 : ℕ)] with T hT
  exact ciInf_le bounded ⟨T, hT⟩

end EntropyFormula1324.TraceIdentities
