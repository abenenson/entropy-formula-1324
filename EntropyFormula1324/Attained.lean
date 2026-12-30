import EntropyFormula1324.Attained.Realization
import EntropyFormula1324.StationaryLower
import EntropyFormula1324.StationaryUpper

/-! # Attainment of the growth rate

The lower bound supplies a matching law. The upper bound forces its score
to equal the logarithmic growth rate. Realizing the matching laws on the
interval and square transfers this maximum to the feasible values.
-/

namespace EntropyFormula1324.Attained

theorem lower : GrowthReduction.Lower :=
  StationaryLower.exists_score_ge_log

theorem upper : GrowthReduction.Upper :=
  StationaryUpper.score_le_log_growth

/-- The largest score of a matching stationary law is the log growth rate. -/
theorem stationary_max :
    IsGreatest ((fun P : RowLaw.domain ↦ ProjectedEntropy.score P 0) '' RowLaw.matching)
      (Real.log Strip.L) :=
  stationary_max_of_bounds lower upper

end EntropyFormula1324.Attained

namespace EntropyFormula1324
open Filter Topology

/-- Theorem 2. The counting roots converge to a growth rate whose logarithm
is the greatest score attained by an admissible stationary word law. -/
theorem stationary_growth :
    ∃ L : ℝ,
      Tendsto (fun n : ℕ ↦ (Growth1324.a n : ℝ) ^ (1 / (n : ℝ))) atTop (𝓝 L) ∧
      IsGreatest ((fun P : RowLaw.Law 4 ↦ ProjectedEntropy.score P 0) '' {P | Admissible P})
        (Real.log L) := by
  refine ⟨Strip.L, Strip.root_limit, ?_⟩
  have he : {P | Admissible P} = RowLaw.feasible :=
    Set.ext admissible_iff_mem_feasible
  rw [he, RowLaw.feasible, Set.image_image]
  exact Attained.stationary_max

end EntropyFormula1324

/-- The limit of the counting roots exists and is the greatest feasible value. -/
theorem EntropyFormula1324.attainedGrowth : EntropyFormula1324.AttainedGrowth :=
  EntropyFormula1324.Attained.attainedGrowth_of_bounds
    EntropyFormula1324.Attained.lower EntropyFormula1324.Attained.upper
