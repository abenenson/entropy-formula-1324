import EntropyFormula1324.BlockLaws.Complete
import EntropyFormula1324.EdgeBound
import EntropyFormula1324.StationaryUpper

/-! # Complete blocks and the two growth inequalities

`complete_blocks` counts vertices in one forest. In the strip count below,
`t` counts contour letters across all rows, so the exponent is real even
when the total length is odd.
-/

namespace EntropyFormula1324.BlockLaws
open RowLaw ProjectedEntropy

/-- The empty strip is unique at every width. -/
theorem strip_zero (D : ℕ) : (Strip.B D 0).card = 1 := by
  rw [EdgeBound.strip_eq, EdgeBound.card_zero]

/-- Proposition 14. The strip estimate holds at every length, and an
actual maximizing admissible law scores at least the log growth rate. -/
theorem counting_and_completing :
    (∀ D : ℕ, 1 ≤ D → ∀ t : ℕ, ((Strip.B D t).card : ℝ) ≤
      (t + 1 : ℝ) ^ (3*D-1) * Strip.L ^ ((t : ℝ) / 2)) ∧
    ∃ P ∈ matching, IsMaxOn (fun S : domain ↦ score S 0) matching P ∧
      Real.log Strip.L ≤ score P 0 := by
  constructor
  · intro D hd t
    cases t with
    | zero => simp [strip_zero]
    | succ n =>
      rw [EdgeBound.strip_eq]
      exact EdgeBound.card_le hd (n+1)
  · obtain ⟨R, hR, lower⟩ := StationaryLower.exists_score_ge_log
    obtain ⟨P, hP, best⟩ := ProjectedEntropy.attained 0 ⟨R, hR⟩
    exact ⟨P, hP, best, lower.trans (best hR)⟩

/-- Proposition 21. The upper bound holds for every admissible law. -/
theorem reverse_inequality (P : domain) (hp : P ∈ matching) :
    score P 0 ≤ Real.log Strip.L :=
  StationaryUpper.score_le_log_growth P hp

end EntropyFormula1324.BlockLaws
