import EntropyFormula1324.Attained.Realization

/-! # Equality of the real score sets

Injectivity of the exponential transfers the equality of exponentiated values
to the scores in the integral and stationary formulations of Theorem 22.
-/

open scoped unitInterval

namespace EntropyFormula1324

/-- The feasible integral scores are exactly the scores of the admissible
stationary laws in Theorem 2, before exponentiation. -/
theorem integral_scores_eq_stationary_scores :
    {r : ℝ | ∃ (p : Fin 4 → I → I) (q : Fin 2 → I → I) (Y₁ Y₂ U : I × I → I),
      Feasible p q Y₁ Y₂ U ∧ r = 4 * E p - 2 * E q} =
    (fun P : RowLaw.Law 4 ↦ ProjectedEntropy.score P 0) '' {P | Admissible P} := by
  have he : {P | Admissible P} = RowLaw.feasible :=
    Set.ext admissible_iff_mem_feasible
  rw [he, RowLaw.feasible, Set.image_image]
  have h := GrowthReduction.values_eq_image Attained.coding Attained.scan Attained.clocks
  ext r
  constructor
  · rintro ⟨p, q, Y₁, Y₂, U, hf, rfl⟩
    have hv : Real.exp (4 * E p - 2 * E q) ∈ values := ⟨p, q, Y₁, Y₂, U, hf, rfl⟩
    rw [h] at hv
    obtain ⟨P, hm, he⟩ := hv
    exact ⟨P, hm, Real.exp_injective he⟩
  · rintro ⟨P, hm, rfl⟩
    have hv : Real.exp (ProjectedEntropy.score P 0) ∈ values := by
      rw [h]
      exact ⟨P, hm, rfl⟩
    obtain ⟨p, q, Y₁, Y₂, U, hf, he⟩ := hv
    exact ⟨p, q, Y₁, Y₂, U, hf, Real.exp_injective he⟩

end EntropyFormula1324
