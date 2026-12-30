import EntropyFormula1324.Statement
import EntropyFormula1324.RowLaw

/-! # Orbit laws and the two-letter test at the origin -/

noncomputable section
open MeasureTheory
open scoped unitInterval
namespace EntropyFormula1324.GrowthReduction
open RowLaw

def A (p : Fin 4 → I → I) (x : I) : W 4 := fun n ↦ letter ((F p)^[n] x)

def B (q : Fin 2 → I → I) (y : I) : W 2 := fun n ↦ halfLabel ((G q)^[n] y)

def HasLaw {k : ℕ} (code : I → W k) (P : Law k) : Prop :=
  lineMeasure.map code = (P : Measure (W k))

theorem HasLaw.unique {k : ℕ} {code : I → W k} {P R : Law k}
    (hP : HasLaw code P) (hR : HasLaw code R) : P = R :=
  ProbabilityMeasure.toMeasure_injective (Eq.trans (Eq.symm hP) hR)

theorem measurable_letter : Measurable letter := by
  unfold letter
  exact Measurable.ite (measurableSet_lt measurable_subtype_coe measurable_const)
    measurable_const (Measurable.ite (measurableSet_lt measurable_subtype_coe measurable_const)
      measurable_const (Measurable.ite (measurableSet_lt measurable_subtype_coe measurable_const)
        measurable_const measurable_const))

theorem measurable_halfLabel : Measurable halfLabel := by
  unfold halfLabel
  exact Measurable.ite (measurableSet_lt measurable_subtype_coe measurable_const)
    measurable_const measurable_const

theorem measurable_A {p : Fin 4 → I → I} (hf : Measurable (F p)) : Measurable (A p) :=
  Measurable.of_eval fun n ↦ measurable_letter.comp (hf.iterate n)

theorem measurable_B {q : Fin 2 → I → I} (hg : Measurable (G q)) : Measurable (B q) :=
  Measurable.of_eval fun n ↦ measurable_halfLabel.comp (hg.iterate n)

variable {p : Fin 4 → I → I} {P : Law 4}

theorem transition_iff (p : Fin 4 → I → I) (x : I) :
    ((letter (F p x) = 1 → x ∈ rowOne) ∧ (letter x = 2 → F p x ∈ rowTwo)) ↔
      ¬ badPair (pref 2 (A p x)) := by
  have one (y : I) : y ∈ rowOne ↔ row (letter y) = 0 := by
    change (letter y = 0 ∨ letter y = 1) ↔ _
    generalize letter y = a
    fin_cases a <;> decide
  have two (y : I) : y ∈ rowTwo ↔ row (letter y) = 1 := by
    change (letter y = 2 ∨ letter y = 3) ↔ _
    generalize letter y = a
    fin_cases a <;> decide
  rw [one, two]
  constructor
  · rintro ⟨h₁, h₂⟩ ⟨_, _, h⟩
    rcases h with ⟨hb, ha⟩ | ⟨ha, hb⟩
    · exact ha (h₁ hb)
    · exact hb (h₂ ha)
  · intro h
    constructor
    · intro hb
      by_contra ha
      exact h ⟨rfl, by decide, Or.inl ⟨hb, ha⟩⟩
    · intro ha
      by_contra hb
      exact h ⟨rfl, by decide, Or.inr ⟨ha, hb⟩⟩

/-- The exceptional set is the finite union of the forbidden two-letter cylinders. -/
theorem ruleOne_iff_two (hf : Measurable (F p)) (hP : HasLaw (A p) P) :
    RuleOne p ↔ ∀ w : Word 4 2, badPair w → prob P w = 0 := by
  let bad := {w : Word 4 2 | badPair w}
  have exc : {x | ¬ ((letter (F p x) = 1 → x ∈ rowOne) ∧
      (letter x = 2 → F p x ∈ rowTwo))} = ⋃ w ∈ bad, A p ⁻¹' cyl w := by
    ext x
    rw [Set.mem_ofPred_eq, transition_iff, not_not, Set.mem_iUnion₂]
    exact ⟨fun h ↦ ⟨_, h, rfl⟩, fun ⟨w, hw, he⟩ ↦
      (show pref 2 (A p x) = w from he).symm ▸ (show badPair w from hw)⟩
  unfold RuleOne
  rw [ae_iff, exc, measure_biUnion_null_iff (Set.to_countable bad)]
  apply forall_congr'
  intro w
  change (badPair w → _) ↔ _
  unfold prob mass
  rw [measureReal_eq_zero_iff, ← show lineMeasure.map (A p) = (P : Measure (W 4)) from hP,
    Measure.map_apply (measurable_A hf) (clopen_cyl w).2.measurableSet]

/-- If `F p` is measurable and its itinerary has law P, then `RuleOne p` holds
exactly when every forbidden initial pair has probability zero under P. Grouping
forbids a second-row letter before b and a first-row letter after c. -/
theorem ruleOne_iff (hf : Measurable (F p)) (hP : HasLaw (A p) P) :
    RuleOne p ↔ ∀ n, ∀ w : Word 4 n, badPair w → prob P w = 0 := by
  rw [ruleOne_iff_two hf hP]
  constructor
  · intro h n w hw
    have hn := hw.1
    subst n
    exact h w hw
  · exact fun h ↦ h 2

end EntropyFormula1324.GrowthReduction
