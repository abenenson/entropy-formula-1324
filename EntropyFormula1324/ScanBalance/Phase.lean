import EntropyFormula1324.ScanBalance.Orbit

/-! # A common phase for the scan

Only positive depths require a full-measure pullback. There the projection
does nothing and the phase is multiplication by a nonzero constant.
-/

noncomputable section
open MeasureTheory
open scoped unitInterval
namespace EntropyFormula1324.ScanBalance

variable {p : Fin 4 → I → I} {x u : I} {b : ℤ} {n : ℕ}

def phase (u : I) (b : ℤ) : I :=
  Set.projIcc 0 1 zero_le_one ((u : ℝ) * (2 : ℝ) ^ (1 - b))

theorem phase_one (u : I) : phase u 1 = u := by
  unfold phase
  rw [sub_self, zpow_zero, mul_one, Set.projIcc_val]

theorem phase_val (u : I) (hb : 0 < b) :
    (phase u b : ℝ) = (u : ℝ) * (2 : ℝ) ^ (1 - b) := by
  have ht : (2 : ℝ) ^ (1 - b) ≤ 1 :=
    (zpow_le_one_iff_right₀ (by norm_num : (1 : ℝ) < 2)).mpr (by omega)
  have hm : (u : ℝ) * (2 : ℝ) ^ (1 - b) ∈ Set.Icc (0 : ℝ) 1 :=
    ⟨mul_nonneg u.property.1 (zpow_pos (by norm_num) _).le,
      (mul_le_of_le_one_right u.property.1 ht).trans u.property.2⟩
  unfold phase
  rw [Set.projIcc_of_mem _ hm]

theorem phase_interior (hl : 1 / 2 < (u : ℝ)) (hu : (u : ℝ) < 1) (hb : 0 < b) :
    0 < (phase u b : ℝ) ∧ (phase u b : ℝ) < 1 := by
  rw [phase_val u hb]
  exact ⟨mul_pos (by linarith) (zpow_pos (by norm_num) _),
    lt_of_le_of_lt (mul_le_of_le_one_right u.property.1
      ((zpow_le_one_iff_right₀ (by norm_num : (1 : ℝ) < 2)).mpr (by omega))) hu⟩

theorem phase_zero (hl : 1 / 2 < (u : ℝ)) : phase u 0 = 1 := by
  unfold phase
  rw [sub_zero, zpow_one, Set.projIcc_of_right_le _ (by linarith : 1 ≤ (u : ℝ) * 2)]
  rfl

theorem Live.pos (h : Live p x n) (hn : 0 < n) : 0 < depth p x n := by
  obtain ⟨i, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hn.ne'
  exact h i (Nat.lt_succ_self _)

theorem phase_step (u : I) (hb : 0 < depth p x n) :
    scaled ((F p)^[n] x) (phase u (depth p x n)) = phase u (depth p x (n + 1)) := by
  unfold scaled
  rw [phase_val u hb, mul_assoc, ← zpow_add₀ (by norm_num : (2 : ℝ) ≠ 0), depth_succ,
    show 1 - depth p x n + -delta ((F p)^[n] x) =
      1 - (depth p x n + delta ((F p)^[n] x)) by omega]
  rfl

theorem ae_phase {Q : I → Prop} (h : ∀ᵐ s ∂lineMeasure, Q s) (b : ℤ) :
    ∀ᵐ u ∂lineMeasure, 0 < b → Q (phase u b) := by
  by_cases hb : 0 < b
  · rw [ae_iff, lineMeasure, unitInterval.volume_apply] at h ⊢
    let B := Subtype.val '' {s : I | ¬ Q s}
    have hz : volume ((· * (2 : ℝ) ^ (1 - b)) ⁻¹' B) = 0 := by
      rw [Real.volume_preimage_mul_right (zpow_pos (by norm_num : (0 : ℝ) < 2) _).ne',
        show volume B = 0 from h, mul_zero]
    apply measure_mono_null _ hz
    rintro _ ⟨v, hv, rfl⟩
    exact ⟨phase v b, fun hq ↦ hv (fun _ ↦ hq), phase_val v hb⟩
  · exact Filter.Eventually.of_forall fun _ h' ↦ (hb h').elim

theorem choose_phase {Q : I → Prop} (h : ∀ᵐ u ∂lineMeasure, Q u) :
    ∃ u : I, 1 / 2 < (u : ℝ) ∧ (u : ℝ) < 1 ∧ Q u := by
  by_contra hn
  rw [ae_iff, lineMeasure, unitInterval.volume_apply] at h
  have hz : volume (Set.Ioo (1 / 2 : ℝ) 1) = 0 := by
    apply measure_mono_null _ h
    intro r hr
    obtain ⟨hl, hu⟩ := hr
    refine ⟨⟨r, by constructor <;> linarith⟩, ?_, rfl⟩
    exact fun hq ↦ hn ⟨_, hl, hu, hq⟩
  rw [Real.volume_Ioo, ENNReal.ofReal_eq_zero] at hz
  norm_num at hz

def Step (p : Fin 4 → I → I) (U : I × I → I) (y s : I) : Prop :=
  0 < (s : ℝ) → (s : ℝ) < 1 →
    (U (y, s) : ℝ) ≤ (2 : ℝ) ^ eta y * (U (F p y, scaled y s) : ℝ)

theorem scan_bound {U : I × I → I} (ha : letter x = 0)
    (hl : 1 / 2 < (u : ℝ)) (hu : (u : ℝ) < 1) (start : U (F p x, u) = 1)
    (steps : ∀ i, 0 < depth p x i → Step p U ((F p)^[i] x) (phase u (depth p x i)))
    (hn : 0 < n) (live : Live p x n) :
    1 ≤ (2 : ℝ) ^ balance p x n * (U ((F p)^[n] x, phase u (depth p x n)) : ℝ) := by
  induction n with
  | zero => omega
  | succ i ih =>
    by_cases hi : i = 0
    · subst i
      obtain ⟨hd, he, _⟩ := initial p ha
      rw [hd, he, phase_one, Function.iterate_one, start]
      simp
    have prev : Live p x i := fun j hj ↦ live j (by omega)
    have hd := prev.pos (by omega)
    obtain ⟨hl', hu'⟩ := phase_interior hl hu hd
    have h := steps i hd hl' hu'
    rw [phase_step u hd] at h
    rw [balance_succ, zpow_add₀ (by norm_num : (2 : ℝ) ≠ 0), mul_assoc,
      Function.iterate_succ_apply']
    exact (ih (by omega) prev).trans (mul_le_mul_of_nonneg_left h
      (zpow_pos (by norm_num) _).le)

theorem ae_safe_of_rule (hf : MeasurePreserving (F p) lineMeasure lineMeasure)
    {U : I × I → I} (hr : RuleThree p U) : ∀ᵐ x ∂lineMeasure, Safe p x := by
  let : IsProbabilityMeasure lineMeasure := by unfold lineMeasure; infer_instance
  have sections : ∀ᵐ y ∂lineMeasure, ∀ᵐ s ∂lineMeasure, Step p U y s :=
    Measure.ae_ae_of_ae_prod hr.2.2.1
  have allTimes : ∀ᵐ x ∂lineMeasure, ∀ i : ℕ, ∀ᵐ s ∂lineMeasure, Step p U ((F p)^[i] x) s :=
    ae_all_iff.mpr fun i ↦ (hf.quasiMeasurePreserving.iterate i).ae sections
  filter_upwards [allTimes, Measure.ae_ae_of_ae_prod hr.2.2.2] with x hx hstart
  intro ha
  have along : ∀ᵐ u ∂lineMeasure, ∀ i, 0 < depth p x i →
      Step p U ((F p)^[i] x) (phase u (depth p x i)) :=
    ae_all_iff.mpr fun i ↦ ae_phase (hx i) _
  obtain ⟨u, hl, hu, h₁, h₂⟩ := choose_phase (hstart.and along)
  intro n hn live
  have h := scan_bound ha hl hu (h₁ ha hl hu) h₂ hn live
  apply (one_le_zpow_iff_right₀ (by norm_num : (1 : ℝ) < 2)).mp
  exact h.trans (mul_le_of_le_one_right (zpow_pos (by norm_num) _).le
    (U (_, _)).property.2)

end EntropyFormula1324.ScanBalance
