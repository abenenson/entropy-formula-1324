import EntropyFormula1324.ScanBalance.Phase

/-! # The balance certificate and the finite scan

The finite horizon includes the empty prefix and stops at the upper edge.
Taking its infimum over all horizons allows arbitrarily long descents.
-/

noncomputable section
open MeasureTheory
open scoped unitInterval
namespace EntropyFormula1324.ScanBalance

variable {p : Fin 4 → I → I} {x u : I}

def horizon (p : Fin 4 → I → I) : ℕ → I × I → I
  | 0 => fun _ ↦ 1
  | k + 1 => fun z ↦ if z.2 = 1 then 1 else
      Set.projIcc 0 1 zero_le_one
        ((2 : ℝ) ^ eta z.1 * (horizon p k (F p z.1, scaled z.1 z.2) : ℝ))

def certificate (p : Fin 4 → I → I) (z : I × I) : I :=
  ⨅ k, horizon p k z

theorem measurable_scaled : Measurable fun z : I × I ↦ scaled z.1 z.2 := by
  have h : Measurable fun y : I ↦ (2 : ℝ) ^ (-delta y) :=
    (measurable_of_finite fun a : Fin 4 ↦ (2 : ℝ) ^ (-RowLaw.earlierStep a)).comp measurable_letter
  exact continuous_projIcc.measurable.comp
    ((measurable_subtype_coe.comp measurable_snd).mul (h.comp measurable_fst))

theorem measurable_horizon (hf : Measurable (F p)) (k : ℕ) : Measurable (horizon p k) := by
  induction k with
  | zero => exact measurable_const
  | succ k ih =>
    have h : Measurable fun y : I ↦ (2 : ℝ) ^ eta y :=
      (measurable_of_finite fun a : Fin 4 ↦ (2 : ℝ) ^ RowLaw.laterStep a).comp measurable_letter
    have hnext := ih.comp ((hf.comp measurable_fst).prodMk measurable_scaled)
    rw [horizon]
    refine Measurable.ite (measurable_snd (measurableSet_singleton 1)) measurable_const ?_
    exact continuous_projIcc.measurable.comp
      ((h.comp measurable_fst).mul (measurable_subtype_coe.comp hnext))

theorem measurable_certificate (hf : Measurable (F p)) : Measurable (certificate p) :=
  Measurable.iInf (measurable_horizon hf)

theorem horizon_top (p : Fin 4 → I → I) (k : ℕ) (y : I) : horizon p k (y, 1) = 1 := by
  cases k <;> simp [horizon]

theorem certificate_top (p : Fin 4 → I → I) (y : I) : certificate p (y, 1) = 1 := by
  simp [certificate, horizon_top]

theorem horizon_val (p : Fin 4 → I → I) (k : ℕ) (y s : I) (hs : (s : ℝ) < 1) :
    (horizon p (k + 1) (y, s) : ℝ) =
      min 1 ((2 : ℝ) ^ eta y * (horizon p k (F p y, scaled y s) : ℝ)) := by
  have hne : s ≠ 1 := fun e ↦ hs.ne (congrArg Subtype.val e)
  simp only [horizon, ite_eq_right hne, Set.coe_projIcc]
  apply max_eq_right
  exact le_min zero_le_one (mul_nonneg (zpow_pos (by norm_num) _).le
    (horizon p k (F p y, scaled y s)).property.1)

/-- Divide first, so the lower bound can be used directly in the complete lattice I. -/
theorem certificate_step (p : Fin 4 → I → I) (y s : I) (hs : (s : ℝ) < 1) :
    (certificate p (y, s) : ℝ) ≤
      (2 : ℝ) ^ eta y * (certificate p (F p y, scaled y s) : ℝ) := by
  have ht := zpow_pos (by norm_num : (0 : ℝ) < 2) (eta y)
  let r : ℝ := (certificate p (y, s) : ℝ) / (2 : ℝ) ^ eta y
  have lower (k : ℕ) : r ≤ (horizon p k (F p y, scaled y s) : ℝ) := by
    apply (div_le_iff₀' ht).mpr
    have h : (certificate p (y, s) : ℝ) ≤ (horizon p (k + 1) (y, s) : ℝ) :=
      show certificate p (y, s) ≤ horizon p (k + 1) (y, s) from
        iInf_le (fun j ↦ horizon p j (y, s)) (k + 1)
    rw [horizon_val p k y s hs] at h
    exact h.trans (min_le_right _ _)
  let a : I := ⟨r, div_nonneg (certificate p (y, s)).property.1 ht.le,
    (lower 0).trans (horizon p 0 (F p y, scaled y s)).property.2⟩
  apply (div_le_iff₀' ht).mp
  change a ≤ certificate p (F p y, scaled y s)
  exact le_iInf fun k ↦ lower k

theorem first_return {n : ℕ} (hd : 0 < depth p x n) (h : ¬ 0 < depth p x (n + 1)) :
    depth p x (n + 1) = 0 ∧ balance p x (n + 1) = balance p x n := by
  rw [depth_succ] at h ⊢
  rw [balance_succ]
  unfold delta at h ⊢
  unfold eta
  generalize letter ((F p)^[n] x) = a at h ⊢
  fin_cases a <;> norm_num at h ⊢ <;> omega

/-- A live prefix pays for every remaining horizon. On the first return the
phase is one, and the returning letter leaves the second balance unchanged. -/
theorem horizon_bound (safe : Safe p x) (ha : letter x = 0)
    (hl : 1 / 2 < (u : ℝ)) (hu : (u : ℝ) < 1) (k n : ℕ)
    (hn : 0 < n) (live : Live p x n) :
    1 ≤ (2 : ℝ) ^ balance p x n *
      (horizon p k ((F p)^[n] x, phase u (depth p x n)) : ℝ) := by
  induction k generalizing n with
  | zero =>
    simpa [horizon] using one_le_zpow₀ (by norm_num : (1 : ℝ) ≤ 2) (safe ha n hn live)
  | succ k ih =>
    have hd := live.pos hn
    have he := one_le_zpow₀ (by norm_num : (1 : ℝ) ≤ 2) (safe ha n hn live)
    have ht := zpow_pos (by norm_num : (0 : ℝ) < 2) (balance p x n)
    rw [horizon_val p k _ _ (phase_interior hl hu hd).2, phase_step u hd]
    apply (div_le_iff₀' ht).mp
    refine le_min ((div_le_iff₀' ht).mpr (by rwa [mul_one])) ?_
    rw [div_le_iff₀' ht, ← mul_assoc, ← zpow_add₀ (by norm_num : (2 : ℝ) ≠ 0),
      ← balance_succ, ← Function.iterate_succ_apply' (F p) n x]
    by_cases h : 0 < depth p x (n + 1)
    · apply ih (n + 1) (by omega)
      intro i hi
      rcases Nat.eq_or_lt_of_le (Nat.le_of_lt_succ hi) with rfl | hlt
      · exact h
      · exact live i hlt
    · obtain ⟨hd', he'⟩ := first_return hd h
      rw [hd', he', phase_zero hl, horizon_top]
      simpa using he

theorem certificate_start (safe : Safe p x) (ha : letter x = 0)
    (hl : 1 / 2 < (u : ℝ)) (hu : (u : ℝ) < 1) : certificate p (F p x, u) = 1 := by
  obtain ⟨hd, he, live⟩ := initial p ha
  apply le_antisymm (show certificate p (F p x, u) ≤ 1 from
    (certificate p (F p x, u)).property.2)
  apply le_iInf
  intro k
  have h := horizon_bound safe ha hl hu k 1 (by decide) live
  rw [hd, he, phase_one, Function.iterate_one, zpow_zero, one_mul] at h
  exact h

theorem rule_of_ae_safe (hf : Measurable (F p)) (hs : ∀ᵐ x ∂lineMeasure, Safe p x) :
    RuleThree p (certificate p) := by
  let : IsProbabilityMeasure lineMeasure := by unfold lineMeasure; infer_instance
  refine ⟨measurable_certificate hf, certificate_top p,
    Filter.Eventually.of_forall fun z _ h ↦ certificate_step p z.1 z.2 h, ?_⟩
  have h : ∀ᵐ z ∂squareMeasure, Safe p z.1 :=
    (Measure.quasiMeasurePreserving_fst (ν := lineMeasure)).ae hs
  exact h.mono fun _ hx ↦ certificate_start hx

/-- The orbit law excludes every finite scan witness exactly when the
interval map admits a balance certificate. -/
theorem ruleThree_iff (hf : MeasurePreserving (F p) lineMeasure lineMeasure)
    (P : RowLaw.Law 4) (hp : (P : Measure (RowLaw.W 4)) = lineMeasure.map (code p)) :
    (∃ U : I × I → I, RuleThree p U) ↔
      ∀ n, ∀ w : RowLaw.Word 4 n, RowLaw.witness w → RowLaw.prob P w = 0 := by
  rw [← ae_safe_iff hf.measurable P hp]
  exact ⟨fun ⟨_, hr⟩ ↦ ae_safe_of_rule hf hr,
    fun hs ↦ ⟨certificate p, rule_of_ae_safe hf.measurable hs⟩⟩

end EntropyFormula1324.ScanBalance
