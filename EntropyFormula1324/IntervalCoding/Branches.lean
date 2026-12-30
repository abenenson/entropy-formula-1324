import EntropyFormula1324.IntervalCoding.Cuts

/-! The law of each inverse branch and the resulting stationary process. -/

noncomputable section
open MeasureTheory Set Filter
open scoped unitInterval ENNReal
namespace EntropyFormula1324.IntervalCoding
open RowLaw

variable {k : ℕ} {p : Fin k → I → I} {l : I → Fin k}

theorem endpoints (j : Fin k) : 0 ≤ lo j ∧ hi j ≤ 1 := by
  have hk : 0 < (k : ℝ) := by exact_mod_cast Nat.zero_lt_of_lt j.isLt
  unfold hi lo
  rw [← add_div, div_le_iff₀ hk, one_mul]
  exact ⟨div_nonneg (Nat.cast_nonneg _) hk.le,
    by exact_mod_cast (show j.val + 1 ≤ k from j.isLt)⟩

theorem branch_cdf (hp : Normalized p) (hl : Partition l) (j : Fin k) (y : I) :
    lineMeasure.real {x | l x = j ∧ T p l x ≤ y} = area p j y := by
  have hm : Monotone (cumulative p j) :=
    fun _ _ h ↦ add_le_add_right (area_mono hp j h) (lo j)
  have ha : lo j ≤ cumulative p j y := (cumulative_zero p j).symm.le.trans
    (hm (show (0 : I) ≤ y from y.property.1))
  have hb : cumulative p j y ≤ hi j := (hm (show y ≤ (1 : I) from y.property.2)).trans
    (cumulative_one hp j).le
  let a : I := ⟨lo j, (endpoints j).1, ha.trans (hb.trans (endpoints j).2)⟩
  let b : I := ⟨cumulative p j y, (endpoints j).1.trans ha, hb.trans (endpoints j).2⟩
  calc
    _ = lineMeasure.real (Icc a b) := by
      apply measureReal_congr
      filter_upwards [OrderedDecoder.ae_ne_real (lo j), OrderedDecoder.ae_ne_real (hi j)]
        with x hx hx'
      change l x = j ∧ T p l x ≤ y ↔ lo j ≤ (x : ℝ) ∧ (x : ℝ) ≤ cumulative p j y
      rw [T_cut hp hl]
      constructor
      · rintro ⟨rfl, h⟩
        exact ⟨(hl.bounds x).1, h⟩
      · rintro ⟨h, h'⟩
        have e := hl.interior (lt_of_le_of_ne h (Ne.symm hx)) (lt_of_le_of_ne (h'.trans hb) hx')
        exact ⟨e, by rw [e]; exact h'⟩
    _ = _ := by
      rw [measureReal_def, lineMeasure, unitInterval.volume_Icc,
        ENNReal.toReal_ofReal (sub_nonneg.mpr ha)]
      exact add_sub_cancel_left (lo j) (area p j y)

theorem branch_integral (hp : Normalized p) (hl : Partition l) (j : Fin k)
    {B : Set I} (hB : MeasurableSet B) :
    lineMeasure.real {x | l x = j ∧ T p l x ∈ B} = ∫ y in B, (p j y : ℝ) ∂lineMeasure := by
  let ν := (lineMeasure.restrict {x | l x = j}).map (T p l)
  let ρ := lineMeasure.withDensity (fun y ↦ ENNReal.ofReal (p j y : ℝ))
  have hν (s : Set I) (hs : MeasurableSet s) :
      ν.real s = lineMeasure.real {x | l x = j ∧ T p l x ∈ s} := by
    unfold ν
    rw [map_measureReal_apply (measurable_T hp hl) hs,
      measureReal_restrict_apply (hs.preimage (measurable_T hp hl)), inter_comm]
    rfl
  have hρ (s : Set I) (hs : MeasurableSet s) :
      ρ s = ENNReal.ofReal (∫ y in s, (p j y : ℝ) ∂lineMeasure) := by
    rw [ofReal_integral_eq_lintegral_ofReal (int_coord (hp.1 j))
      (Eventually.of_forall fun y ↦ (p j y).property.1)]
    exact withDensity_apply _ hs
  have he : ν = ρ := by
    apply Measure.ext_of_Iic
    intro y
    rw [hρ _ measurableSet_Iic, ← ofReal_measureReal (measure_ne_top ν (Iic y)),
      hν _ measurableSet_Iic]
    exact congrArg ENNReal.ofReal (branch_cdf hp hl j y)
  rw [← hν B hB, measureReal_def, he, hρ B hB, ENNReal.toReal_ofReal]
  exact integral_nonneg fun y ↦ (p j y).property.1

theorem label_mass (hp : Normalized p) (hl : Partition l) (j : Fin k) :
    lineMeasure.real {x | l x = j} = 1 / (k : ℝ) := by
  simpa only [mem_univ, and_true, setIntegral_univ, hp.2.2 j] using
    branch_integral hp hl j MeasurableSet.univ

theorem map_T (hp : Normalized p) (hl : Partition l) :
    lineMeasure.map (T p l) = lineMeasure := by
  apply Measure.ext_of_Iic
  intro y
  apply (measureReal_eq_measureReal_iff (measure_ne_top _ _) (measure_ne_top _ _)).mp
  rw [map_measureReal_apply (measurable_T hp hl) measurableSet_Iic, line_cut]
  have e : T p l ⁻¹' Iic y = ⋃ j, {x | l x = j ∧ T p l x ≤ y} := by
    ext x
    simp
  rw [e, measureReal_iUnion_fintype]
  · exact (Finset.sum_congr rfl fun j _ ↦ branch_cdf hp hl j y).trans (sum_area hp y)
  · intro i j hij
    exact disjoint_left.mpr fun _ hi hj ↦ hij (hi.1.symm.trans hj.1)
  · intro j
    exact (hl.measurable (measurableSet_singleton j)).inter
      ((measurable_T hp hl) measurableSet_Iic)

def itinerary (p : Fin k → I → I) (l : I → Fin k) (x : I) : W k :=
  fun n ↦ l ((T p l)^[n] x)

theorem itinerary_shift (p : Fin k → I → I) (l : I → Fin k) (x : I) :
    shift 1 (itinerary p l x) = itinerary p l (T p l x) := by
  funext n
  simp only [shift, itinerary, Nat.one_add, Function.iterate_succ_apply]

theorem measurable_itinerary (hp : Normalized p) (hl : Partition l) :
    Measurable (itinerary p l) :=
  measurable_pi_iff.mpr fun n ↦ hl.measurable.comp ((measurable_T hp hl).iterate n)

def law (hp : Normalized p) (hl : Partition l) : Law k :=
  ⟨lineMeasure.map (itinerary p l), (Measure.isProbabilityMeasure_map_iff
    (measurable_itinerary hp hl).aemeasurable).mpr lineProb⟩

def Balanced (P : Law k) : Prop := ∀ j, mass P {w | w 0 = j} = 1 / (k : ℝ)

theorem stationary (hp : Normalized p) (hl : Partition l) : Stationary (law hp hl) := by
  change (lineMeasure.map (itinerary p l)).map (shift 1) = _
  rw [Measure.map_map (continuous_shift 1).measurable (measurable_itinerary hp hl),
    show shift 1 ∘ itinerary p l = itinerary p l ∘ T p l from funext (itinerary_shift p l),
    ← Measure.map_map (measurable_itinerary hp hl) (measurable_T hp hl), map_T hp hl]
  rfl

theorem balanced (hp : Normalized p) (hl : Partition l) : Balanced (law hp hl) := by
  intro j
  change (lineMeasure.map (itinerary p l)).real {w | w 0 = j} = _
  rw [map_measureReal_apply (measurable_itinerary hp hl)
    (measurableSet_eq_fun (measurable_pi_apply 0) measurable_const)]
  exact label_mass hp hl j

end EntropyFormula1324.IntervalCoding
