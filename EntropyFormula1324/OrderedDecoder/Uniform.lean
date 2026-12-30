import EntropyFormula1324.OrderedDecoder.Rank
import Mathlib.Topology.Semicontinuity.Basic

/-! # The distribution of the rank

On a compact set first take the extreme word, then the extreme tie coordinate
in its closed fibre. This lets us bound a measurable set by lexicographic
cuts using inner regularity, without a continuity assumption on the rank.
-/

noncomputable section
open MeasureTheory Set
open scoped unitInterval
namespace EntropyFormula1324.OrderedDecoder
open RowLaw

variable {k : ℕ}

def cut (w : W k) (J : Set I) : Set (W k × I) :=
  ({v | toLex v < toLex w} ×ˢ univ) ∪ ({w} ×ˢ J)

theorem compact_max {K : Set (W k × I)} (hc : IsCompact K) (hne : K.Nonempty) :
    ∃ z ∈ K, K ⊆ cut z.1 (Iic z.2) := by
  have hs : UpperSemicontinuous (fun z : W k × I ↦ toLex z.1) := by
    apply upperSemicontinuous_iff_isOpen_preimage.mpr
    intro w
    exact (isOpen_lex k).preimage
      (continuous_fst.prodMk (continuous_const (y := ofLex w)))
  obtain ⟨a, ha, hm⟩ := UpperSemicontinuousOn.exists_isMaxOn hne hc
    (hs.upperSemicontinuousOn K)
  have hf : IsClosed {z : W k × I | z.1 = a.1} :=
    isClosed_eq continuous_fst continuous_const
  obtain ⟨z, ⟨hz, he⟩, ht⟩ := (hc.inter_right hf).exists_isMaxOn
    ⟨a, ha, rfl⟩ continuous_snd.continuousOn
  refine ⟨z, hz, ?_⟩
  intro y hy
  change z.1 = a.1 at he
  rcases (isMaxOn_iff.mp hm y hy).lt_or_eq with h | h
  · left
    exact ⟨show toLex y.1 < toLex z.1 by rw [he]; exact h, mem_univ _⟩
  · have e : y.1 = a.1 := toLex.injective h
    exact Or.inr ⟨e.trans he.symm, isMaxOn_iff.mp ht y ⟨hy, e⟩⟩

theorem compact_min {K : Set (W k × I)} (hc : IsCompact K) (hne : K.Nonempty) :
    ∃ z ∈ K, K ⊆ (cut z.1 (Iio z.2))ᶜ := by
  have hs : LowerSemicontinuous (fun z : W k × I ↦ toLex z.1) := by
    apply lowerSemicontinuous_iff_isOpen_preimage.mpr
    intro w
    exact (isOpen_lex k).preimage
      ((continuous_const (y := ofLex w)).prodMk continuous_fst)
  obtain ⟨a, ha, hm⟩ := LowerSemicontinuousOn.exists_isMinOn hne hc
    (hs.lowerSemicontinuousOn K)
  have hf : IsClosed {z : W k × I | z.1 = a.1} :=
    isClosed_eq continuous_fst continuous_const
  obtain ⟨z, ⟨hz, he⟩, ht⟩ := (hc.inter_right hf).exists_isMinOn
    ⟨a, ha, rfl⟩ continuous_snd.continuousOn
  refine ⟨z, hz, ?_⟩
  change z.1 = a.1 at he
  rintro y hy (⟨hl, -⟩ | ⟨heq, hl⟩)
  · exact (not_lt_of_ge (isMinOn_iff.mp hm y hy))
      (show toLex y.1 < toLex a.1 by rw [← he]; exact hl)
  · have e : y.1 = z.1 := heq
    exact (not_lt_of_ge (isMinOn_iff.mp ht y ⟨hy, e.trans he⟩)) hl

variable (μ : Measure (W k)) [IsProbabilityMeasure μ]

theorem cut_mass (z : W k × I) {J : Set I} (hJ : MeasurableSet J)
    (hv : volume J = ENNReal.ofReal z.2) :
    (μ.prod volume).real (cut z.1 J) = (rank μ z : ℝ) := by
  have hd : Disjoint ({v | toLex v < toLex z.1} ×ˢ (univ : Set I)) ({z.1} ×ˢ J) := by
    apply disjoint_left.mpr
    rintro y ⟨hl, -⟩ ⟨he, -⟩
    exact (show toLex y.1 < toLex z.1 from hl).ne (congrArg toLex (show y.1 = z.1 from he))
  have hr : volume.real J = (z.2 : ℝ) := by
    rw [Measure.real, hv, ENNReal.toReal_ofReal z.2.property.1]
  rw [cut, measureReal_union hd ((measurableSet_singleton _).prod hJ),
    measureReal_prod_prod, measureReal_prod_prod, probReal_univ, mul_one, hr, mul_comm]
  rfl

theorem compact_bound {S : Set (W k × I)} (hs : MeasurableSet S) {b : ℝ} (hb : 0 ≤ b)
    (h : ∀ K ⊆ S, IsCompact K → K.Nonempty → (μ.prod volume).real K ≤ b) :
    (μ.prod volume).real S ≤ b := by
  by_contra! hlt
  have h' := (ENNReal.ofReal_lt_iff_lt_toReal hb (measure_ne_top (μ.prod volume) S)).mpr hlt
  obtain ⟨K, hk, hc, hm⟩ := hs.exists_lt_isCompact h'
  have hn : K.Nonempty := nonempty_of_measure_ne_zero (ne_of_gt (lt_of_le_of_lt bot_le hm))
  exact (not_lt_of_ge (h K hk hc hn))
    ((ENNReal.ofReal_lt_iff_lt_toReal hb (measure_ne_top (μ.prod volume) K)).mp hm)

theorem rank_cdf (x : I) : (μ.prod volume).real (rank μ ⁻¹' Iic x) = (x : ℝ) := by
  have hs := measurable_rank μ (measurableSet_Iic (a := x))
  apply le_antisymm
  · apply compact_bound μ hs x.property.1
    intro K hk hc hn
    obtain ⟨z, hz, hsub⟩ := compact_max hc hn
    refine (measureReal_mono hsub).trans ?_
    rw [cut_mass μ z measurableSet_Iic (unitInterval.volume_Iic z.2)]
    exact hk hz
  · have h : (μ.prod volume).real (rank μ ⁻¹' Iic x)ᶜ ≤ 1 - (x : ℝ) := by
      apply compact_bound μ hs.compl (sub_nonneg.mpr x.property.2)
      intro K hk hc hn
      obtain ⟨z, hz, hsub⟩ := compact_min hc hn
      have hm : MeasurableSet (cut z.1 (Iio z.2)) :=
        (((isOpen_lex k).preimage (continuous_id.prodMk
          (continuous_const (y := z.1)))).measurableSet.prod MeasurableSet.univ).union
          ((measurableSet_singleton _).prod measurableSet_Iio)
      refine (measureReal_mono hsub).trans ?_
      rw [measureReal_compl hm, probReal_univ,
        cut_mass μ z measurableSet_Iio (unitInterval.volume_Iio z.2)]
      exact sub_le_sub_left (show (x : ℝ) ≤ rank μ z from
        (lt_of_not_ge (show ¬rank μ z ≤ x from hk hz)).le) _
    rw [measureReal_compl hs, probReal_univ] at h
    linarith only [h]

theorem map_rank : (μ.prod lineMeasure).map (rank μ) = lineMeasure := by
  unfold lineMeasure
  apply Measure.ext_of_Iic
  intro x
  rw [Measure.map_apply (measurable_rank μ) measurableSet_Iic, unitInterval.volume_Iic,
    ← rank_cdf μ x, ofReal_measureReal]

end EntropyFormula1324.OrderedDecoder
