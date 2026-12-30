import EntropyFormula1324.RowLaw
import EntropyFormula1324.Statement
import Mathlib.Order.PiLex

/-! # Lexicographic cuts and the rank with a tie coordinate -/

noncomputable section
open MeasureTheory Set
open scoped unitInterval
namespace EntropyFormula1324.OrderedDecoder
open RowLaw

variable {k n : ℕ}

/-- The first unequal letter decides the comparison, starting at index zero. -/
theorem lex_iff (v w : W k) : toLex v < toLex w ↔
    ∃ i, (∀ j < i, v j = w j) ∧ v i < w i := Iff.rfl

theorem pref_lt_imp_lt {v w : W k} (h : toLex (pref n v) < toLex (pref n w)) :
    toLex v < toLex w := by
  obtain ⟨i, he, hl⟩ := h
  exact ⟨i.val, fun j hj ↦ he ⟨j, hj.trans i.isLt⟩ hj, hl⟩

theorem lex_iff_pref (v w : W k) : toLex v < toLex w ↔
    ∃ m, toLex (pref m v) < toLex (pref m w) := by
  constructor
  · rintro ⟨i, he, hl⟩
    exact ⟨i + 1, Fin.last i, fun j hj ↦ he j.val hj, hl⟩
  · rintro ⟨m, hm⟩
    exact pref_lt_imp_lt hm

theorem isOpen_lex (k : ℕ) : IsOpen {p : W k × W k | toLex p.1 < toLex p.2} := by
  simp only [lex_iff_pref, ofPred_exists]
  apply isOpen_iUnion
  intro m
  exact (isOpen_discrete {p : Word k m × Word k m | toLex p.1 < toLex p.2}).preimage
    (((continuous_pref m).comp continuous_fst).prodMk ((continuous_pref m).comp continuous_snd))

theorem measurableSet_lex (k : ℕ) :
    MeasurableSet {p : W k × W k | toLex p.1 < toLex p.2} :=
  (isOpen_lex k).measurableSet

variable (μ : Measure (W k))

def left (w : W k) : ℝ := μ.real {v | toLex v < toLex w}

def atom (w : W k) : ℝ := μ.real {w}

def lower (p : Word k n) : ℝ := μ.real {v | toLex (pref n v) < toLex p}

def upper (p : Word k n) : ℝ := μ.real {v | toLex (pref n v) ≤ toLex p}

variable [IsProbabilityMeasure μ]

theorem measurable_left : Measurable (left μ) :=
  (measurable_measure_prodMk_right (μ := μ) (measurableSet_lex k)).ennreal_toReal

theorem measurable_atom : Measurable (atom μ) :=
  (measurable_measure_prodMk_right (μ := μ)
    (show MeasurableSet {p : W k × W k | p.1 = p.2} from
      measurableSet_eq_fun measurable_fst measurable_snd)).ennreal_toReal

theorem left_add_atom (w : W k) :
    left μ w + atom μ w = μ.real {v | toLex v ≤ toLex w} := by
  have h : {v | toLex v ≤ toLex w} = {v | toLex v < toLex w} ∪ {w} := by
    ext v
    change toLex v ≤ toLex w ↔ toLex v < toLex w ∨ v = w
    rw [le_iff_lt_or_eq, toLex_inj]
    exact Iff.rfl
  rw [h, measureReal_union _ (measurableSet_singleton w)]
  · rfl
  · exact disjoint_singleton_right.mpr (lt_irrefl (toLex w))

omit [IsProbabilityMeasure μ] in
theorem rank_bounds (w : W k) (t : I) :
    left μ w + (t : ℝ) * atom μ w ∈ Icc (left μ w) (left μ w + atom μ w) := by
  have hb : 0 ≤ atom μ w := measureReal_nonneg
  exact ⟨le_add_of_nonneg_right (mul_nonneg t.property.1 hb),
    add_le_add_right (mul_le_of_le_one_left hb t.property.2) _⟩

/-- The same affine formula covers both endpoints and zero singleton masses. -/
def rank (z : W k × I) : I :=
  ⟨left μ z.1 + (z.2 : ℝ) * atom μ z.1, by
    have h := rank_bounds μ z.1 z.2
    refine ⟨le_trans (show 0 ≤ left μ z.1 from measureReal_nonneg) h.1, h.2.trans ?_⟩
    rw [left_add_atom]
    exact measureReal_le_one⟩

theorem rank_val (w : W k) (t : I) :
    (rank μ (w, t) : ℝ) = left μ w + (t : ℝ) * atom μ w := rfl

theorem measurable_rank : Measurable (rank μ) :=
  (((measurable_left μ).comp measurable_fst).add
    ((measurable_subtype_coe.comp measurable_snd).mul
      ((measurable_atom μ).comp measurable_fst))).subtype_mk

theorem upper_eq (p : Word k n) : upper μ p = lower μ p + μ.real (cyl p) := by
  have h : {v | toLex (pref n v) ≤ toLex p} =
      {v | toLex (pref n v) < toLex p} ∪ cyl p := by
    ext v
    change toLex (pref n v) ≤ toLex p ↔ toLex (pref n v) < toLex p ∨ pref n v = p
    rw [le_iff_lt_or_eq, toLex_inj]
    exact Iff.rfl
  unfold upper lower
  rw [h, measureReal_union _ (clopen_cyl p).2.measurableSet]
  exact disjoint_left.mpr fun v hv (he : pref n v = p) ↦
    (show toLex (pref n v) < toLex p from hv).ne (congrArg toLex he)

theorem upper_le_lower {p q : Word k n} (h : toLex p < toLex q) :
    upper μ p ≤ lower μ q :=
  measureReal_mono fun _ hv ↦ lt_of_le_of_lt hv h

theorem rank_mem_prefix (n : ℕ) (z : W k × I) :
    (rank μ z : ℝ) ∈ Icc (lower μ (pref n z.1)) (upper μ (pref n z.1)) := by
  have h := rank_bounds μ z.1 z.2
  refine ⟨le_trans ?_ h.1, h.2.trans ?_⟩
  · exact measureReal_mono fun _ hv ↦ pref_lt_imp_lt hv
  · rw [left_add_atom]
    exact measureReal_mono fun _ hv ↦ le_of_not_gt fun hg ↦
      (not_lt_of_ge hv) (pref_lt_imp_lt hg)

end EntropyFormula1324.OrderedDecoder
