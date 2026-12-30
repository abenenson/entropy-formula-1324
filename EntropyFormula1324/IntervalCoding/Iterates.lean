import EntropyFormula1324.IntervalCoding

/-! One full-measure set gives the rank at every time with the original tie coordinate. -/

open MeasureTheory
open scoped unitInterval
namespace EntropyFormula1324.IntervalCoding
open RowLaw

/-- For a stationary law with equal letter masses on a nonempty finite alphabet
and a compatible partition, the following holds almost surely for a word drawn
from the law and an independent uniform tie coordinate. At every time n, iterating
`T` n times from the rank gives the rank of the word shifted by n with the same tie
coordinate. -/
theorem T_iterate_rank {k : ℕ} [NeZero k] {P : Law k} {l : I → Fin k}
    (hP : Stationary P) (hb : Balanced P) (hl : Partition l) :
    ∀ᵐ z ∂(P : Measure (W k)).prod lineMeasure, ∀ n : ℕ,
      (T (weights P) l)^[n] (OrderedDecoder.rank P z) =
        OrderedDecoder.rank P (shift n z.1, z.2) := by
  let μ := (P : Measure (W k)).prod lineMeasure
  have ha : MeasurePreserving advance μ μ := ⟨measurable_advance, map_advance hP⟩
  have steps : ∀ n : ℕ, ∀ᵐ z ∂μ,
      T (weights P) l (OrderedDecoder.rank P (advance^[n] z)) =
        OrderedDecoder.rank P (advance (advance^[n] z)) :=
    fun n ↦ (ha.iterate n).quasiMeasurePreserving.ae (T_rank hP hb hl)
  filter_upwards [ae_all_iff.mpr steps] with z hz
  have orbit (n : ℕ) : advance^[n] z = (shift n z.1, z.2) := by
    induction n with
    | zero =>
      exact Prod.ext (funext fun i ↦ congrArg z.1 (Nat.zero_add i).symm) rfl
    | succ n ih =>
      rw [Function.iterate_succ_apply', ih]
      change (shift 1 (shift n z.1), z.2) = _
      exact Prod.ext (funext fun i ↦ congrArg z.1 (Nat.add_assoc n 1 i).symm) rfl
  intro n
  rw [← orbit n]
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [Function.iterate_succ_apply', ih, Function.iterate_succ_apply']
    exact hz n

theorem F_iterate_rank {P : Law 4} (hP : Stationary P) (hb : Balanced P) :
    ∀ᵐ z ∂(P : Measure (W 4)).prod lineMeasure, ∀ n : ℕ,
      (F (weights P))^[n] (OrderedDecoder.rank P z) =
        OrderedDecoder.rank P (shift n z.1, z.2) :=
  T_iterate_rank hP hb letter_partition

theorem G_iterate_rank {P : Law 2} (hP : Stationary P) (hb : Balanced P) :
    ∀ᵐ z ∂(P : Measure (W 2)).prod lineMeasure, ∀ n : ℕ,
      (G (weights P))^[n] (OrderedDecoder.rank P z) =
        OrderedDecoder.rank P (shift n z.1, z.2) :=
  T_iterate_rank hP hb half_partition

end EntropyFormula1324.IntervalCoding
