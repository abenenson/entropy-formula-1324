import EntropyFormula1324.Fragments.Integrated

/-! One witness per positive input cell, common to every residue. -/

noncomputable section
namespace EntropyFormula1324.Fragments
open Finset Trace

variable {D r : ℕ} {μ ν : TraceMeasure D} {i : Fin D} {L : Lists D}

structure Plan (μ : TraceMeasure D) (i : Fin D) (r : ℕ) (L : Lists D) : Prop where
  rebuild : Rebuild L
  pieces : ∀ x, 0 < μ.wt x → ∃ w, Witness x w ∧ ∀ k, Cuts i r k w (L k x)

theorem plan_exists (v : Valid μ) (i : Fin D) (r : ℕ) : ∃ L, Plan μ i r L := by
  have aux (x : Tracks D) : ∃ F : ℕ → List (Tracks D),
      (∀ k, F k ≠ []) ∧ (∀ k j, (F k).flatMap (fun t => t j) = x j) ∧
      (0 < μ.wt x → ∃ w, Witness x w ∧ ∀ k, Cuts i r k w (F k)) := by
    by_cases hx : 0 < μ.wt x
    · obtain ⟨w, hw⟩ := v x hx
      choose F hF using fun k => cuts_exist i r k w
      exact ⟨F, fun k => (hF k).ne, fun k j => ((hF k).cat j).trans (congrFun hw.2 j),
        fun _ => ⟨w, hw, hF⟩⟩
    exact ⟨fun _ => [x], by simp, by simp, fun h => (hx h).elim⟩
  choose F hF using aux
  exact ⟨fun k x => F x k, ⟨fun k x => (hF x).1 k, fun k x => (hF x).2.1 k⟩,
    fun x => (hF x).2.2⟩

theorem Plan.support (p : Plan μ i r L) (h : Transport μ ν r L) (hr : 0 < r) :
    Valid ν ∧ ∀ z, 0 < ν.wt z → (row i z).length ≤ r := by
  have step (z : Tracks D) (hz : 0 < ν.wt z) : Allowed z ∧ (row i z).length ≤ r := by
    obtain ⟨k, hk, x, hx, hm⟩ := (h.support hr z).mp hz
    obtain ⟨w, hw, c⟩ := p.pieces x hx
    exact ⟨(c k).valid hw.1 z hm, ((c k).size hk).1 z hm⟩
  exact ⟨fun z hz => (step z hz).1, fun z hz => (step z hz).2⟩

theorem Plan.short_bound (p : Plan μ i r L) (h : Transport μ ν r L) (hr : 0 < r) :
    ν.eval (short i r) ≤ 2 * μ.mass := by
  rw [mul_comm, ← μ.eval_const]
  apply h.upper hr
  intro k hk
  apply μ.eval_le
  intro x hx
  obtain ⟨w, _, c⟩ := p.pieces x hx
  exact ((c k).size hk).2.trans (by split <;> norm_num)

theorem Plan.full_integral (p : Plan μ i r L) (h : Transport μ ν r L) (hr : 0 < r)
    (f : Bits → ℝ) : ν.eval (full i r f) = weighted μ i r f / r := by
  rw [eq_div_iff (Nat.cast_pos.mpr hr : (0:ℝ) < r).ne', mul_comm, h.swap]
  apply μ.eval_eq
  intro x hx
  obtain ⟨w, hw, c⟩ := p.pieces x hx
  have eq : row i x = readRow i w := by rw [← hw.2]; rfl
  rw [eq, ← score_sum hr]
  exact sum_congr rfl fun k hk => (c k).full_eq (mem_range.mp hk) hr f

theorem wrong_length {a : Bits} (ha : a.length ≠ r) (w : Bits) :
    windows r (point a) w = 0 := by
  induction w with
  | nil => rfl
  | cons b w ih =>
    rw [windows, ih, add_zero, start]
    split
    next e =>
      have ne : (b :: w).take r ≠ a := by
        intro he
        exact ha (by rw [← he, List.length_take, min_eq_left e])
      exact ite_eq_right ne
    rfl

/-- The full-word statement restricts the marginal on the left, even when
the output also contains short words. -/
theorem Plan.full_marginal (p : Plan μ i r L) (h : Transport μ ν r L) (hr : 0 < r)
    (a : Bits) :
    (if a.length = r then marginal ν i a else 0) = occurrences μ i r a / r := by
  by_cases ha : a.length = r
  · rw [ite_eq_left ha, marginal, Table.marginal_eval, occurrences, ← p.full_integral h hr]
    apply ν.eval_eq
    intro t _
    by_cases e : row i t = a
    · simp [full, e, ha, point]
    simp [full, point, e]
  rw [ite_eq_right ha]
  simp [occurrences, weighted, wrong_length ha, Table.eval_const]

theorem Plan.mass_bound (p : Plan μ i r L) (h : Transport μ ν r L) (hr : 0 < r)
    (hi : lengthIntegral μ i = 1) : ν.mass ≤ 1 / (r : ℝ) + 2 * μ.mass := by
  have pos := (Nat.cast_pos.mpr hr : (0:ℝ) < r)
  have le : ν.mass ≤ ν.eval (fun t => (1 / (r:ℝ)) * (row i t).length + short i r t) := by
    apply ν.eval_le
    intro t ht
    have bound := (p.support h hr).2 t ht
    rcases bound.eq_or_lt with e | e
    · rw [short, e, ite_eq_right (lt_irrefl _), add_zero, one_div, inv_mul_cancel₀ pos.ne']
    rw [short, ite_eq_left e]
    exact le_add_of_nonneg_left (mul_nonneg (one_div_pos.mpr pos).le (Nat.cast_nonneg _))
  have len := (p.rebuild.lengths h hr i).trans hi
  unfold lengthIntegral at len
  rw [Table.eval_add, Table.eval_mul, len, mul_one] at le
  exact le.trans (add_le_add le_rfl (p.short_bound h hr))

end EntropyFormula1324.Fragments
