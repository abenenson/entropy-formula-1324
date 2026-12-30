import EntropyFormula1324.Fragments.Table

/-! Finite geometric code estimates, including the point mass at zero. -/

noncomputable section
namespace EntropyFormula1324.Fragments
open Finset Real

def geom (y : ℝ) (n : ℕ) := (1+y)⁻¹ * (y / (1+y))^n

variable {x y : ℝ}

theorem geom_nn (hy : 0 ≤ y) (n : ℕ) : 0 ≤ geom y n := by
  have h := add_nonneg zero_le_one hy
  exact mul_nonneg (inv_nonneg.mpr h) (pow_nonneg (div_nonneg hy h) _)

theorem geom_pos (hy : 0 < y) (n : ℕ) : 0 < geom y n := by
  have h := add_pos zero_lt_one hy
  exact mul_pos (inv_pos.mpr h) (pow_pos (div_pos hy h) _)

theorem geom_sum (hy : 0 ≤ y) (s : Finset ℕ) : ∑ n ∈ s, geom y n ≤ 1 := by
  let z := y / (1+y)
  have h := add_pos_of_pos_of_nonneg zero_lt_one hy
  have hz : 0 ≤ z := div_nonneg hy h.le
  have he : (1+y)⁻¹ + z = 1 := by
    rw [← one_div, show z = y / (1+y) from rfl, ← add_div, div_self h.ne']
  have aux (k : ℕ) : ∑ n ∈ range k, geom y n + z^k = 1 := by
    induction k with
    | zero => simp
    | succ k ih =>
      rw [sum_range_succ, add_assoc, pow_succ', geom]
      change (∑ n ∈ range k, geom y n) + ((1+y)⁻¹ * z^k + z * z^k) = 1
      rw [← add_mul, he, one_mul, ih]
  have sub : s ⊆ range (s.sup id + 1) :=
    fun n hn => mem_range.mpr (Nat.lt_succ_of_le (le_sup (f := id) hn))
  exact (sum_le_sum_of_subset_of_nonneg sub fun n _ _ => geom_nn hy n).trans
    ((le_add_of_nonneg_right (pow_nonneg hz _)).trans_eq (aux _))

theorem geom_log (hy : 0 ≤ y) (n : ℕ) :
    -log (geom y n) = log (1+y) + n * log (1+1/y) := by
  rcases hy.eq_or_lt with h | h
  · subst y
    cases n <;> simp [geom]
  have hp := add_pos zero_lt_one h
  have he : 1+1/y = (y/(1+y))⁻¹ := by
    rw [inv_div, add_div, div_self h.ne', add_comm]
  rw [geom, log_mul (inv_ne_zero hp.ne') (pow_ne_zero _ (div_pos h hp).ne'),
    log_inv, log_pow, he, log_inv]
  ring

theorem correction_le (hy : 0 ≤ y) : y * log (1+1/y) ≤ 1 := by
  rcases hy.eq_or_lt with h | h
  · simp [← h]
  have a := log_le_sub_one_of_pos (add_pos zero_lt_one (one_div_pos.mpr h))
  rw [add_sub_cancel_left] at a
  exact (mul_le_mul_of_nonneg_left a hy).trans_eq (mul_one_div_cancel h.ne')

/-- Arbitrary finite support in the naturals, with the law indexed by length itself. -/
theorem geometric_length (s : Finset ℕ) (p : s → ℝ) (hn : ∀ i, 0 ≤ p i)
    (hp : ∑ i, p i = 1) (mean : ∑ i, p i * (i.val : ℝ) = y) :
    Entropy.H p ≤ 1 + log (1+y) := by
  have hterm (i : s) : 0 ≤ p i * (i.val : ℝ) := mul_nonneg (hn i) (Nat.cast_nonneg _)
  have hy : 0 ≤ y := (sum_nonneg fun i _ => hterm i).trans_eq mean
  have pos (i : s) (hi : 0 < p i) : 0 < geom y i.val := by
    rcases hy.eq_or_lt with h | h
    · have le : p i * (i.val : ℝ) ≤ y :=
        (single_le_sum (f := fun j : s => p j * (j.val : ℝ))
          (fun j _ => hterm j) (mem_univ i)).trans_eq mean
      have hz : i.val = 0 := by
        by_contra e
        exact (mul_pos hi (Nat.cast_pos.mpr (Nat.pos_of_ne_zero e))).not_ge (le.trans_eq h.symm)
      simp [geom, hz, ← h]
    exact geom_pos h _
  refine (Entropy.H_le_cross (q := fun i : s => geom y i.val) hn hp
    (fun _ => geom_nn hy _) (by rw [sum_coe_sort]; exact geom_sum hy s) pos).trans ?_
  simp only [geom_log hy, mul_add, sum_add_distrib, ← mul_assoc, ← sum_mul, hp, mean, one_mul]
  linarith only [correction_le hy]

def psi (x : ℝ) := x * log (2 * exp 1 * (1+1/x))

theorem psi_eq (hx : 0 < x) : psi x = x * (log 2 + 1 + log (1+1/x)) := by
  have h : (0 : ℝ) < 2 := by norm_num
  rw [psi, log_mul (mul_pos h (exp_pos _)).ne' (add_pos zero_lt_one (one_div_pos.mpr hx)).ne',
    log_mul h.ne' (exp_pos _).ne', log_exp]

theorem psi_strict (hx : 0 < x) (h : x < y) : psi x < psi y := by
  have hy := hx.trans h
  let u := 1+1/x
  let v := 1+1/y
  have hu : 0 < u := add_pos zero_lt_one (one_div_pos.mpr hx)
  have hv : 0 < v := add_pos zero_lt_one (one_div_pos.mpr hy)
  have step : x * (u/v) < y := by
    rw [← mul_div_assoc, div_lt_iff₀ hv]
    unfold u v
    rw [mul_add, mul_add, mul_one, mul_one, mul_one_div_cancel hx.ne', mul_one_div_cancel hy.ne']
    exact add_lt_add_left h 1
  have a := log_le_sub_one_of_pos (div_pos hu hv)
  rw [log_div hu.ne' hv.ne'] at a
  have b := mul_le_mul_of_nonneg_left a hx.le
  have c := mul_le_mul_of_nonneg_right h.le (log_nonneg (show (1:ℝ) ≤ 2 by norm_num))
  have d := mul_le_mul_of_nonneg_right h.le (log_nonneg
    (show 1 ≤ v from le_add_of_nonneg_right (one_div_pos.mpr hy).le))
  rw [psi_eq hx, psi_eq hy]
  change x * (log 2 + 1 + log u) < y * (log 2 + 1 + log v)
  linarith only [step, b, c, d]

theorem psi_mono (hx : 0 < x) (h : x ≤ y) : psi x ≤ psi y :=
  h.eq_or_lt.elim (fun e => (congrArg psi e).le) fun e => (psi_strict hx e).le

theorem overhead (hx : 0 < x) :
    x * (log 2 + log (1+1/x)) + log (1+x) ≤ psi x := by
  rw [psi_eq hx]
  linarith only [log_le_sub_one_of_pos (add_pos zero_lt_one hx)]

end EntropyFormula1324.Fragments
