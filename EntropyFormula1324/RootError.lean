import EntropyFormula1324.FiniteCorollary
import Mathlib.Analysis.Complex.ExponentialBounds

/-! # A finite error bound for the roots of the avoider counts -/

namespace EntropyFormula1324
open Growth1324 Real

/-- Counting the two possible letters on one row gives the elementary strip bound
`Strip.L ≤ 16` used here. No optimality is claimed for this constant. -/
theorem L_le_sixteen : Strip.L ≤ 16 := by
  have h := Strip.log_strip_bound (D := 1) (t := 1) (by decide) (by decide)
  rw [EdgeBound.strip_eq, Cuts.B_one_card] at h
  apply (log_le_log_iff Strip.L_pos (by norm_num)).mp
  rw [show (16 : ℝ) = 2 ^ 4 by norm_num, log_pow]
  rw [show (4 : ℝ) = 2 ^ 2 by norm_num, log_pow] at h
  norm_num at h ⊢
  linarith only [h]

private theorem root_coefficient :
    16 * ((3 * log Strip.L + 2 * log 4 + 6) * 2 ^ (1 / 3 : ℝ)) ≤ 345 := by
  have c : 3 * log Strip.L + 2 * log 4 + 6 ≤ 17.1 := by
    have h := log_le_log Strip.L_pos L_le_sixteen
    rw [show (16 : ℝ) = 2 ^ 4 by norm_num, log_pow] at h
    rw [show (4 : ℝ) = 2 ^ 2 by norm_num, log_pow]
    norm_num at h ⊢
    linarith only [h, log_two_lt_d9]
  have cube : (2 : ℝ) ^ (1 / 3 : ℝ) ≤ 1.26 := by
    rw [one_div, rpow_inv_le_iff_of_pos (by norm_num) (by norm_num) (by norm_num),
      rpow_ofNat]
    norm_num
  calc
    _ ≤ 16 * (17.1 * 1.26) :=
      mul_le_mul_of_nonneg_left (mul_le_mul c cube (by positivity) (by norm_num)) (by norm_num)
    _ ≤ 345 := by norm_num

/-- The tangent to `log` at 2 gives `1 + 4 * log t ≤ 2 * t` for the fourth root `t` of `u`. -/
private theorem profile_bound {u : ℝ} (hu : 1 ≤ u) :
    u ^ (2 / 3 : ℝ) * (1 + log u) ^ (1 / 3 : ℝ) ≤
      2 ^ (1 / 3 : ℝ) * u ^ (-(1 / 4) : ℝ) * u := by
  have up := zero_lt_one.trans_le hu
  have h : 1 + log u ≤ 2 * u ^ (1 / 4 : ℝ) := by
    have t := log_le_sub_one_of_pos (show 0 < u ^ (1 / 4 : ℝ) / 2 by positivity)
    rw [log_div (by positivity) (by norm_num), log_rpow up] at t
    linarith only [t, log_two_lt_d9]
  calc
    _ ≤ u ^ (2 / 3 : ℝ) * (2 * u ^ (1 / 4 : ℝ)) ^ (1 / 3 : ℝ) :=
      mul_le_mul_of_nonneg_left (rpow_le_rpow (add_nonneg zero_le_one (log_nonneg hu))
        h (by norm_num)) (by positivity)
    _ = _ := by
      rw [mul_rpow (by norm_num) (by positivity), ← rpow_mul up.le, mul_left_comm,
        ← rpow_add up, show (2 / 3 : ℝ) + 1 / 4 * (1 / 3) = -(1 / 4) + 1 by norm_num,
        rpow_add_one up.ne', mul_assoc]

/-- For every positive length n, the nth root of the avoider count is at most
the growth rate and falls short by at most 345 divided by the fourth root of n.
This estimate is too slow for useful numerical precision. No optimality is claimed for 345. -/
theorem root_error (n : ℕ) (hn : 1 ≤ n) :
    0 ≤ Strip.L - (a n : ℝ) ^ (1 / (n : ℝ)) ∧
    Strip.L - (a n : ℝ) ^ (1 / (n : ℝ)) ≤ 345 * (n : ℝ) ^ (-(1 / 4) : ℝ) := by
  have np : 0 < (n : ℝ) := Nat.cast_pos.mpr hn
  let C := 3 * log Strip.L + 2 * log 4 + 6
  have hc : 0 ≤ C := by
    have hL := log_nonneg Strip.one_le_L
    have h4 := log_nonneg (by norm_num : (1 : ℝ) ≤ 4)
    unfold C
    positivity
  let x := ((n : ℝ) * log Strip.L - log (a n)) / n
  obtain ⟨lo, hi⟩ := log_deficit_bounds n hn
  have hx : 0 ≤ x := div_nonneg lo np.le
  have upper : x ≤ C * 2 ^ (1 / 3 : ℝ) * (n : ℝ) ^ (-(1 / 4) : ℝ) := by
    apply (div_le_iff₀ np).mpr
    refine hi.trans ?_
    simpa only [C, mul_assoc] using mul_le_mul_of_nonneg_left
      (profile_bound (u := n) (by exact_mod_cast hn)) hc
  have root : (a n : ℝ) ^ (1 / (n : ℝ)) = Strip.L * exp (-x) := by
    unfold x
    rw [Strip.root_eq, sub_div, mul_div_cancel_left₀ _ np.ne', neg_sub, exp_sub,
      exp_log Strip.L_pos, mul_div_cancel₀ _ Strip.L_pos.ne']
  rw [root, ← mul_one_sub]
  constructor
  · exact mul_nonneg Strip.L_pos.le (sub_nonneg.mpr (exp_le_one_iff.mpr (neg_nonpos.mpr hx)))
  calc
    _ ≤ Strip.L * x := mul_le_mul_of_nonneg_left (by linarith only [one_sub_le_exp_neg x])
      Strip.L_pos.le
    _ ≤ 16 * (C * 2 ^ (1 / 3 : ℝ) * (n : ℝ) ^ (-(1 / 4) : ℝ)) :=
      mul_le_mul L_le_sixteen upper hx (by norm_num)
    _ ≤ _ := by
      rw [← mul_assoc]
      exact mul_le_mul_of_nonneg_right root_coefficient (by positivity)

/-- For positive ε, the nth root of the avoider count is within ε of the growth rate
whenever n is at least `(345 / ε) ^ 4`. -/
theorem root_accuracy {ε : ℝ} (hε : 0 < ε) (n : ℕ) (hn : (345 / ε) ^ 4 ≤ (n : ℝ)) :
    |Strip.L - (a n : ℝ) ^ (1 / (n : ℝ))| ≤ ε := by
  have np : 0 < (n : ℝ) := lt_of_lt_of_le (by positivity) hn
  obtain ⟨lo, hi⟩ := root_error n (Nat.cast_pos.mp np)
  rw [abs_of_nonneg lo]
  refine hi.trans ?_
  rw [rpow_neg np.le, ← div_eq_mul_inv, div_le_iff₀ (by positivity), mul_comm,
    ← div_le_iff₀ hε, one_div, le_rpow_inv_iff_of_pos (by positivity) np.le (by norm_num),
    rpow_ofNat]
  exact hn

end EntropyFormula1324
