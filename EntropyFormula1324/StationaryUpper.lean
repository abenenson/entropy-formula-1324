import EntropyFormula1324.EdgeBound
import EntropyFormula1324.FragmentGluing
import EntropyFormula1324.ProjectedEntropy
import EntropyFormula1324.StationaryUpper.Iteration

/-!
# Matching stationary laws give upper bounds on the score

The window length tends to infinity at fixed width and fixed positive
slack in the code. This removes the normalization cost even when its
dependence on those two parameters is uncontrolled. We then remove the
slack and finally let the width grow.
-/

noncomputable section
namespace EntropyFormula1324.StationaryUpper
open Filter Topology Real

theorem penalty_limit :
    Tendsto (fun M : ℕ => Fragments.psi (2/M)) atTop (𝓝 0) := by
  have hi : Tendsto (fun M : ℕ => 2 / (M : ℝ) * (log 2 + 1) +
      2 * (log (M + 1 : ℝ) / M)) atTop (𝓝 0) := by
    simpa only [zero_mul, mul_zero, add_zero] using
      ((tendsto_const_div_atTop_nhds_zero_nat (2:ℝ)).mul_const (log 2 + 1)).add
        (ProjectedEntropy.length_limit.const_mul 2)
  refine tendsto_const_nhds.squeeze' hi ?_ ?_
  · filter_upwards [eventually_gt_atTop 0] with M hM
    exact FragmentGluing.psi_nonneg (by positivity)
  filter_upwards [eventually_gt_atTop 0] with M hM
  have pos : (0:ℝ) < 2/M := by positivity
  have le : 1 + 1 / (2 / (M : ℝ)) ≤ (M : ℝ) + 1 := by
    rw [one_div, inv_div]
    linarith only [Nat.cast_nonneg (α := ℝ) M]
  have h := log_le_log (add_pos zero_lt_one (one_div_pos.mpr pos)) le
  rw [Fragments.psi_eq pos, mul_add]
  exact add_le_add le_rfl ((mul_le_mul_of_nonneg_left h pos.le).trans_eq (by ring))

variable {P : RowLaw.domain} {d : ℕ}

theorem fixed_slack (hp : P ∈ RowLaw.matching) (hd : 1 ≤ d) {ε : ℝ} (he : 0 < ε) :
    width d * (2 * ProjectedEntropy.difference P 0) ≤
      (log Strip.L / 2 + ε) * (width d + 1) := by
  obtain ⟨z, bound⟩ := finite_bound hp hd he
  have grow : Tendsto (fun M : ℕ => M^(d+1)) atTop atTop :=
    tendsto_pow_atTop (Nat.succ_ne_zero _)
  have rate := (ProjectedEntropy.residual_rate (RowLaw.toUniform P) 0).comp grow
  have lhs := ((rate.const_mul 2).const_mul (width d)).sub
    (penalty_limit.const_mul (2 * width d))
  have sizes := (tendsto_const_div_atTop_nhds_zero_nat (6 * (width d - 1))).const_add
    (width d + 1)
  have rhs := (sizes.const_mul (log Strip.L / 2 + ε)).add
    ((tendsto_const_div_atTop_nhds_zero_nat (2:ℝ)).mul_const z)
  simp only [zero_mul, mul_zero, add_zero, sub_zero] at lhs rhs
  apply le_of_tendsto_of_tendsto lhs rhs
  filter_upwards [eventually_ge_atTop 10] with M hM
  exact bound M hM

theorem fixed_width (hp : P ∈ RowLaw.matching) (hd : 1 ≤ d) :
    ProjectedEntropy.score P 0 ≤ log Strip.L + log Strip.L / width d := by
  have lim := ((tendsto_const_div_atTop_nhds_zero_nat (1:ℝ)).const_add
    (log Strip.L / 2)).mul_const (width d + 1)
  rw [add_zero] at lim
  have h : width d * (2 * ProjectedEntropy.difference P 0) ≤
      log Strip.L / 2 * (width d + 1) := by
    apply ge_of_tendsto lim
    filter_upwards [eventually_gt_atTop 0] with n hn
    exact fixed_slack hp hd (by positivity)
  have pos : 0 < width d := by unfold width; positivity
  rw [← sub_le_iff_le_add', le_div_iff₀ pos]
  unfold ProjectedEntropy.difference at h
  unfold ProjectedEntropy.score
  linarith only [h]

/-- Every matching stationary law satisfies the upper growth inequality. -/
theorem score_le_log_growth (P : RowLaw.domain) (hp : P ∈ RowLaw.matching) :
    ProjectedEntropy.score P 0 ≤ Real.log Strip.L := by
  have grow := tendsto_pow_atTop_atTop_of_one_lt (by decide : 1 < (2:ℕ))
  have lim := ((tendsto_const_div_atTop_nhds_zero_nat (log Strip.L)).comp grow).const_add
    (log Strip.L)
  rw [add_zero] at lim
  apply ge_of_tendsto lim
  filter_upwards [eventually_ge_atTop 1] with d hd
  exact fixed_width hp hd

end EntropyFormula1324.StationaryUpper
