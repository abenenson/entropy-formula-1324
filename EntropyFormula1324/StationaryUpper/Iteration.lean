import EntropyFormula1324.StationaryUpper.Count
import EntropyFormula1324.StationaryUpper.Leaf

/-! Matching cancels the entire continued count at every word. A positive
excess can therefore be charged to the other row's missing starts. -/

noncomputable section
namespace EntropyFormula1324.StationaryUpper
open Finset RowLaw FragmentGluing Real

variable {P : domain}

theorem close_leaf {i j : Fin 2} (eq : Q P i = Q P j) (T r : ℕ) :
    CloseAt (leaf P T) i j r := by
  obtain ⟨e, en, _, ei⟩ := occurrence_bound i T (toUniform P) r
  obtain ⟨f, fn, fs, fj⟩ := occurrence_bound j T (toUniform P) r
  have nn : (0:ℝ) ≤ 2 / T := by positivity
  rw [CloseAt, excess, all_bits, sum_image bits_inj.injOn, mass_leaf, mul_comm]
  refine le_trans ?_ (mul_le_mul_of_nonneg_left fs nn)
  rw [mul_sum]
  apply sum_le_sum
  intro v _
  rw [occ_leaf, occ_leaf, ei, fj, eq, ← mul_sub]
  exact max_le (mul_le_mul_of_nonneg_left (by linarith only [en v]) nn) (mul_nonneg nn (fn v))

theorem matching_leaf (hp : P ∈ matching) (T M d : ℕ) :
    Matches (leaf P T) M d := by
  have eq := (matching_iff P).mp hp
  exact fun i _ _ => ⟨close_leaf eq T (M^i), close_leaf eq.symm T (M^i)⟩

def width (d : ℕ) : ℝ := ((2^d : ℕ) : ℝ)

/-- The additive code cost is fixed before the window size M is chosen. -/
theorem finite_bound (hp : P ∈ matching) {d : ℕ} (hd : 1 ≤ d) {ε : ℝ} (he : 0 < ε) :
    ∃ z : ℝ, ∀ M : ℕ, 10 ≤ M →
      width d * (2 * (ProjectedEntropy.residual P 0 (M^(d+1)) / (M^(d+1) : ℕ))) -
        2 * width d * Fragments.psi (2/M) ≤
      (log Strip.L / 2 + ε) * (width d + 1 + 6*(width d - 1)/M) + 2/M*z := by
  obtain ⟨z, hz, code⟩ := top_bound (enough_rows hd) he
  refine ⟨z, fun M hM => ?_⟩
  have ht : 0 < M^(d+1) := pow_pos (by omega) _
  have pos : 0 < (leaf P (M^(d+1))).mass := by rw [mass_leaf]; positivity
  have small : (leaf P (M^(d+1))).mass ≤ 2 / (M:ℝ)^(d+1) := by
    rw [mass_leaf, Nat.cast_pow]
  obtain ⟨ν, v, _, m, _, _, s, c⟩ := iterated_bounds hd hM _ (valid_leaf P _) pos small
    (length_leaf P _ ht 0) (length_leaf P _ ht 1) (matching_leaf hp _ M d)
  rw [conditional_leaf P ht, div_mul_eq_mul_div, mul_div_assoc] at c
  rw [Nat.cast_add, Nat.cast_one] at s
  have nn : 0 ≤ log Strip.L / 2 + ε :=
    add_nonneg (div_nonneg (log_nonneg Strip.one_le_L) (by norm_num)) he.le
  exact c.trans ((code ν v).trans
    (add_le_add (mul_le_mul_of_nonneg_left s nn) (mul_le_mul_of_nonneg_right m hz)))

end EntropyFormula1324.StationaryUpper
