import EntropyFormula1324.EdgeBound
import EntropyFormula1324.Strip

/-! # A finite bound for the logarithmic growth deficit

Count the continuations of a prescribed first row at their actual total
length. The number of rows and the strip depth can then be chosen together.
-/

namespace EntropyFormula1324
open Growth1324 Real EdgeBound

private theorem chain_le_log_count {m G : ℕ} {R : Finset Trace.Bits}
    {A : Finset (Trace.Bits × Trace.Bits)} {mass : ↥R → ↥A → ℝ}
    (law : ReflectedEdge.EdgeLaw m G R A mass) (j : ℕ) :
    j * Entropy.cond mass ≤ log (a ((j + 1) * m)) := by
  let c := log (a ((j + 1) * m))
  refine (accumulated law j).trans ?_
  calc
    potential m mass j ≤ ∑ s, ∑ b, mass s b * c := by
      refine Finset.sum_le_sum fun s _ => Finset.sum_le_sum fun b _ => ?_
      rcases (law.nonneg s b).eq_or_lt with z | pos
      · simp [← z]
      have valid := law.support s b pos
      have cell : Plot.Cell m s.val := ⟨valid.1.2.1, valid.2.2.1⟩
      obtain ⟨f, inj, spec⟩ := encode m A j cell
      let _ := Plot.fixed_finite (widths m j)
      let g : Fin (Z m A j s.val) → Plot.Fixed (widths m j) :=
        fun i => ⟨f i, (spec i).1⟩
      have ig : Function.Injective g := fun _ _ e => inj (congrArg Subtype.val e)
      have bound := (Nat.card_le_card_of_injective g ig).trans
        (Plot.fixed_card_le (widths_sum m j))
      rw [Nat.card_eq_fintype_card, Fintype.card_fin] at bound
      exact mul_le_mul_of_nonneg_left
        (log_le_log (Nat.cast_pos.mpr (Z_pos law pos j)) (Nat.cast_le.mpr bound)) pos.le
    _ = c := by simp only [← Finset.sum_mul, law.total, one_mul]

/-- Fit r rows of length m, paying for the first row and fewer than r unused positions. -/
private theorem row_bound {n r m : ℕ} (hr : 1 ≤ r) (hm : 1 ≤ m)
    (fit : r * m ≤ n) (near : (n : ℝ) ≤ r * (m : ℝ) + r) :
    n * log Strip.L - log (a n) ≤
      (m + (r : ℝ)) * log Strip.L + m * log 4 + 6 * (r : ℝ) ^ 2 * log (m + 1 : ℝ) := by
  obtain ⟨_, _, _, mass, _, law, lower, _⟩ := exists_law_score hr hm
  have rp : 0 < (r : ℝ) := Nat.cast_pos.mpr hr
  have mp : 0 < (m : ℝ) := Nat.cast_pos.mpr hm
  have pad : a (r * m) ≤ a n := by
    obtain ⟨s, rfl⟩ := Nat.exists_eq_add_of_le fit
    exact (show a (r * m) ≤ a (r * m) * a s by
      simpa only [Nat.mul_one] using Nat.mul_le_mul_left (a (r * m)) (Strip.a_pos s)).trans
        (Strip.supermul _ _)
  have chain := chain_le_log_count law (r - 1)
  rw [Nat.sub_add_cancel hr, Nat.cast_sub hr, Nat.cast_one] at chain
  have count := chain.trans (log_le_log (Strip.real_pos _) (Nat.cast_le.mpr pad))
  rw [sub_le_iff_le_add, ← add_div, le_div_iff₀ mp] at lower
  have scaled := mul_le_mul_of_nonneg_left lower rp.le
  rw [← mul_assoc, mul_sub, mul_div_cancel₀ _ rp.ne'] at scaled
  have tail := mul_le_mul_of_nonneg_right near (log_nonneg Strip.one_le_L)
  have saving := mul_nonneg rp.le (log_nonneg (show 1 ≤ (m + 1 : ℝ) by linarith))
  linarith only [tail, scaled, count, cond_le law, saving]

private theorem scale_eq {u b : ℝ} (hu : 0 < u) (hb : 0 < b) :
    let x := (u / b) ^ (1 / 3 : ℝ)
    x ^ 2 * b = u / x ∧ u / x = u ^ (2 / 3 : ℝ) * b ^ (1 / 3 : ℝ) := by
  intro x
  have q := div_pos hu hb
  have cube : x ^ 3 = u / b := by
    unfold x
    rw [← rpow_mul_natCast q.le, show (1 / 3 : ℝ) * (↑(3 : ℕ) : ℝ) = 1 by norm_num, rpow_one]
  constructor
  · have xp : 0 < x := rpow_pos_of_pos q _
    apply (eq_div_iff xp.ne').mpr
    rw [mul_right_comm, ← pow_succ, cube, div_mul_cancel₀ _ hb.ne']
  · have split : u / u ^ (1 / 3 : ℝ) = u ^ (2 / 3 : ℝ) := by
      rw [show (2 / 3 : ℝ) = 1 - 1 / 3 by norm_num, rpow_sub hu, rpow_one]
    unfold x
    rw [div_rpow hu.le hb.le, div_div_eq_mul_div, mul_div_right_comm, split]

/-- At every positive length n the deficit `n log L − log (a n)` is nonnegative
and at most `(3 log L + 2 log 4 + 6) n^(2/3) (1 + log n)^(1/3)`, where L is the
limit in `Strip.root_limit`. No optimality is claimed for the constants. -/
theorem log_deficit_bounds (n : ℕ) (hn : 1 ≤ n) :
    0 ≤ n * log Strip.L - log (a n) ∧
    n * log Strip.L - log (a n) ≤
      (3 * log Strip.L + 2 * log 4 + 6) * (n : ℝ) ^ (2 / 3 : ℝ) *
        (1 + log n) ^ (1 / 3 : ℝ) := by
  constructor
  · have upper := log_le_log (Strip.real_pos n) (Strip.a_le_pow n)
    rw [log_pow] at upper
    exact sub_nonneg.mpr upper
  have hn' : 1 ≤ (n : ℝ) := by exact_mod_cast hn
  have np : 0 < (n : ℝ) := Nat.cast_pos.mpr hn
  let b := 1 + log n
  have hb : 1 ≤ b := le_add_of_nonneg_right (log_nonneg hn')
  have bp : 0 < b := zero_lt_one.trans_le hb
  have bn : b ≤ n := by unfold b; linarith only [log_le_sub_one_of_pos np]
  let x := ((n : ℝ) / b) ^ (1 / 3 : ℝ)
  have hx : 1 ≤ x := one_le_rpow ((one_le_div₀ bp).mpr bn) (by norm_num)
  have xp : 0 < x := zero_lt_one.trans_le hx
  obtain ⟨balance, scale⟩ := scale_eq np bp
  have small : x ≤ n / x := calc
    x ≤ x ^ 2 := le_self_pow₀ hx (by decide)
    _ ≤ x ^ 2 * b := le_mul_of_one_le_right (sq_nonneg x) hb
    _ = n / x := balance
  let r := ⌊x⌋₊
  have hr : 1 ≤ r := (Nat.one_le_floor_iff x).mpr hx
  have rp : 0 < (r : ℝ) := Nat.cast_pos.mpr hr
  have hr' : 1 ≤ (r : ℝ) := by exact_mod_cast hr
  have rx : (r : ℝ) ≤ x := Nat.floor_le xp.le
  have rn : (r : ℝ) ≤ n := (rx.trans small).trans
    ((div_le_iff₀ xp).mpr (le_mul_of_one_le_right np.le hx))
  let m := ⌊(n : ℝ) / r⌋₊
  have hm : 1 ≤ m := (Nat.one_le_floor_iff _).mpr ((one_le_div₀ rp).mpr rn)
  have fit : (r : ℝ) * m ≤ n := (le_div_iff₀' rp).mp (Nat.floor_le (div_pos np rp).le)
  have near : (n : ℝ) ≤ r * (m : ℝ) + r := by
    simpa only [mul_add, mul_one] using
      (div_le_iff₀' rp).mp (Nat.lt_floor_add_one ((n : ℝ) / r)).le
  refine (row_bound (n := n) hr hm (by exact_mod_cast fit) near).trans ?_
  have twice : x ≤ 2 * (r : ℝ) := by linarith only [Nat.lt_floor_add_one x, hr']
  have length : (m : ℝ) ≤ 2 * (n / x) := by
    rw [← mul_div_assoc, le_div_iff₀ xp]
    linarith only [mul_le_mul_of_nonneg_left twice (show 0 ≤ (m : ℝ) by positivity), fit]
  have mn : (m : ℝ) ≤ n := (le_mul_of_one_le_left (Nat.cast_nonneg m) hr').trans fit
  have logs : log (m + 1 : ℝ) ≤ b := by
    have h := log_le_log (by positivity : 0 < (m + 1 : ℝ))
      (show (m + 1 : ℝ) ≤ 2 * (n : ℝ) by linarith only [mn, hn'])
    rw [log_mul (by norm_num) np.ne'] at h
    unfold b
    linarith only [h, log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 2)]
  have profile : (r : ℝ) ^ 2 * log (m + 1 : ℝ) ≤ n / x :=
    (mul_le_mul (pow_le_pow_left₀ rp.le rx 2) logs
      (log_nonneg (le_add_of_nonneg_left (Nat.cast_nonneg m))) (sq_nonneg x)).trans_eq balance
  have rows : (m : ℝ) + r ≤ 3 * (n / x) := by linarith only [length, rx, small]
  rw [mul_assoc (3 * log Strip.L + 2 * log 4 + 6), ← scale]
  linarith only [mul_le_mul_of_nonneg_right rows (log_nonneg Strip.one_le_L),
    mul_le_mul_of_nonneg_right length (log_nonneg (by norm_num : (1 : ℝ) ≤ 4)), profile]

end EntropyFormula1324
