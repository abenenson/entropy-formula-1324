import EntropyFormula1324.EdgeBound
import EntropyFormula1324.ProjectedEntropy.Limit
import Mathlib.Analysis.Matrix.Normed
import Mathlib.Analysis.Normed.Algebra.GelfandFormula

/-!
# Spectral approximation by fixed-size joins

The row sums of the powers count continuations from a given forest.
Taking the maximum row sum gives the operator norm for the sup norm.
-/

noncomputable section
namespace EntropyFormula1324.JoinMatrix
open Trace ReflectedEdge EdgeBound Finset
open scoped Classical

variable {m D : ℕ} {u v w : Bits}

/-- Forests with exactly `m` vertices, represented by their contour words. -/
def forests (m : ℕ) : Finset Bits :=
  (Cuts.shortWords (2*m)).filter (Plot.Cell m)

theorem mem_forests : u ∈ forests m ↔ Plot.Cell m u := by
  rw [forests, mem_filter]
  refine ⟨And.right, fun h => ⟨Cuts.mem_shortWords ?_, h⟩⟩
  rw [Cuts.binary_length, h.2, h.count, two_mul]

/-- Legal shuffles, with no restriction on the first or last letter. -/
def joins (m : ℕ) (u v : Bits) : Finset Bits :=
  (Cuts.shortWords (2*m)).filter fun w => LegalPair m ⟨u,v,w⟩

private theorem short_shuffle (h : LegalPair m ⟨u,v,w⟩) : w ∈ Cuts.shortWords (2*m) := by
  have a : w.count true = m := h.1.1.1.symm.trans h.2.2.1
  have b : w.count false = m := h.1.1.2.symm.trans (h.1.2.2.1.symm.trans h.2.2.2)
  apply Cuts.mem_shortWords
  rw [Cuts.binary_length, a, b, two_mul]

theorem mem_joins : w ∈ joins m u v ↔ LegalPair m ⟨u,v,w⟩ := by
  rw [joins, mem_filter]
  exact ⟨And.right, fun h => ⟨short_shuffle h, h⟩⟩

/-- The transfer matrix over the complex numbers. -/
def matrix (m : ℕ) : Matrix (forests m) (forests m) ℂ :=
  Matrix.of fun u v => ((joins m u.val v.val).card : ℂ)

/-- Spectral radius of the fixed-size transfer matrix. -/
def rho (m : ℕ) : ℝ := (spectralRadius ℂ (matrix m)).toReal

private def columns (m : ℕ) := forests m ×ˢ Cuts.shortWords (2*m)

private theorem continuation (A : Finset (Bits × Bits)) (j : ℕ) (u : Bits) :
    Z m A (j+1) u =
      ∑ o ∈ A.filter (fun o => LegalPair m ⟨u,o.1,o.2⟩), Z m A j o.1 := by
  rw [Z_succ, sum_filter]
  exact sum_coe_sort A (fun o => if LegalPair m ⟨u,o.1,o.2⟩ then Z m A j o.1 else 0)

/-- An arbitrary law can use only a subset of the legal columns. -/
private theorem Z_le_full (A : Finset (Bits × Bits)) (j : ℕ) (u : Bits) :
    Z m A j u ≤ Z m (columns m) j u := by
  induction j generalizing u with
  | zero => simp [Z]
  | succ j ih =>
    rw [continuation, continuation]
    refine (sum_le_sum fun o _ => ih o.1).trans
      (sum_le_sum_of_subset_of_nonneg ?_ fun _ _ _ => Nat.zero_le _)
    intro o ho
    have h := (mem_filter.mp ho).2
    exact mem_filter.mpr ⟨mem_product.mpr
      ⟨mem_forests.mpr ⟨h.1.2.2, h.2.2.2⟩, short_shuffle h⟩, h⟩

private def counts (m : ℕ) : Matrix (forests m) (forests m) ℕ :=
  Matrix.of fun u v => (joins m u.val v.val).card

private theorem row_sum (j : ℕ) (u : ↥(forests m)) :
    ∑ v, (counts m ^ j) u v = Z m (columns m) j u.val := by
  induction j generalizing u with
  | zero => simp [Z, Matrix.one_apply]
  | succ j ih =>
    rw [pow_succ', continuation, sum_filter]
    simp only [Matrix.mul_apply]
    rw [sum_comm]
    simp only [← Finset.mul_sum, ih]
    unfold columns
    rw [sum_product, ← sum_attach (forests m)]
    refine sum_congr rfl fun v _ => ?_
    rw [← sum_filter]
    change (joins m u.val v.val).card * Z m (columns m) j v.val =
      ∑ _ ∈ joins m u.val v.val, Z m (columns m) j v.val
    rw [sum_const, smul_eq_mul]

open scoped Matrix.Norms.Operator NNReal
open Real Filter Topology

private theorem norm_power (m j : ℕ) :
    ‖matrix m ^ j‖₊ =
      univ.sup fun u : ↥(forests m) => (Z m (columns m) j u.val : ℝ≥0) := by
  have e : matrix m = (counts m).map (Nat.castRingHom ℂ) := rfl
  rw [e, ← Matrix.map_pow, Matrix.linfty_opNNNorm_def]
  simp only [Matrix.map_apply, Nat.coe_castRingHom, Complex.nnNorm_natCast,
    ← Nat.cast_sum, row_sum]

private theorem norm_power_le (m j : ℕ) :
    ‖matrix m ^ j‖ ≤ Strip.L ^ ((j+1)*m) := by
  let b : ℝ≥0 := ⟨Strip.L ^ ((j+1)*m), pow_nonneg Strip.L_pos.le _⟩
  change ‖matrix m ^ j‖₊ ≤ b
  rw [norm_power]
  apply Finset.sup_le
  intro u _
  change ((Z m (columns m) j u.val : ℝ≥0) : ℝ) ≤ Strip.L ^ ((j+1)*m)
  simpa using Z_le m (columns m) j (mem_forests.mp u.property)

private theorem Z_le_norm (A : Finset (Bits × Bits)) (j : ℕ) (hu : Plot.Cell m u) :
    (Z m A j u : ℝ) ≤ ‖matrix m ^ j‖ := by
  rw [← NNReal.coe_natCast, ← coe_nnNorm, NNReal.coe_le_coe, norm_power]
  let v : ↥(forests m) := ⟨u, mem_forests.mpr hu⟩
  have h := Finset.le_sup (f := fun s : ↥(forests m) => (Z m (columns m) j s.val : ℝ≥0))
    (mem_univ v)
  simp only [v] at h
  exact (Nat.cast_le.mpr (Z_le_full (m := m) A j u)).trans h

private theorem rho_eq (m : ℕ) : rho m = gelfandRadius (matrix m) := by
  rw [rho, spectrum.spectralRadius_eq_gelfandRadius, ENNReal.toReal_ofReal
    (gelfandRadius_nonneg _)]

private theorem rho_le (m : ℕ) : rho m ≤ Strip.L ^ m := by
  rw [rho_eq]
  refine gelfandRadius_le_of_bound (C := Strip.L ^ m) (pow_nonneg Strip.L_pos.le _) fun j => ?_
  rw [← pow_succ', ← pow_mul, Nat.mul_comm m]
  exact norm_power_le m j

/-- Taking the root removes the cost of the initial forest. -/
theorem root_le (hm : 1 ≤ m) : rho m ^ (1 / (m : ℝ)) ≤ Strip.L := by
  have h : 0 ≤ rho m := ENNReal.toReal_nonneg
  rw [one_div]
  exact (rpow_le_rpow h (rho_le m) (by positivity : 0 ≤ (m : ℝ)⁻¹)).trans_eq
    (pow_rpow_inv_natCast Strip.L_pos.le (by omega))

variable {G : ℕ} {R : Finset Bits} {A : Finset (Bits × Bits)}
  {mass : ↥R → ↥A → ℝ}

/-- Each row carrying positive mass has a continuation. The potential averages
the log of these row counts, which are all bounded by the same operator norm. -/
private theorem exp_cond_pow_le (h : EdgeLaw m G R A mass) (j : ℕ) :
    exp (Entropy.cond mass) ^ j ≤ ‖matrix m ^ j‖ := by
  have bound (r : ↥R) (o : ↥A) (ho : 0 < mass r o) :
      0 < (Z m A j r.val : ℝ) ∧ (Z m A j r.val : ℝ) ≤ ‖matrix m ^ j‖ := by
    have e := h.support r o ho
    exact ⟨Nat.cast_pos.mpr (Z_pos h ho j), Z_le_norm A j ⟨e.1.2.1, e.2.2.1⟩⟩
  have pos : 0 < ‖matrix m ^ j‖ := by
    have p : 0 < ∑ r, ∑ o, mass r o := h.total.symm ▸ zero_lt_one
    obtain ⟨r, _, hr⟩ := (Finset.sum_pos_iff_of_nonneg
      (fun r _ => sum_nonneg fun o _ => h.nonneg r o)).mp p
    obtain ⟨o, _, ho⟩ := (Finset.sum_pos_iff_of_nonneg (fun o _ => h.nonneg r o)).mp hr
    exact (bound r o ho).1.trans_le (bound r o ho).2
  rw [← exp_nat_mul, ← le_log_iff_exp_le pos]
  refine (accumulated h j).trans ?_
  calc
    potential m mass j ≤ ∑ r, ∑ o, mass r o * log ‖matrix m ^ j‖ := by
      refine sum_le_sum fun r _ => sum_le_sum fun o _ => ?_
      rcases (h.nonneg r o).eq_or_lt with z | ho
      · simp [← z]
      exact mul_le_mul_of_nonneg_left (log_le_log (bound r o ho).1 (bound r o ho).2) ho.le
    _ = log ‖matrix m ^ j‖ := by simp only [← sum_mul, h.total, one_mul]

private theorem exp_cond_le (h : EdgeLaw m G R A mass) : exp (Entropy.cond mass) ≤ rho m := by
  rw [rho_eq]
  apply ge_of_tendsto (tendsto_gelfandRadius (matrix m))
  filter_upwards [eventually_ne_atTop 0] with j hj
  exact (pow_rpow_inv_natCast (exp_pos (Entropy.cond mass)).le hj).symm.le.trans
    (rpow_le_rpow (by positivity) (exp_cond_pow_le h j) (by positivity))

/-- For positive size, the finite law supplies a strictly positive lower bound. -/
theorem rho_pos (hm : 1 ≤ m) : 0 < rho m := by
  obtain ⟨_, _, _, _, _, h, _⟩ := exists_law_score (D := 1) le_rfl hm
  exact (exp_pos _).trans_le (exp_cond_le h)

/-- Logarithmic error at fixed forest size and any positive strip height. -/
theorem log_error (hm : 1 ≤ m) (hd : 1 ≤ D) :
    0 ≤ log Strip.L - log (rho m) / m ∧
    log Strip.L - log (rho m) / m ≤
      log 4 / D + 2 * (3 * (D : ℝ) - 1) * log (m + 1 : ℝ) / m := by
  have mp : 0 < (m : ℝ) := Nat.cast_pos.mpr hm
  constructor
  · have h := log_le_log (rho_pos hm) (rho_le m)
    rw [log_pow, mul_comm] at h
    exact sub_nonneg.mpr ((div_le_iff₀ mp).mpr h)
  · obtain ⟨_, _, _, _, _, h, lower, _⟩ := exists_law_score hd hm
    have e := (le_log_iff_exp_le (rho_pos hm)).mpr (exp_cond_le h)
    have b := lower.trans (div_le_div_of_nonneg_right e mp.le)
    linarith only [b]

/-- First choose a strip height and then let the forest size grow. -/
private theorem log_limit :
    Tendsto (fun m : ℕ => log (rho m) / m) atTop (𝓝 (log Strip.L)) := by
  apply tendsto_order.2
  constructor
  · intro a ha
    have he := half_pos (sub_pos.mpr ha)
    obtain ⟨D, hd, hD⟩ := ((eventually_ge_atTop (1 : ℕ)).and
      ((tendsto_const_div_atTop_nhds_zero_nat (log 4)).eventually (gt_mem_nhds he))).exists
    have hl : Tendsto (fun m : ℕ => 2 * (3 * (D : ℝ) - 1) * log (m + 1 : ℝ) / m)
        atTop (𝓝 0) := by
      simpa only [← mul_div_assoc, mul_zero] using
        ProjectedEntropy.length_limit.const_mul (2 * (3 * (D : ℝ) - 1))
    filter_upwards [eventually_ge_atTop 1, hl.eventually (gt_mem_nhds he)] with m hm h
    change log 4 / D < (log Strip.L - a) / 2 at hD
    change 2 * (3 * (D : ℝ) - 1) * log (m + 1 : ℝ) / m < (log Strip.L - a) / 2 at h
    linarith only [hD, h, (log_error hm hd).2]
  · intro b hb
    filter_upwards [eventually_ge_atTop 1] with m hm
    exact lt_of_le_of_lt (sub_nonneg.mp (log_error hm (D := 1) le_rfl).1) hb

/-- Normalized spectral radii converge to the ordinary growth rate. -/
theorem root_limit :
    Tendsto (fun m : ℕ => rho m ^ (1 / (m : ℝ))) atTop (𝓝 Strip.L) := by
  have h := Real.continuous_exp.continuousAt.tendsto.comp log_limit
  rw [exp_log Strip.L_pos] at h
  apply h.congr'
  filter_upwards [eventually_ge_atTop 1] with m hm
  rw [Function.comp_apply, rpow_def_of_pos (rho_pos hm), one_div, div_eq_mul_inv]

/-- The supremum over all positive forest sizes equals the growth rate. -/
theorem root_supremum :
    IsLUB ((fun m : ℕ => rho m ^ (1 / (m : ℝ))) '' Set.Ici 1) Strip.L := by
  constructor
  · rintro _ ⟨m, hm, rfl⟩
    exact root_le hm
  · intro b hb
    apply le_of_tendsto root_limit
    filter_upwards [eventually_ge_atTop 1] with m hm
    exact hb ⟨m, hm, rfl⟩

end EntropyFormula1324.JoinMatrix
