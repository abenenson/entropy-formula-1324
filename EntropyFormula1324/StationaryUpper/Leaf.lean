import EntropyFormula1324.StationaryUpper.Projection
import EntropyFormula1324.FragmentGluing

/-! The scaled finite word law. Uniqueness of the positive preimage
identifies its conditional cost even if other preimages have weight zero. -/

noncomputable section
namespace EntropyFormula1324.StationaryUpper
open Finset RowLaw ProjectedEntropy
open scoped Classical

variable (P : domain) (T : ℕ)

theorem representation : Fragments.Represents (fun f : Trace.Tracks 2 → ℝ =>
    2 / (T : ℝ) * ∑ w, table P.val T w * f (tracks w)) :=
  Fragments.rep_mul (by positivity)
    (Fragments.rep_sum univ (fun w f => table P.val T w * f (tracks w))
      fun w => Fragments.rep_mul (nonneg _ w) (Fragments.rep_atom _))

def leaf : Fragments.TraceMeasure 2 := (representation P T).choose

theorem eval_leaf (f : Trace.Tracks 2 → ℝ) :
    (leaf P T).eval f = 2 / (T : ℝ) * ∑ w, table P.val T w * f (tracks w) :=
  (representation P T).choose_spec f

theorem mass_leaf : (leaf P T).mass = 2 / (T : ℝ) := by
  simp [Fragments.Table.mass, eval_leaf, total]

theorem valid_leaf : Fragments.Valid (leaf P T) := by
  intro x hx
  by_contra bad
  rw [← Fragments.Table.eval_point, eval_leaf] at hx
  apply hx.ne'
  apply mul_eq_zero_of_right
  ·
    refine sum_eq_zero fun w _ => ?_
    rcases (nonneg P.val w).eq_or_lt with e | e
    · rw [← e, zero_mul]
    split
    · next h => exact (bad (h ▸ admissible (P := P) e)).elim
    exact mul_zero _

variable {T}

theorem wt_leaf {w : Word 4 T} (hw : 0 < table P.val T w) :
    (leaf P T).wt (tracks w) = 2 / (T : ℝ) * table P.val T w := by
  rw [← Fragments.Table.eval_point, eval_leaf, sum_eq_single_of_mem w (mem_univ w)]
  · simp
  intro v _ ne
  rcases (nonneg P.val v).eq_or_lt with e | e
  · rw [← e, zero_mul]
  have h : tracks v ≠ tracks w := fun eq => ne (recover (P := P) hw e eq)
  rw [ite_eq_right h, mul_zero]

theorem row_leaf (i : Fin 2) (w : Word 4 T) :
    (leaf P T).marginal (Fragments.row i) (Fragments.row i (tracks w)) =
    2 / (T : ℝ) * imageLaw P i T (delete i w) := by
  rw [Fragments.Table.marginal_eval, eval_leaf, imageLaw, Entropy.push]
  congr 1
  refine sum_congr rfl fun v _ => ?_
  rw [row_eq, row_eq]
  by_cases h : delete i v = delete i w
  · simp [h]
  have ne : readout (delete i v) ≠ readout (delete i w) := fun e => h (readout_inj e)
  simp [h, ne]

theorem conditional_leaf (ht : 0 < T) :
    Fragments.C (by decide) (leaf P T) = 2 / (T : ℝ) * residual P 0 T := by
  change (leaf P T).eval ((leaf P T).cost (Fragments.row 0)) = _
  rw [eval_leaf, ProjectedEntropy.residual, cond_eq, ← given_loss _ (nonneg P.val)]
  congr 1
  refine sum_congr rfl fun w _ => ?_
  rcases (nonneg P.val w).eq_or_lt with e | e
  · rw [← e, zero_mul, zero_mul]
  have ne : 2 / (T : ℝ) ≠ 0 := by positivity
  rw [Fragments.Table.cost, Fragments.Table.prob, wt_leaf P e, row_leaf,
    mul_div_mul_left _ _ ne]
  simp only [given, cells, ite_true, imageLaw]

variable (T)

theorem occ_leaf (i : Fin 2) {s : ℕ} (v : Word 2 s) :
    Fragments.occurrences (leaf P T) i s (bits v) =
      2 / (T : ℝ) * expected P.val i T v := by
  rw [Fragments.occurrences, Fragments.weighted, eval_leaf, expected_sum]
  simp only [row_eq, count_eq, table]

theorem length_mean (i : Fin 2) :
    ∑ w, table P.val T w * ((delete i w).1.val : ℝ) = (T : ℝ) / 2 := by
  obtain ⟨e, hn, hs, eq⟩ := occurrence_bound i T (toUniform P) 1
  have zero : ∑ v, e v = 0 :=
    le_antisymm (by simpa using hs) (sum_nonneg fun v _ => hn v)
  calc
    _ = ∑ v : Word 2 1, expected P.val i T v := by
      simp_rw [expected_sum]
      rw [sum_comm (s := (univ : Finset (Word 2 1)))]
      refine sum_congr rfl fun w _ => ?_
      rw [← mul_sum]
      exact congrArg (fun r => prob P.val w * r) (sum_tally (pad (delete i w).2)
        (delete i w).1.val 1).symm
    _ = _ := by
      simp_rw [eq]
      rw [sum_sub_distrib, zero, sub_zero, ← mul_sum, show ∑ v : Word 2 1,
        prob (Q P i) v = 1 from total _ _, mul_one]

theorem length_leaf (ht : 0 < T) (i : Fin 2) :
    Fragments.lengthIntegral (leaf P T) i = 1 := by
  rw [Fragments.lengthIntegral, eval_leaf]
  simp only [row_eq, readout, bits, List.length_ofFn, length_mean]
  field_simp

end EntropyFormula1324.StationaryUpper
