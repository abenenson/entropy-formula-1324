import EntropyFormula1324.Fragments.Transport

/-! Integrated quantities and the estimates that need only reconstruction. -/

noncomputable section
namespace EntropyFormula1324.Fragments
open Finset Trace Real
open scoped Classical

variable {D r : ℕ}
abbrev TraceMeasure (D : ℕ) := Table (Tracks D)
abbrev Lists (D : ℕ) := ℕ → Tracks D → List (Tracks D)

def Valid (μ : TraceMeasure D) := ∀ x, 0 < μ.wt x → Allowed x
def lengthIntegral (μ : TraceMeasure D) (i : Fin D) := μ.eval fun t => ((row i t).length : ℝ)
def marginal (μ : TraceMeasure D) (i : Fin D) := μ.marginal (row i)
def weighted (μ : TraceMeasure D) (i : Fin D) (s : ℕ) (f : Bits → ℝ) :=
  μ.eval fun t => windows s f (row i t)
def occurrences (μ : TraceMeasure D) (i : Fin D) (s : ℕ) (a : Bits) :=
  weighted μ i s (point a)

def binary : ℕ → Finset Bits
  | 0 => {[]}
  | s+1 => (binary s).image (List.cons true) ∪ (binary s).image (List.cons false)

theorem mem_binary (w : Bits) (s : ℕ) : w ∈ binary s ↔ w.length = s := by
  induction s generalizing w with
  | zero => simp [binary]
  | succ s ih =>
    cases w with
    | nil => simp [binary]
    | cons b w => cases b <;> simp [binary, ih]

theorem windows_total (s : ℕ) (w : Bits) :
    ∑ a ∈ binary s, windows s (point a) w = windows s (fun _ => 1) w := by
  induction w with
  | nil => simp [windows]
  | cons b w ih =>
    simp only [windows, sum_add_distrib, ih, start]
    by_cases h : s ≤ (b :: w).length
    · simp only [ite_eq_left h]
      have hm : (b :: w).take s ∈ binary s :=
        (mem_binary _ _).mpr (by rw [List.length_take, min_eq_left h])
      rw [sum_eq_single_of_mem _ hm (fun a _ ha => by
        exact ite_eq_right (Ne.symm ha)), point, ite_eq_left rfl]
    simp only [ite_eq_right h, sum_const_zero]

theorem occurrences_total (μ : TraceMeasure D) (i : Fin D) (s : ℕ) :
    ∑ a ∈ binary s, occurrences μ i s a = weighted μ i s (fun _ => 1) := by
  unfold occurrences weighted Table.eval
  rw [sum_comm]
  simp only [← mul_sum, windows_total]

structure Rebuild (L : Lists D) : Prop where
  ne : ∀ k x, L k x ≠ []
  cat : ∀ k x (j : Fin (2*D-1)), (L k x).flatMap (fun t => t j) = x j

variable {L : Lists D} {μ ν : TraceMeasure D}

theorem Rebuild.inj (p : Rebuild L) (k : ℕ) : Function.Injective (L k) := by
  intro x y eq
  funext j
  rw [← p.cat k x j, eq, p.cat]

theorem Rebuild.rows (p : Rebuild L) (k : ℕ) (x : Tracks D) (i : Fin D) :
    (L k x).flatMap (row i) = row i x := p.cat k x (cell i)

theorem Rebuild.lengths (p : Rebuild L) (h : Transport μ ν r L) (hr : 0 < r) (i : Fin D) :
    lengthIntegral ν i = lengthIntegral μ i := by
  have e (k : ℕ) : μ.eval (fun x => total (fun t => ((row i t).length : ℝ)) (L k x)) =
      lengthIntegral μ i :=
    μ.eval_eq fun x _ => by rw [split_length, p.rows]
  exact le_antisymm (h.upper hr fun k _ => (e k).le) (h.lower hr fun k _ => (e k).ge)

theorem Rebuild.mass (p : Rebuild L) (h : Transport μ ν r L) (hr : 0 < r) :
    μ.mass ≤ ν.mass := by
  apply h.lower hr
  intro k _
  apply μ.eval_le
  intro x _
  have hn := List.length_pos_iff.mpr (p.ne k x)
  simpa [total] using (show (1 : ℝ) ≤ (L k x).length from by exact_mod_cast hn)

theorem Rebuild.loss (p : Rebuild L) (h : Transport μ ν r L) (hr : 0 < r)
    (i : Fin D) (s : ℕ) (f : Bits → ℝ) (hf : ∀ w, 0 ≤ f w ∧ f w ≤ 1) :
    weighted ν i s f ≤ weighted μ i s f ∧
    weighted μ i s f - weighted ν i s f ≤ ((s-1 : ℕ) : ℝ) * (ν.mass - μ.mass) := by
  let g := fun t => windows s f (row i t)
  let c : ℝ := (s-1 : ℕ)
  have step (k : ℕ) (x : Tracks D) :
      total g (L k x) ≤ g x ∧ g x + c ≤ total (fun t => g t + c) (L k x) := by
    have a := split_windows (s := s) hf (row i) (L k x) (p.ne k x)
    rw [p.rows] at a
    exact a
  have le : μ.eval (fun x => g x + c) ≤ ν.eval (fun x => g x + c) :=
    h.lower hr fun k _ => μ.eval_le fun x _ => (step k x).2
  rw [Table.eval_add, Table.eval_add, Table.eval_const, Table.eval_const] at le
  refine ⟨h.upper hr fun k _ => μ.eval_le fun x _ => (step k x).1, ?_⟩
  change μ.eval g - ν.eval g ≤ c * (ν.mass - μ.mass)
  linarith only [le]

theorem Rebuild.coordinates (p : Rebuild L) (h : Transport μ ν r L) (hr : 0 < r)
    (i : Fin D) (s : ℕ) :
    (∀ a, occurrences ν i s a ≤ occurrences μ i s a) ∧
    ∑ a ∈ binary s, (occurrences μ i s a - occurrences ν i s a) ≤
      ((s-1 : ℕ) : ℝ) * (ν.mass - μ.mass) := by
  constructor
  · intro a
    exact (p.loss h hr i s (point a) (fun w => by unfold point; split <;> norm_num)).1
  rw [sum_sub_distrib, occurrences_total, occurrences_total]
  exact (p.loss h hr i s (fun _ => 1) (fun _ => ⟨zero_le_one, le_rfl⟩)).2

theorem mass_pos_of_length (i : Fin D) (hi : lengthIntegral μ i = 1) : 0 < μ.mass := by
  by_contra! h
  have z (x : Tracks D) (hx : x ∈ μ.carrier) : μ.wt x = 0 := by
    have le : μ.wt x ≤ ∑ y ∈ μ.carrier, μ.wt y := single_le_sum (fun y _ => μ.nn y) hx
    exact le_antisymm (le.trans (by simpa [Table.mass, Table.eval] using h)) (μ.nn x)
  have hz : lengthIntegral μ i = 0 := sum_eq_zero fun x hx => by rw [z x hx, zero_mul]
  exact zero_ne_one (hz.symm.trans hi)

theorem eval_price (i : Fin D) (hi : lengthIntegral ν i = 1) :
    ν.eval (price ν (row i) (1/ν.mass)) =
      ν.mass * (log 2 + log (1+1/ν.mass)) + log (1+ν.mass) + ν.conditional (row i) := by
  have e (t : Tracks D) : price ν (row i) (1/ν.mass) t =
      (log 2 + log (1+1/ν.mass) + log (1+ν.mass) * (row i t).length) + ν.cost (row i) t := by
    simp only [price, one_div, inv_inv, mul_comm (log (1+ν.mass))]
  unfold lengthIntegral at hi
  simp only [funext e, Table.eval_add, Table.eval_const, Table.eval_mul, hi, mul_one,
    Table.conditional, mul_add]

theorem Rebuild.entropy (p : Rebuild L) (h : Transport μ ν r L) (hr : 0 < r)
    (i : Fin D) (hi : lengthIntegral μ i = 1) :
    μ.conditional (row i) - psi ν.mass ≤ ν.conditional (row i) := by
  have len := (p.lengths h hr i).trans hi
  have m := mass_pos_of_length i len
  have a : μ.conditional (row i) ≤ ν.eval (price ν (row i) (1/ν.mass)) :=
    h.lower hr fun k hk =>
      list_cross ν (row i) _ μ (one_div_pos.mpr m) (L k) (p.inj k) (p.ne k)
        (fun x => p.rows k x i) fun x hx z hz => (h.support hr z).mpr ⟨k, hk, x, hx, hz⟩
  rw [eval_price i len] at a
  linarith only [a, overhead m]

end EntropyFormula1324.Fragments
