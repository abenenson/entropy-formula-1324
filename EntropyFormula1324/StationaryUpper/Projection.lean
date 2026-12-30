import EntropyFormula1324.StationaryUpper.Support

/-! A retained sign 0 is an opening (true), and 1 is a closing (false).
The length travels with the row, including when deletion leaves no signs. -/

noncomputable section
namespace EntropyFormula1324.StationaryUpper
open Finset RowLaw

variable {s T : ℕ}

def bit (r : Fin 2) : Bool := decide (r = 0)
def bits (v : Word 2 s) : Trace.Bits := List.ofFn fun j => bit (v j)
def readout (a : Projected T) := bits a.2

theorem bits_inj : Function.Injective (bits (s := s)) := by
  intro u v e
  have h : Function.Injective bit := by
    intro a b
    fin_cases a <;> fin_cases b <;> decide
  exact funext fun j => h (congrFun (List.ofFn_injective e) j)

theorem readout_inj : Function.Injective (readout (T := T)) := by
  rintro ⟨m,u⟩ ⟨n,v⟩ e
  have l := congrArg List.length e
  have eq : m = n := Fin.ext (by simpa [readout, bits] using l)
  subst n
  exact congrArg (Sigma.mk m) (bits_inj e)

theorem all_bits (s : ℕ) :
    Fragments.binary s = (univ : Finset (Word 2 s)).image bits := by
  ext z
  rw [Fragments.mem_binary, mem_image]
  constructor
  · intro e
    subst s
    refine ⟨fun j => if z.get j then 0 else 1, mem_univ _, ?_⟩
    have inv (b : Bool) : bit (if b then 0 else 1) = b := by cases b <;> decide
    simp only [bits, inv, List.ofFn_get]
  · rintro ⟨w, _, rfl⟩
    simp [bits]

def view (i : Fin 2) : Bundle.View := if i = 0 then Bundle.left else Bundle.right

theorem view_sym (i : Fin 2) (r : Fin 4) :
    view i (sym r) = if row r = i then some (bit (sign r)) else none := by
  fin_cases i <;> fin_cases r <;> decide

theorem snoc (n : ℕ) (y : W 2) :
    bits (pref (n+1) y) = bits (pref n y) ++ [bit (y n)] := by
  unfold bits
  rw [List.ofFn_succ', List.concat_eq_append]
  rfl

theorem project_row (i : Fin 2) (x : W 4) (n : ℕ) :
    Bundle.row (view i) (letters x n) = bits (pref (rank i x n) (stream i x)) := by
  induction n with
  | zero => simp [Bundle.row, letters, rank, bits]
  | succ n ih =>
    have e : letters x (n+1) = letters x n ++ [sym (x n)] := by
      unfold letters
      rw [List.ofFn_succ', List.concat_eq_append]
      rfl
    rw [e, Bundle.row, List.filterMap_append, List.filterMap_cons, view_sym, rank_succ]
    by_cases h : row (x n) = i
    · rw [ite_eq_left h, ite_eq_left h, snoc, stream_at i x h, ← ih]
      rfl
    rw [ite_eq_right h, ite_eq_right h, Nat.add_zero, ← ih]
    exact List.append_nil _

theorem row_eq (i : Fin 2) (w : Word 4 T) :
    Fragments.row i (tracks w) = readout (delete i w) := by
  have e := project_row i (pad w) T
  fin_cases i <;> exact e

theorem take_bits (y : W 2) {n : ℕ} (h : s ≤ n) :
    (bits (pref n y)).take s = bits (pref s y) := by
  apply List.ext_getElem
  · simp [bits, min_eq_left h]
  · intro i hi hj
    simp [bits, pref]

theorem count_bits (v : Word 2 s) (y : W 2) (n : ℕ) :
    Fragments.windows s (Fragments.point (bits v)) (bits (pref n y)) =
      tally (cyl v) y (n - (s-1)) := by
  induction n generalizing y with
  | zero => simp [bits, Fragments.windows, tally]
  | succ n ih =>
    have e : bits (pref (n+1) y) = bit (y 0) :: bits (pref n (shift 1 y)) := by
      unfold bits
      rw [List.ofFn_succ]
      simp [pref, shift, Nat.add_comm]
    rw [e, Fragments.windows, ih, ← e, Fragments.start]
    have l : (bits (pref (n+1) y)).length = n+1 := List.length_ofFn
    rw [l]
    by_cases h : s ≤ n+1
    · rw [ite_eq_left h, take_bits y h, show n+1-(s-1) = n-(s-1)+1 by omega]
      unfold tally
      rw [sum_range_succ', add_comm]
      congr 1
      · refine sum_congr rfl fun j _ => ?_
        have sh : shift j (shift 1 y) = shift (j+1) y := by
          funext k
          simp only [shift, ← Nat.add_assoc, Nat.add_comm 1 j]
        rw [sh]
      · have sh : shift 0 y = y := by funext j; simp [shift]
        rw [sh, Fragments.point, mark, Set.indicator]
        by_cases hv : pref s y = v
        · rw [ite_eq_left (congrArg bits hv), ite_eq_left (show y ∈ cyl v from hv)]
        have ne : bits (pref s y) ≠ bits v := fun h => hv (bits_inj h)
        rw [ite_eq_right ne, ite_eq_right (show y ∉ cyl v from hv)]
    rw [ite_eq_right h, show n+1-(s-1) = 0 by omega, show n-(s-1) = 0 by omega]
    simp [tally]

theorem count_eq (a : Projected T) (v : Word 2 s) :
    Fragments.windows s (Fragments.point (bits v)) (readout a) = occ a v := by
  simpa only [ProjectedEntropy.pad_pref, readout, occ] using count_bits v (pad a.2) a.1.val

end EntropyFormula1324.StationaryUpper
