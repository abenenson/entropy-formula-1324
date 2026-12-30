import EntropyFormula1324.Fragments.Plan

/-! Single populated rows need no balance, and an empty cut row never splits. -/

namespace EntropyFormula1324.Fragments
open Trace Bundle.Letter

variable {D r k : ℕ} {i : Fin D}

theorem Cuts.empty {w : Word} {l : List (Tracks D)} (h : Cuts i r k w l)
    (e : row i (project D w) = []) : l = [project D w] := by
  cases h with
  | last => rfl
  | @more k u v l _ len _ _ =>
    change edge (cell i).val (u ++ v) = [] at e
    rw [edge_append, List.append_eq_nil_iff] at e
    unfold readRow at len
    rw [e.1, List.length_nil] at len
    omega

theorem Plan.empty {μ : TraceMeasure D} {L : Lists D} (p : Plan μ i r L)
    {t : Tracks D} (ht : 0 < μ.wt t) (e : row i t = []) (k : ℕ) : L k t = [t] := by
  obtain ⟨w, hw, c⟩ := p.pieces t ht
  rw [(c k).empty (by rw [hw.2, e]), hw.2]

theorem one_side {w : Bundle.Letters} (side :
    (∀ x ∈ w, x = a ∨ x = b) ∨ (∀ x ∈ w, x = c ∨ x = d)) : Bundle.Passing w := by
  have mem {n : ℕ} {x : Bundle.Letter} (h : w[n]? = some x) : x ∈ w := by
    obtain ⟨hn, rfl⟩ := List.getElem?_eq_some_iff.mp h
    exact List.getElem_mem hn
  constructor
  · intro n x y hx hy
    rcases side with h | h
    · exact ⟨fun _ => h x (mem hx), fun e => by
        have := h x (mem hx)
        simp [e] at this⟩
    exact ⟨fun e => by
      have := h y (mem hy)
      simp [e] at this, fun _ => h y (mem hy)⟩
  rw [Bundle.nonreject_iff]
  rintro ⟨u, v, ha, hd, _⟩
  rcases side with h | h
  · simpa using h d (mem hd)
  simpa using h a (mem ha)

def singleWord (i : Fin D) (z : Bits) : Word :=
  z.map fun x => if x then 2*i.val+1 else 2*i.val

theorem single_good (i : Fin D) (z : Bits) : Good D (singleWord i z) := by
  have at_i (x : ℕ) (hx : x ∈ singleWord i z) : Touch (2*i.val) x := by
    obtain ⟨b, _, rfl⟩ := List.mem_map.mp hx
    cases b <;> simp [Touch]
  constructor
  · intro x hx
    rcases at_i x hx with rfl | rfl <;> omega
  intro j
  apply one_side
  by_cases e : j.val = i.val
  · left
    intro y hy
    obtain ⟨x, hx, he⟩ := List.mem_filterMap.mp hy
    rcases at_i x hx with rfl | rfl <;> simp [localLetter, e] at he <;> simp [← he]
  right
  intro y hy
  obtain ⟨x, hx, he⟩ := List.mem_filterMap.mp hy
  have h := at_i x hx
  unfold Touch at h
  unfold localLetter at he
  split_ifs at he <;> first | omega | simp at he; simp [← he]

theorem single_rows (i j : Fin D) (z : Bits) :
    row j (project D (singleWord i z)) = if j = i then z else [] := by
  change edge (2*j.val) (singleWord i z) = _
  induction z with
  | nil => simp [singleWord, edge]
  | cons b z ih =>
    change edge (2*j.val) ((if b then 2*i.val+1 else 2*i.val) :: singleWord i z) = _
    rw [edge, ih]
    by_cases e : j = i
    · subst j
      cases b <;> simp [Touch, (cell_signs i.val).1, (cell_signs i.val).2]
    have ne : ¬ Touch (2*j.val) (if b then 2*i.val+1 else 2*i.val) := by
      unfold Touch
      split <;> omega
    rw [ite_eq_right ne, ite_eq_right e, ite_eq_right e]

theorem single_allowed (i : Fin D) (z : Bits) :
    ∃ t : Tracks D, Allowed t ∧ row i t = z ∧ ∀ j, j ≠ i → row j t = [] :=
  ⟨project D (singleWord i z), ⟨_, single_good i z, rfl⟩,
    by rw [single_rows, ite_eq_left rfl], fun j h => by rw [single_rows, ite_eq_right h]⟩

end EntropyFormula1324.Fragments
