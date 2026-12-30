import EntropyFormula1324.Strip.Fold
import EntropyFormula1324.Fragments.Witness

/-! Translate simultaneous orders to path witnesses, preserving the full
adjacent words as well as the individual rows (including isolated rows). -/

namespace EntropyFormula1324.TraceIdentities
open Trace Strip

def symbol (x : ℕ × Bool) := if x.2 then 2*x.1+1 else 2*x.1

theorem path_row (w : Events) (i : ℕ) : edge (2*i) (w.map symbol) = rows w i := by
  induction w with
  | nil => rfl
  | cons x w ih =>
    obtain ⟨j,b⟩ := x
    rw [List.map_cons, edge, ih, rows_cons]
    by_cases e : j = i
    · subst j
      cases b <;> simp [Touch, symbol, (cell_signs i).1, (cell_signs i).2]
    · have h : ¬ Touch (2*i) (symbol (j,b)) := by
        unfold Touch symbol
        dsimp only
        split <;> omega
      rw [ite_eq_right h, ite_eq_right e]

theorem path_pair (w : Events) (i : ℕ) :
    Fragments.adjacent i (w.map symbol) = pairs w i := by
  induction w with
  | nil => rfl
  | cons x w ih =>
    obtain ⟨j,b⟩ := x
    unfold Fragments.adjacent at *
    rw [List.map_cons, List.filterMap_cons, ih, pairs_cons]
    by_cases e : j = i
    · subst j
      cases b <;> simp [Fragments.localLetter, symbol]
    by_cases f : j = i+1
    · subst j
      cases b <;> simp [Fragments.localLetter, symbol, Nat.mul_succ,
        show 2*i+2+1 ≠ 2*i by omega]
    have h : Fragments.localLetter i (symbol (j,b)) = none := by
      unfold Fragments.localLetter symbol
      dsimp only
      split_ifs <;> first | rfl | omega
    rw [h, ite_eq_right e, ite_eq_right f]

variable {D : ℕ} {t : Tracks D}

theorem glue_readings
    (h : ∀ i, i+1 < D → ∃ w, Bundle.Passing w ∧
      Bundle.project w = triple (cells t) (joins t) i) : Fragments.Allowed t := by
  have ex (i : ℕ) : ∃ w, i+1 < D → Bundle.Passing w ∧
      Bundle.project w = triple (cells t) (joins t) i := by
    by_cases e : i+1 < D
    · obtain ⟨w, hw⟩ := h i e
      exact ⟨w, fun _ => hw⟩
    exact ⟨[], fun hi => (e hi).elim⟩
  choose s hs using ex
  obtain ⟨w, hw, hr, hp⟩ := simultaneous D (cells t) s (by
    intro i hi
    exact ⟨congrArg Bundle.Triple.first (hs i hi).2, congrArg Bundle.Triple.second (hs i hi).2⟩)
  refine ⟨w.map symbol, ⟨?_, ?_⟩, ?_⟩
  · intro x hx
    obtain ⟨y,hy,rfl⟩ := List.mem_map.mp hx
    have := hw y hy
    unfold symbol
    split <;> omega
  · intro i
    have hi : i.val+1 < D := by omega
    rw [path_pair, hp _ hi]
    exact (hs _ hi).1
  · apply tracks_ext
    · intro i hi
      rw [cells_at _ _ hi]
      exact (path_row w i).trans (hr i hi)
    · intro i hi
      have e := Fragments.adjacent_project (D := D) ⟨i, by omega⟩ (w.map symbol)
      change Bundle.project (Fragments.adjacent i _) = _ at e
      rw [path_pair, hp _ hi, (hs _ hi).2] at e
      rw [joins_at _ _ hi]
      exact congrArg Bundle.Triple.shuffle e.symm

theorem complete_witness {p : List ℕ} {x : Plot.Projection p} (c : Plot.Complete p x) :
    Fragments.Allowed x := by
  apply glue_readings
  intro i hi
  obtain ⟨a,cs,free⟩ := Plot.complete_iff.mp c
  have u := a ⟨2*i, by omega⟩ ⟨2*i+1, by omega⟩ rfl
  have v := a ⟨2*i+1, by omega⟩ ⟨2*i+2, by omega⟩ rfl
  have ok : Bundle.Complete (triple (cells x) (joins x) i) := by
    refine ⟨⟨?_, ?_⟩, (cs i _ (List.getElem?_eq_getElem (by omega))).1,
      (cs (i+1) _ (List.getElem?_eq_getElem hi)).1⟩
    · rw [triple, cells_at _ _ (by omega), joins_at _ _ hi]
      simpa only [(cell_signs i).2] using u
    · rw [triple, cells_at _ _ hi, joins_at _ _ hi]
      have e := (cell_signs (i+1)).1
      rw [Nat.mul_succ] at e
      simp only [Nat.mul_succ, e] at v ⊢
      exact v.symm
  have legal : ¬ Bundle.Crossing (triple (cells x) (joins x) i) := by
    unfold triple cells joins
    rw [Nat.mul_succ]
    exact crossing_transfer (free i hi)
  exact ⟨_, ⟨Bundle.expand_bundled ok, (Bundle.expand_iff ok).mp legal⟩,
    (Bundle.expand_spec ok).2⟩

end EntropyFormula1324.TraceIdentities
