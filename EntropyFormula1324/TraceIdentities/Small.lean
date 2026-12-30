import EntropyFormula1324.TraceIdentities.Reading

/-! The two-vertex forests and their six possible shuffles. -/

namespace EntropyFormula1324.TraceIdentities.Small
open Trace Bundle

def shape (x : Bool) : Bits := [true, x, !x, false]

def shuffles : List Bits :=
  [[true,true,false,false], [true,false,true,false], [true,false,false,true],
   [false,true,true,false], [false,true,false,true], [false,false,true,true]]

theorem two_rows (w : Bits) : Plot.Cell 2 w ↔ ∃ x, w = shape x := by
  constructor
  · rintro ⟨h,c⟩
    have len := Plot.lengths w
    have f := h.1
    obtain ⟨a,b,d,e,rfl⟩ := List.length_eq_four.mp (show w.length = 4 by omega)
    have i := h.2 1 (show 1 ≤ 4 by decide)
    have j := h.2 3 (show 3 ≤ 4 by decide)
    have check : ∀ u v s t : Bool, let l := [u,v,s,t]
        l.count true = 2 →
        (l.take 1).count false ≤ (l.take 1).count true →
        (l.take 3).count false ≤ (l.take 3).count true → l = shape v := by decide
    exact ⟨b, check a b d e c i j⟩
  · rintro ⟨x,rfl⟩
    refine ⟨⟨by cases x <;> decide, ?_⟩, by cases x <;> decide⟩
    intro k hk
    change k ≤ 4 at hk
    have : k = 0 ∨ k = 1 ∨ k = 2 ∨ k = 3 ∨ k = 4 := by omega
    rcases this with rfl | rfl | rfl | rfl | rfl <;> cases x <;> decide

theorem six_shuffles (w : Bits) :
    w ∈ shuffles ↔ w.count true = 2 ∧ w.count false = 2 := by
  constructor
  · simp only [shuffles, List.mem_cons, List.not_mem_nil, or_false]
    rintro (rfl | rfl | rfl | rfl | rfl | rfl) <;> decide
  · rintro ⟨a,b⟩
    have len := Plot.lengths w
    obtain ⟨i,j,k,l,rfl⟩ := List.length_eq_four.mp (show w.length = 4 by omega)
    exact (show ∀ u v s t : Bool, [u,v,s,t].count true = 2 → [u,v,s,t] ∈ shuffles
      by decide) i j k l a

theorem nested_shape {x : Bool} {i j k l : ℕ} (h : Nested (shape x) i j k l) :
    x = true := by
  have b : j < 4 := h.1.bound
  have := h.2.1.lt
  have := h.2.2.1
  have := h.2.2.2
  have e := h.2.1.ends.1
  rw [show k = 1 by omega] at e
  exact Option.some.inj e

theorem nested_tree : Nested (shape true) 0 3 1 2 := by
  refine ⟨⟨by decide, by decide, rfl, ?_⟩, ⟨by decide, by decide, rfl, ?_⟩,
    by decide, by decide⟩
  · intro k hk h
    rcases (show k = 1 ∨ k = 2 ∨ k = 3 by omega) with rfl | rfl | rfl <;> decide
  · intro k hk h
    rw [show k = 2 by omega]
    decide

theorem unique_crossing (x y : Bool) (s : Bits) (hs : s ∈ shuffles) :
    Crossing ⟨shape x,shape y,s⟩ ↔ x = true ∧ y = true ∧ s = [false,true,false,true] := by
  constructor
  · rintro ⟨i,j,k,l,ij,⟨_,b,_⟩,⟨_,c,_⟩,⟨q,_,_,_,jq,⟨_,d,_⟩,u⟩,
      ⟨p,_,_,_,pi,⟨_,a,_⟩,v⟩⟩
    refine ⟨nested_shape u, nested_shape v, ?_⟩
    obtain ⟨h₁,h₂⟩ := (six_shuffles s).mp hs
    have len := Plot.lengths s
    have lt : q < s.length := (Plot.occBound d).2
    have aa : s[p]? = some false := (occ_iff.mp a).1
    have bb : s[i]? = some true := (occ_iff.mp b).1
    have cc : s[j]? = some false := (occ_iff.mp c).1
    have dd : s[q]? = some true := (occ_iff.mp d).1
    rw [show p = 0 by omega] at aa
    rw [show i = 1 by omega] at bb
    rw [show j = 2 by omega] at cc
    rw [show q = 3 by omega] at dd
    obtain ⟨w₀,w₁,w₂,w₃,rfl⟩ := List.length_eq_four.mp (show s.length = 4 by omega)
    simp at aa bb cc dd
    rw [aa, bb, cc, dd]
  · rintro ⟨rfl,rfl,rfl⟩
    refine ⟨1,2,0,3,by decide, ⟨0,?_,?_⟩, ⟨1,?_,?_⟩,
      ⟨3,1,3,2,by decide,⟨1,?_,?_⟩,nested_tree⟩,
      ⟨0,2,0,1,by decide,⟨0,?_,?_⟩,nested_tree⟩⟩ <;> exact occ_iff.mpr ⟨rfl,rfl⟩

end EntropyFormula1324.TraceIdentities.Small
