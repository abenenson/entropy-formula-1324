import EntropyFormula1324.Bundle

/-! A witness uses the path alphabet. Restriction keeps both signs in both cells. -/

namespace EntropyFormula1324.Fragments
open Trace Bundle.Letter

variable {D : ℕ}

def cell (i : Fin D) : Fin (2*D-1) := ⟨2*i.val, by omega⟩

def row (i : Fin D) (t : Tracks D) : Bits := t (cell i)

def triple (t : Tracks D) (i : Fin (D-1)) : Bundle.Triple :=
  ⟨t ⟨2*i.val, by omega⟩, t ⟨2*i.val+2, by omega⟩, t ⟨2*i.val+1, by omega⟩⟩

def localLetter (i x : ℕ) : Option Bundle.Letter :=
  if x = 2*i then some b else if x = 2*i+1 then some a else
  if x = 2*i+2 then some d else if x = 2*i+3 then some c else none

abbrev adjacent (i : ℕ) (w : Word) := w.filterMap (localLetter i)

theorem adjacent_project (i : Fin (D-1)) (w : Word) :
    Bundle.project (adjacent i.val w) = triple (Trace.project D w) i := by
  suffices ∀ k : ℕ, Bundle.project (adjacent k w) =
      ⟨edge (2*k) w, edge (2*k+2) w, edge (2*k+1) w⟩ from this i.val
  intro k
  induction w with
  | nil => rfl
  | cons x w ih =>
    have h₀ := congrArg Bundle.Triple.first ih
    have h₁ := congrArg Bundle.Triple.second ih
    have h₂ := congrArg Bundle.Triple.shuffle ih
    simp only [Bundle.project, Bundle.row, adjacent] at h₀ h₁ h₂
    have s₀ := (cell_signs k).1
    have s₁ := (cell_signs k).2
    have s₂ : sign (2*k+2) = false := by rw [sign_next, s₁]; rfl
    have s₃ : sign (2*k+3) = true := by rw [sign_next, s₂]; rfl
    rw [adjacent, List.filterMap_cons]
    rw [localLetter]
    split_ifs with e₀ e₁ e₂ e₃
    · subst x
      simp [Bundle.project, Bundle.row, Bundle.left, Bundle.right, Bundle.join,
        List.filterMap_cons, edge, Touch, s₀, h₀, h₁, h₂,
        show 2*k ≠ 2*k+2+1 by omega, show 2*k ≠ 2*k+1+1 by omega]
    · subst x
      simp [Bundle.project, Bundle.row, Bundle.left, Bundle.right, Bundle.join,
        List.filterMap_cons, edge, Touch, s₁, h₀, h₁, h₂]
    · subst x
      simp [Bundle.project, Bundle.row, Bundle.left, Bundle.right, Bundle.join,
        List.filterMap_cons, edge, Touch, s₂, h₀, h₁, h₂]
    · subst x
      simp [Bundle.project, Bundle.row, Bundle.left, Bundle.right, Bundle.join,
        List.filterMap_cons, edge, Touch, s₃, h₀, h₁, h₂]
    · simp only [edge, Touch, e₀, e₁, e₂, e₃, or_self, ite_false]
      exact ih

def Good (D : ℕ) (w : Word) : Prop :=
  Bounded (2*D) w ∧ ∀ i : Fin (D-1), Bundle.Passing (adjacent i.val w)

def Witness (t : Tracks D) (w : Word) : Prop := Good D w ∧ Trace.project D w = t

def Allowed (t : Tracks D) : Prop := ∃ w, Witness t w

theorem Witness.pair {t : Tracks D} {w : Word} (h : Witness t w) (i : Fin (D-1)) :
    Bundle.Passing (adjacent i.val w) ∧ Bundle.project (adjacent i.val w) = triple t i :=
  ⟨h.1.2 i, by rw [adjacent_project, h.2]⟩

theorem Allowed.test {t : Tracks D} (h : Allowed t) (i : Fin (D-1)) :
    Bundle.PartialTest (triple t i) := by
  obtain ⟨w, hw⟩ := h
  rw [← (hw.pair i).2]
  exact (hw.pair i).1.encode.1

theorem Good.factor {l w r : Word} (h : Good D (l ++ w ++ r)) : Good D w := by
  refine ⟨(bounded_append.mp (bounded_append.mp h.1).1).2, fun i => ?_⟩
  have p := h.2 i
  simp only [adjacent, List.filterMap_append] at p
  exact p.factor

theorem Witness.factor {t : Tracks D} {l w r : Word} (h : Witness t (l ++ w ++ r)) :
    Witness (Trace.project D w) w := ⟨h.1.factor, rfl⟩

theorem good_nil (D : ℕ) : Good D [] := by
  refine ⟨by simp [Bounded], fun _ => ⟨Bundle.bundled_nil, ?_⟩⟩
  intro i k hi
  simp [adjacent] at hi

theorem allowed_empty (D : ℕ) : Allowed (Trace.project D []) := ⟨[], good_nil D, rfl⟩

end EntropyFormula1324.Fragments
