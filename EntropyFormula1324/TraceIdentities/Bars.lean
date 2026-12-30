import EntropyFormula1324.TraceIdentities.Boundary

/-! An unmatched endpoint blocks a spanning tree on its own side by
stack matching. On the opposite side it blocks one by the partial test.
Intervening unmatched signs must be discounted from both distances. -/

namespace EntropyFormula1324.TraceIdentities
open Trace Cuts

variable {l m r d : Tape} {x : Bool} {v : Bits} {z : Bundle.Triple}

theorem before_free {a b c : Marks} {w : Bits}
    (h : marks true w = a ++ some v :: (b ++ c)) (mem : none ∈ b) :
    v.count true ≤ (clean b).length := by
  obtain ⟨p,q,e,f⟩ := last_free (List.mem_reverse.mpr mem)
  have eq : b = q.reverse ++ none :: p.reverse := by
    simpa using congrArg List.reverse e
  subst b
  have t : v.count true ≤ q.reverse.length :=
    open_gap (w := w) (m₁ := a) (m₃ := p.reverse ++ c) (by simp [h])
  rw [clean_append, List.length_append, clean_id (List.mem_reverse.not.mpr f)]
  omega

theorem open_distance (h : Reads z (l ++ (true,some v) :: (m ++ (x,none) :: r)))
    (ok : Legal (l ++ (true,some v) :: (m ++ (x,none) :: r))) :
    v.count true ≤ (clean (side true m)).length := by
  by_cases mem : none ∈ side true m
  · exact before_free (w := z.first) (a := side true l) (c := side true ((x,none) :: r))
      (by simp [h.op]) mem
  rw [clean_id mem]
  cases x
  · exact le_of_not_gt fun bad => ok l m r _ _ rfl ⟨bad, trivial⟩
  · exact open_gap (w := z.first) (m₁ := side true l) (m₃ := side true r) (by simp [h.op])

theorem close_distance (h : Reads z (l ++ (x,none) :: (m ++ (false,some v) :: r)))
    (ok : Legal (l ++ (x,none) :: (m ++ (false,some v) :: r))) :
    v.count false ≤ (clean (side false m)).length := by
  cases x
  · exact after_free (w := z.second) (l := side false l) (m := none :: side false m)
      (r := side false r) (by simp [h.cl]) (by simp)
  · by_cases mem : none ∈ side false m
    · exact after_free (w := z.second) (l := side false l) (r := side false r)
        (by simp [h.cl]) mem
    rw [clean_id mem]
    exact le_of_not_gt fun bad => ok l m r _ _ rfl ⟨trivial, bad⟩

theorem tape_order {a b : Tape} {u t : Bool × Mark} (ne : u ≠ t)
    (e : a ++ u :: b = l ++ t :: r) :
    (∃ m, l = a ++ u :: m ∧ b = m ++ t :: r) ∨
    (∃ m, a = l ++ t :: m ∧ r = m ++ u :: b) := by
  induction a generalizing l with
  | nil =>
    cases l with
    | nil => exact (ne (List.cons.inj e).1).elim
    | cons y l =>
      obtain ⟨rfl,rfl⟩ := List.cons.inj e
      exact .inl ⟨l,rfl,rfl⟩
  | cons y a ih =>
    cases l with
    | nil =>
      obtain ⟨rfl,eq⟩ := List.cons.inj e
      exact .inr ⟨a,rfl,eq.symm⟩
    | cons k l =>
      obtain ⟨rfl,eq⟩ := List.cons.inj e
      simpa only [List.cons_append, List.cons.injEq, true_and] using ih eq

def kept (x : Bool) (l : Tape) := (clean (side x l)).length

theorem bar_clear (h : Reads z (l ++ (x,none) :: r)) (ok : Legal (l ++ (x,none) :: r)) :
    Clear true (marks true z.first) (kept true l) ∧
    Clear false (marks false z.second) (kept false l) := by
  rw [h.op, h.cl]
  constructor
  · intro a b v e
    obtain ⟨p,q,eq,rfl,_⟩ := split_side e
    rcases tape_order (by simp) eq.symm with ⟨m,rfl,rfl⟩ | ⟨m,rfl,rfl⟩
    · rw [List.append_assoc, List.cons_append] at h ok
      have dist := open_distance (l := p) (m := m) h ok
      simp [kept]
      omega
    · cases x <;> simp [kept]
  · intro a b v e
    obtain ⟨p,q,eq,rfl,_⟩ := split_side e
    rcases tape_order (by simp) eq.symm with ⟨m,rfl,rfl⟩ | ⟨m,rfl,rfl⟩
    · simp [kept]
    · have dist := close_distance (m := m) (r := q) h ok
      cases x <;> simp [kept] <;> omega

end EntropyFormula1324.TraceIdentities
