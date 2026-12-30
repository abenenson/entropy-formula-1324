import EntropyFormula1324.TraceIdentities.Small

/-! The finite counts for two vertices in each row. True indexes the
single tree and false the two roots, on both axes of the table. -/

namespace EntropyFormula1324.TraceIdentities.Small
open Trace Bundle Letter

/-- The three words have identical rows and shuffle and pass closing.
Only the first passes grouping. -/
theorem grouping_collision :
    Bundle.project [a,b,c,d] = Bundle.project [a,c,d,b] ∧
    Bundle.project [a,b,c,d] = Bundle.project [c,a,b,d] ∧
    Nonreject [a,b,c,d] ∧ Nonreject [a,c,d,b] ∧ Nonreject [c,a,b,d] ∧
    Bundled [a,b,c,d] ∧ ¬ Bundled [a,c,d,b] ∧ ¬ Bundled [c,a,b,d] := by
  refine ⟨rfl, rfl, ?_, ?_, ?_, ?_, fun h => absurd (h 2 d b rfl rfl) (by simp [Adj]),
    fun h => absurd (h 0 c a rfl rfl) (by simp [Adj])⟩
  case refine_4 => rintro (_|_|_|_|i) x y hx hy <;> simp at hx hy <;> subst_vars <;> simp [Adj]
  all_goals
    rintro (_|_|_|_|i) k ha hik hk alive <;> simp at ha hk
    rcases k with _|_|_|_|_|k <;>
      first | decide | omega | exact absurd (alive 3 (by decide) (by decide)) (by decide)

def choices (x y : Bool) := shuffles.filter fun s =>
  !(x && y && s == [false,true,false,true])

theorem choices_iff (x y : Bool) (s : Bits) :
    s ∈ choices x y ↔ Complete ⟨shape x,shape y,s⟩ ∧ ¬ Crossing ⟨shape x,shape y,s⟩ := by
  have u := (two_rows _).mpr ⟨x,rfl⟩
  have v := (two_rows _).mpr ⟨y,rfl⟩
  have eq : Complete ⟨shape x,shape y,s⟩ ↔ s ∈ shuffles := by
    rw [six_shuffles]
    simp only [Complete, Bundle.Agree, u.1, v.1, u.2, v.count, and_true, eq_comm]
  rw [eq, choices, List.mem_filter]
  apply and_congr_right
  intro h
  rw [unique_crossing x y s h]
  cases x <;> cases y <;> simp

def block (x y : Bool) : Bits → Letters
  | [] => []
  | true :: t =>
    let n := if x then (if t.count true = 0 then 2 else 0) else 1
    a :: (List.replicate n b ++ block x y t)
  | false :: t =>
    let n := if y then (if t.count false = 0 then 0 else 2) else 1
    List.replicate n c ++ d :: block x y t

theorem block_grouped (x y : Bool) (s : Bits) : Blocks (block x y s) := by
  induction s with
  | nil => exact .nil
  | cons z s ih =>
    cases z
    · rw [block]
      exact .y _ ih
    · rw [block]
      exact .x _ ih

theorem block_spec (x y : Bool) (s : Bits) (h : s ∈ shuffles) :
    Expansion ⟨shape x,shape y,s⟩ (block x y s) ∧ (block x y s).length = 8 ∧
    ((block x y s).getLast? = some b ∨ (block x y s).getLast? = some d) := by
  refine ⟨⟨block_grouped x y s, ?_⟩, ?_⟩
  · simp only [shuffles, List.mem_cons, List.not_mem_nil, or_false] at h
    rcases h with rfl | rfl | rfl | rfl | rfl | rfl <;> cases x <;> cases y <;> rfl
  · simp only [shuffles, List.mem_cons, List.not_mem_nil, or_false] at h
    rcases h with rfl | rfl | rfl | rfl | rfl | rfl <;> cases x <;> cases y <;> decide

theorem choice_legal (x y : Bool) (s : Bits) (h : s ∈ choices x y) :
    LegalExpansion (block x y s) := by
  obtain ⟨hc,hn⟩ := (choices_iff x y s).mp h
  exact ⟨_,hc,hn,(block_spec x y s (List.mem_filter.mp h).1).1⟩

def sample (x y : Bool) := (choices x y).map (block x y)

def words := sample true true ++ sample true false ++ sample false true ++ sample false false

/-- Adjacent equal letters, indexed by the first position. -/
def starts {α : Type} [DecidableEq α] (z : α) (w : List α) :=
  (w.zip w.tail).count (z,z)

theorem choice_counts :
    shuffles.Nodup ∧ (choices true true).length = 5 ∧ (choices true false).length = 6 ∧
    (choices false true).length = 6 ∧ (choices false false).length = 6 ∧ words.length = 23 :=
  by decide

theorem start_counts :
    (words.map List.length).sum = 184 ∧
    (words.map (starts a)).sum = 6 ∧ (words.map (starts c)).sum = 11 ∧
    (words.map (fun w => (row left w).length)).sum = 92 ∧
    (words.map (fun w => starts true (row left w))).sum = 11 ∧
    (words.map (fun w => starts true (row right w))).sum = 11 := by
  exact ⟨rfl,rfl,rfl,rfl,rfl,rfl⟩

end EntropyFormula1324.TraceIdentities.Small
