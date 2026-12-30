import EntropyFormula1324.FragmentGluing.Union
import EntropyFormula1324.FragmentGluing.Product

/-! Joining equal-width laws along matching word marginals. -/

noncomputable section
namespace EntropyFormula1324.FragmentGluing
open Fragments Trace Finset
open scoped Classical

variable {n D : ℕ}

def S (μ : TraceMeasure D) := ∑ i, lengthIntegral μ i

def L (i : Fin (n+1)) : Fin (n+n+1) := ⟨i.val, by omega⟩
def R (i : Fin (n+1)) : Fin (n+n+1) := ⟨n+i.val, by omega⟩

theorem row_L (i : Fin (n+1)) (t : Tracks (n+n+1)) : row (L i) t = row i (lhs t) := rfl

theorem row_R (i : Fin (n+1)) (t : Tracks (n+n+1)) : row (R i) t = row i (rhs t) := by
  unfold row rhs cell R
  exact congrArg t (Fin.ext (by dsimp; omega))

theorem sum_rows (f : Fin (n+n+1) → ℝ) :
    ∑ j, f j = (∑ i : Fin (n+1), f (L i)) + (∑ i : Fin (n+1), f (R i)) -
      f (L (Fin.last n)) := by
  refine (Fin.sum_univ_add (a := n) (b := n+1) f).trans ?_
  rw [Fin.sum_univ_castSucc (fun i => f (L i))]
  change (∑ i : Fin n, f (L i.castSucc)) + (∑ i : Fin (n+1), f (R i)) = _
  ring

def pairs (h : 2 ≤ n+1) (μ ν : TraceMeasure (n+1)) :=
  coupled μ ν (row (lastRow h)) (row (firstRow h))

structure Joined (h : 2 ≤ n+1) (μ ν : TraceMeasure (n+1)) (τ : TraceMeasure (n+n+1)) : Prop where
  valid : Valid τ
  pair : Push τ (pairs h μ ν) (fun t => (lhs t, rhs t))
  left : Push τ μ lhs
  right : Push τ ν rhs
  entropy : C (by omega) τ = C h μ + C h ν

/-- Two valid laws of equal width at least two can be joined when the last-row
marginal of the first equals the first-row marginal of the second. The valid join
projects to their coupling and to each law, and its conditional entropy given the
first row is the sum of theirs. -/
theorem join (h : 2 ≤ n+1) {μ ν : TraceMeasure (n+1)} (v : Valid μ) (w : Valid ν)
    (m : marginal μ (lastRow h) = marginal ν (firstRow h)) :
    ∃ τ, Joined h μ ν τ := by
  let ρ := pairs h μ ν
  have sel (p : Tracks (n+1) × Tracks (n+1)) :
      ∃ t : Tracks (n+n+1), 0 < ρ.wt p → Allowed t ∧ lhs t = p.1 ∧ rhs t = p.2 := by
    by_cases e : 0 < ρ.wt p
    · obtain ⟨a,b,c⟩ := coupled_pos μ ν (row (lastRow h)) (row (firstRow h)) e
      obtain ⟨t,ht⟩ := compatible_union h (v _ a) (w _ b) c.symm
      exact ⟨t, fun _ => ht⟩
    exact ⟨project _ [], fun he => False.elim (e he)⟩
  choose g hg using sel
  obtain ⟨τ, ht⟩ := transport_map ρ g
  have push : Push ρ τ g := ht
  have back (p) (hp : 0 < ρ.wt p) : (lhs (g p), rhs (g p)) = p :=
    Prod.ext (hg p hp).2.1 (hg p hp).2.2
  have pair : Push τ ρ (fun t => (lhs t, rhs t)) := by
    intro f
    rw [ht]
    exact ρ.eval_eq fun p hp => congrArg f (back p hp).symm
  refine ⟨τ, ?_, pair, ?_, ?_, ?_⟩
  · intro t ht'
    obtain ⟨p, hp, rfl⟩ := push.support ht'
    exact (hg p hp).1
  · intro f
    exact (coupled_left μ ν _ _ m f).symm.trans (pair (fun p => f p.1))
  · intro f
    exact (coupled_right μ ν _ _ m f).symm.trans (pair (fun p => f p.2))
  · refine (push.entropy (fun t => (lhs t, rhs t)) back
      (fun p => row (firstRow h) p.1) (row (firstRow (by omega))) ?_).trans
        (coupled_entropy μ ν _ _ m _)
    intro p hp
    exact congrArg (row (firstRow h)) (hg p hp).2.1

variable {h : 2 ≤ n+1} {μ ν : TraceMeasure (n+1)} {τ : TraceMeasure (n+n+1)}

theorem Joined.mass (j : Joined h μ ν τ) : τ.mass = μ.mass ∧ τ.mass = ν.mass :=
  ⟨(j.left (fun _ => 1)).symm, (j.right (fun _ => 1)).symm⟩

theorem Joined.lengths (j : Joined h μ ν τ) (i : Fin (n+1)) :
    lengthIntegral τ (L i) = lengthIntegral μ i ∧ lengthIntegral τ (R i) = lengthIntegral ν i := by
  unfold lengthIntegral
  simp only [row_L, row_R]
  exact ⟨(j.left (fun t => ((row i t).length : ℝ))).symm,
    (j.right (fun t => ((row i t).length : ℝ))).symm⟩

theorem Joined.total (j : Joined h μ ν τ) :
    S τ = S μ + S ν - lengthIntegral μ (lastRow h) := by
  unfold S
  rw [sum_rows (n := n)]
  simp only [fun i => (j.lengths i).1, fun i => (j.lengths i).2]
  rfl

theorem Joined.outside (j : Joined h μ ν τ) (f : Bits → ℝ) :
    τ.eval (fun t => f (row (firstRow (by omega)) t)) = μ.eval (fun t => f (row (firstRow h) t)) ∧
    τ.eval (fun t => f (row (lastRow (by omega)) t)) = ν.eval (fun t => f (row (lastRow h) t)) := by
  refine ⟨(j.left (fun t => f (row (firstRow h) t))).symm, ?_⟩
  have e : lastRow (D := n+n+1) (by omega) = R (lastRow h) := rfl
  simp only [e, row_R]
  exact (j.right (fun t => f (row (lastRow h) t))).symm

end EntropyFormula1324.FragmentGluing
