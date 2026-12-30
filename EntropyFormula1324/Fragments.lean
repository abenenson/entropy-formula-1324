import EntropyFormula1324.Entropy
import EntropyFormula1324.Trace
import EntropyFormula1324.Bundle
import EntropyFormula1324.Fragments.Boundary

/-!
# One cut of a finite measure on traces

`one_cut` gives one output law for every positive block size and either end.
The law counts projected tracks. A witness certifies membership and specifies the
cuts, but is absent from the sample space. The estimates on windows and length
hold on all rows. Conditional entropy always uses the first row.
-/

noncomputable section
namespace EntropyFormula1324.Fragments
open Finset Trace Real

namespace Table
variable {α : Type} (μ : Table α) (A : α → Bits)

def jointWeight (a : Bits) (x : α) := if A x = a then μ.wt x else 0

theorem padded_row (a : Bits) :
    Entropy.row (fun x : μ.carrier => μ.jointWeight A a x) =
      Entropy.row (fun x : μ.fiber A a => μ.wt x) := by
  have e (f : ℝ → ℝ) (hf : f 0 = 0) :
      ∑ x : μ.carrier, f (μ.jointWeight A a x) = ∑ x : μ.fiber A a, f (μ.wt x) := by
    rw [sum_coe_sort μ.carrier (fun x => f (μ.jointWeight A a x)),
      sum_coe_sort (μ.fiber A a) (fun x => f (μ.wt x)), fiber, sum_filter]
    exact sum_congr rfl fun x _ => by unfold jointWeight; split <;> simp [hf]
  unfold Entropy.row Entropy.H
  rw [e negMulLog negMulLog_zero]
  exact congrArg (fun t => (∑ x : μ.fiber A a, negMulLog (μ.wt x)) - negMulLog t) (e id rfl)

/-- The normalized joint table has first word as its row and trace as its column. -/
def jointLaw (a : μ.carrier.image A) (x : μ.carrier) :=
  μ.mass⁻¹ * μ.jointWeight A a x

theorem conditional_scaled (hm : 0 < μ.mass) :
    μ.conditional A = μ.mass * Entropy.cond (μ.jointLaw A) := by
  rw [conditional_rows, Entropy.cond, mul_sum, ← sum_coe_sort]
  apply sum_congr rfl
  intro a _
  rw [← padded_row]
  unfold jointLaw
  rw [Entropy.row_scale, mul_inv_cancel_left₀ hm.ne']

end Table

variable {D r : ℕ}

def firstRow (hD : 2 ≤ D) : Fin D := ⟨0, by omega⟩
def lastRow (hD : 2 ≤ D) : Fin D := ⟨D-1, by omega⟩
def exterior (hD : 2 ≤ D) (last : Bool) := if last then lastRow hD else firstRow hD
def C (hD : 2 ≤ D) (μ : TraceMeasure D) := μ.conditional (row (firstRow hD))

/-- At width D at least two, adding any trace measure ν to μ cannot decrease
the mass-weighted conditional entropy given the first row. -/
theorem C_plus (hD : 2 ≤ D) (μ ν : TraceMeasure D) : C hD μ ≤ C hD (μ.plus ν) :=
  μ.conditional_plus _ ν

/-- All claims refer to the same measure. The construction field retains the
ordered lists for each residue, including singleton lists on an empty cut row. -/
structure OneCut (hD : 2 ≤ D) (μ ν : TraceMeasure D) (i : Fin D) (r : ℕ) : Prop where
  construction : ∃ L, Plan μ i r L ∧ Transport μ ν r L
  valid : Valid ν
  positive : 0 < ν.mass
  lower : μ.mass ≤ ν.mass
  upper : ν.mass ≤ 1 / (r : ℝ) + 2 * μ.mass
  short_mass : ν.eval (short i r) ≤ 2 * μ.mass
  no_long : ∀ t, 0 < ν.wt t → (row i t).length ≤ r
  lengths : ∀ j, lengthIntegral ν j = lengthIntegral μ j
  full_words : ∀ a : Bits, (if a.length = r then marginal ν i a else 0) = occurrences μ i r a / r
  counts : ∀ j s, 1 ≤ s →
    (∀ a, occurrences ν j s a ≤ occurrences μ j s a) ∧
    ∑ a ∈ binary s, (occurrences μ j s a - occurrences ν j s a) ≤
      ((s-1 : ℕ) : ℝ) * (ν.mass - μ.mass)
  entropy : C hD μ - psi ν.mass ≤ C hD ν

/-- For a valid measure μ of width at least two with both exterior length integrals
equal to one, a cut of positive size r on the first (false) or last (true) row yields
a valid measure ν preserving every row length integral. Its positive mass lies between
`μ.mass` and `1/r + 2 μ.mass`, and the mass-weighted conditional entropy given the first row drops
by at most `psi ν.mass`. The selected row has length at most r on the support,
with full-word marginals and window losses controlled as in `OneCut`. -/
theorem one_cut (hD : 2 ≤ D) (μ : TraceMeasure D) (v : Valid μ)
    (left : lengthIntegral μ (firstRow hD) = 1)
    (right : lengthIntegral μ (lastRow hD) = 1)
    (last : Bool) (hr : 1 ≤ r) :
    ∃ ν, OneCut hD μ ν (exterior hD last) r := by
  let i := exterior hD last
  have hi : lengthIntegral μ i = 1 := by
    unfold i
    cases last
    · exact left
    · exact right
  obtain ⟨L, p⟩ := plan_exists v i r
  obtain ⟨ν, h⟩ := transport_exists μ L hr
  obtain ⟨hv, hl⟩ := p.support h hr
  exact ⟨ν, ⟨L, p, h⟩, hv, (mass_pos_of_length i hi).trans_le (p.rebuild.mass h hr),
    p.rebuild.mass h hr, p.mass_bound h hr hi, p.short_bound h hr, hl, p.rebuild.lengths h hr,
    p.full_marginal h hr, fun j s _ => p.rebuild.coordinates h hr j s,
    p.rebuild.entropy h hr _ left⟩

end EntropyFormula1324.Fragments
