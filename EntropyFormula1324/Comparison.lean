import EntropyFormula1324.Attained
import EntropyFormula1324.RealScores

/-! # Theorems 2 and 22 in the comparison namespace

The definitions below repeat those in Challenge. Each proof applies the corresponding
library theorem by definitional equality. The full library check covers Corollaries 15 to 17
and all other numbered results.

In Theorem 2, Lean rows 0 and 1 are paper rows 1 and 2. Letters 0 to 3 are
a, b, c, d, and sign 0 is open. In `Admissible`, `badPair` detects a violation
of Grouping, `witness` a failure of Closing, and `Q P 0 = Q P 1` states Agreement.

In Theorem 22, `RuleOne` is Grouping, `RuleTwo` gives the two clocks and
`RuleThree` is Closing. The two sets of scores agree before exponentiation.
The growth rate exists and is the attained maximum after exponentiation.
-/

namespace EntropyFormula

/- Counting definitions from Growth1324.Statement, growth-1324 v1.1.0
   (2bda31c5da9eb33e6c78e1cf5153615bfd308cd4), Apache License 2.0.
   Copyright 2026 Adam Benenson. -/
namespace Growth1324

/-- The permutation `π` avoids 1324: there are no four positions `i < j < k < l` whose values
satisfy `π i < π k < π j < π l`. The positions need not be adjacent. -/
def Avoids {n : ℕ} (π : Equiv.Perm (Fin n)) : Prop :=
  ¬ ∃ i j k l : Fin n, i < j ∧ j < k ∧ k < l ∧ π i < π k ∧ π k < π j ∧ π j < π l

/-- The number of permutations of `n` elements that avoid 1324. -/
noncomputable def a (n : ℕ) : ℕ := Nat.card {π : Equiv.Perm (Fin n) // Avoids π}

end Growth1324

noncomputable section
open MeasureTheory Filter Topology

namespace RowLaw
open Set

/-- A one-sided infinite word on k letters. -/
abbrev W (k : ℕ) := ℕ → Fin k

/-- A block of n letters used to test a prefix. -/
abbrev Word (k n : ℕ) := Fin n → Fin k

/-- A probability law on infinite words. -/
abbrev Law (k : ℕ) := ProbabilityMeasure (W k)

variable {k n : ℕ}

/-- The first n letters of a word. -/
def pref (n : ℕ) (x : W k) : Word k n := fun j ↦ x j.val

/-- Drop t initial letters for the stationarity test. -/
def shift (t : ℕ) (x : W k) : W k := fun j ↦ x (t + j)

/-- The event that the word begins with w. -/
def cyl (w : Word k n) : Set (W k) := pref n ⁻¹' {w}

/-- The probability of an event `A` under the one-sided word law `P`, as a real number. -/
def mass (P : Law k) (A : Set (W k)) : ℝ := (P : Measure (W k)).real A

/-- The probability that the initial `n` letters form the word `w`. -/
def prob (P : Law k) (w : Word k n) : ℝ := mass P (cyl w)

/-- Deleting the initial letter preserves the law of the infinite word. -/
def Stationary (P : Law k) : Prop :=
  (P : Measure (W k)).map (shift 1) = (P : Measure (W k))

/-- Letters a and b belong to row 0, c and d to row 1. -/
def row (a : Fin 4) : Fin 2 := if a.val < 2 then 0 else 1

/-- Opens have sign 0 and closes have sign 1. -/
def sign (a : Fin 4) : Fin 2 := if a = 1 ∨ a = 3 then 1 else 0

/-- The first letter belongs to the chosen row. -/
def origin (i : Fin 2) : Set (W 4) := {x | row (x 0) = i}

/-- Count visits to row i strictly before position t. -/
def rank (i : Fin 2) (x : W 4) (t : ℕ) : ℕ :=
  ∑ u ∈ Finset.range t, if row (x u) = i then 1 else 0

/-- Delete the other row and read the signs of row `i` in order, coding opens
by 0 and closes by 1. Missing signs are padded with 0. -/
def stream (i : Fin 2) (x : W 4) : W 2 := by
  classical
  exact fun j ↦ if ∃ t, row (x t) = i ∧ rank i x t = j ∧ sign (x t) = 1 then 1 else 0

end RowLaw

open scoped ENNReal

namespace RowLaw
open Set

/-- The event used to test the four equal letter masses. -/
def initialLetter (a : Fin 4) : Set (W 4) := {x | x 0 = a}

/-- Change in the earlier balance, +1 for `a`, −1 for `b` and zero in the later row. -/
def earlierStep (a : Fin 4) : ℤ := if a = 0 then 1 else if a = 1 then -1 else 0

/-- Change in the later balance, +1 for `c`, −1 for `d` and zero in the earlier row. -/
def laterStep (a : Fin 4) : ℤ := if a = 2 then 1 else if a = 3 then -1 else 0

variable {n : ℕ}

/-- A finite failure of closing. Starting at `a`, the earlier balance stays positive
on every nonempty prefix while the later balance ends negative. -/
def witness (w : Word 4 n) : Prop :=
  (∃ h : 0 < n, w ⟨0,h⟩ = 0) ∧
  (∀ j : Fin n, 0 < ∑ u ∈ Finset.Iic j, earlierStep (w u)) ∧
  (∑ u, laterStep (w u)) < 0

/-- A pair violating grouping. A `b` follows a later-row letter or a `c` precedes
an earlier-row letter. -/
def badPair (w : Word 4 n) : Prop :=
  n = 2 ∧ ∃ h : 1 < n,
    let a := w ⟨0, by omega⟩
    let b := w ⟨1, h⟩
    (b = 1 ∧ row a ≠ 0) ∨ (a = 2 ∧ row b ≠ 1)

/-- Normalize the restriction to an initial letter in row `i`. For an admissible law
this event has mass one half. For a null event we use Mathlib's default for
normalization of the zero measure. -/
def conditioned (P : Law 4) (i : Fin 2) : Law 4 :=
  FiniteMeasure.normalize ⟨(P : Measure (W 4)).restrict (origin i), by infer_instance⟩

/-- The row law `Qᵢ`. Condition on the initial letter belonging to row `i`,
keep that letter, delete the other row and read the signs. -/
def Q (P : Law 4) (i : Fin 2) : Law 2 := (conditioned P i).map (stream i)

end RowLaw

section
open RowLaw

/-- Definition 1 gives five conditions on a four-letter law. The two forbidden
prefix conditions are grouping and closing, respectively. -/
def Admissible (P : Law 4) : Prop :=
  Stationary P ∧
  (∀ a, mass P (initialLetter a) = 1/4) ∧
  (∀ n, ∀ w : Word 4 n, badPair w → prob P w = 0) ∧
  (∀ n, ∀ w : Word 4 n, witness w → prob P w = 0) ∧
  Q P 0 = Q P 1

end

namespace Entropy
open Finset Real

variable {W V : Type*} [Fintype W] [Fintype V]

/-- Entropy of a finite probability vector, extended to arbitrary real arrays. -/
def H (p : W → ℝ) : ℝ := ∑ w, negMulLog (p w)

/-- Homogeneous entropy of a slice, i.e. mass times entropy after normalization. -/
def row (p : W → ℝ) : ℝ := H p - negMulLog (∑ w, p w)

/-- Entropy of the second coordinate given the first. -/
def cond (r : W → V → ℝ) : ℝ := ∑ w, row (r w)

end Entropy

namespace Entropy

variable {A : Type*} [Fintype A]

/-- Entropy of the initial letter given its next s letters. -/
def h (P : ∀ n : ℕ, (Fin n → A) → ℝ) (s : ℕ) : ℝ :=
  cond (fun (w : Fin s → A) a => P (s + 1) (Fin.cons a w))

end Entropy

namespace ProjectedEntropy
open RowLaw Entropy

variable {k : ℕ}

/-- Prefix probabilities at every block length. -/
def table (P : Law k) (n : ℕ) : Word k n → ℝ := prob P

/-- The entropy rate, as the infimum over lengths of the conditioning block.
For stationary laws it is the limit of the entropy of the first n letters divided
by n, as in the paper (EntropyFormula1324.ProjectedEntropy.block_rate). -/
def rate (P : Law k) : ℝ := ⨅ s, Entropy.h (table P) s

/-- The stationary score uses the word entropy rate and the rate of row i. -/
def score (P : Law 4) (i : Fin 2) : ℝ := 4 * rate P - 2 * rate (Q P i)

end ProjectedEntropy

open scoped unitInterval

/-- Lebesgue measure on the unit interval, of total mass one. -/
def lineMeasure : Measure I := volume

/-- Lebesgue measure on the unit square, in coordinate order (x,t) or (x,s). -/
def squareMeasure : Measure (I × I) := lineMeasure.prod lineMeasure

/-- Each entry is Borel measurable and has integral 1/k.
The entries sum to one almost everywhere. -/
def Normalized {k : ℕ} (p : Fin k → I → I) : Prop :=
  (∀ j, Measurable (p j)) ∧
  (∀ᵐ y ∂lineMeasure, (∑ j : Fin k, (p j y : ℝ)) = 1) ∧
  ∀ j, (∫ y, (p j y : ℝ) ∂lineMeasure) = 1 / (k : ℝ)

/-- The j-th cumulative function starts at the left endpoint j/k. -/
def cumulative {k : ℕ} (p : Fin k → I → I) (j : Fin k) (y : I) : ℝ :=
  (j.val : ℝ) / (k : ℝ) + ∫ u in Set.Iic y, (p j u : ℝ) ∂lineMeasure

/-- The infimum in I of the level set where the cumulative function selected by
`label x` equals x, with value 1 for an empty set. For normalized weights and a
measurable partition assigning x to an interval [j/k, (j+1)/k] containing it,
this is the leftmost solution. -/
def T {k : ℕ} (p : Fin k → I → I) (label : I → Fin k) (x : I) : I :=
  sInf {y : I | cumulative p (label x) y = (x : ℝ)}

/-- Integrated entropy with the natural logarithm. Real.log 0 = 0 in Mathlib. -/
def E {k : ℕ} (p : Fin k → I → I) : ℝ :=
  -(∫ y, (∑ j : Fin k, (p j y : ℝ) * Real.log (p j y : ℝ)) ∂lineMeasure)

/-- Letters a,b,c,d are numbered 0,1,2,3. Each cut belongs to the next letter,
and the final interval includes 1. -/
def letter (x : I) : Fin 4 :=
  if (x : ℝ) < 1 / 4 then 0 else if (x : ℝ) < 2 / 4 then 1
  else if (x : ℝ) < 3 / 4 then 2 else 3

/-- The two labels are + (0) on [0,1/2) and − (1) on [1/2,1]. -/
def halfLabel (x : I) : Fin 2 :=
  if (x : ℝ) < 1 / 2 then 0 else 1

/-- The map `T` with quarter labels `letter`. For normalized weights it takes
the leftmost solution on the branch selected by the quarter containing x. -/
def F (p : Fin 4 → I → I) : I → I := T p letter

/-- The map `T` with half-interval labels `halfLabel`. For normalized weights it
takes the leftmost solution on the branch selected by the half containing x. -/
def G (q : Fin 2 → I → I) : I → I := T q halfLabel

/-- Row one consists of a and b. -/
def rowOne : Set I := {x | letter x = 0 ∨ letter x = 1}

/-- Row two consists of c and d. -/
def rowTwo : Set I := {x | letter x = 2 ∨ letter x = 3}

/-- The signs in letter order are +, −, +, −, using the numbering of halfLabel. -/
def signLabel (x : I) : Fin 2 :=
  if letter x = 0 ∨ letter x = 2 then 0 else 1

/-- The first exponent in letter order is 1, −1, 0, 0. -/
def delta (x : I) : ℤ :=
  if letter x = 0 then 1 else if letter x = 1 then -1 else 0

/-- The second exponent in letter order is 0, 0, 1, −1. -/
def eta (x : I) : ℤ :=
  if letter x = 2 then 1 else if letter x = 3 then -1 else 0

/-- Rule 1 restricts transitions into b and out of c. -/
def RuleOne (p : Fin 4 → I → I) : Prop :=
  ∀ᵐ x ∂lineMeasure,
    (letter (F p x) = 1 → x ∈ rowOne) ∧ (letter x = 2 → F p x ∈ rowTwo)

/-- Rule 2 for one row R. Its strip has mass 1/2, hence the factor 2.
The last two equations together specify the dynamics on the whole square. -/
def RuleTwo (p : Fin 4 → I → I) (q : Fin 2 → I → I) (R : Set I) (Y : I × I → I) : Prop :=
  Measurable Y ∧
  Measure.map Y ((2 : ℝ≥0∞) • squareMeasure.restrict {z : I × I | z.1 ∈ R}) = lineMeasure ∧
  (∀ᵐ z ∂squareMeasure, z.1 ∈ R → halfLabel (Y z) = signLabel z.1) ∧
  (∀ᵐ z ∂squareMeasure, z.1 ∈ R → Y (F p z.1, z.2) = G q (Y z)) ∧
  (∀ᵐ z ∂squareMeasure, z.1 ∉ R → Y (F p z.1, z.2) = Y z)

/-- The scaled argument is nonnegative, so projection onto I takes its minimum with 1. -/
def scaled (x s : I) : I :=
  Set.projIcc (0 : ℝ) 1 zero_le_one ((s : ℝ) * (2 : ℝ) ^ (-delta x))

/-- Rule 3. The upper edge condition holds at every x. The two interior
conditions use product Lebesgue measure on the indicated parts of the square. -/
def RuleThree (p : Fin 4 → I → I) (U : I × I → I) : Prop :=
  Measurable U ∧
  (∀ x : I, U (x, 1) = 1) ∧
  (∀ᵐ z ∂squareMeasure, 0 < (z.2 : ℝ) → (z.2 : ℝ) < 1 →
    (U z : ℝ) ≤ (2 : ℝ) ^ (eta z.1) * (U (F p z.1, scaled z.1 z.2) : ℝ)) ∧
  (∀ᵐ z ∂squareMeasure, letter z.1 = 0 → 1 / 2 < (z.2 : ℝ) → (z.2 : ℝ) < 1 →
    U (F p z.1, z.2) = 1)

/-- The feasible tuple of Section 6 consists of nine functions satisfying the three rules. -/
def Feasible (p : Fin 4 → I → I) (q : Fin 2 → I → I) (Y₁ Y₂ U : I × I → I) : Prop :=
  Normalized p ∧ Normalized q ∧ RuleOne p ∧
  RuleTwo p q rowOne Y₁ ∧ RuleTwo p q rowTwo Y₂ ∧ RuleThree p U

/-- The exponentiated values realized by feasible choices. -/
def values : Set ℝ :=
  {v | ∃ (p : Fin 4 → I → I) (q : Fin 2 → I → I) (Y₁ Y₂ U : I × I → I),
    Feasible p q Y₁ Y₂ U ∧ v = Real.exp (4 * E p - 2 * E q)}

/-- The growth rate exists and is the attained maximum of the feasible values. -/
def AttainedGrowth : Prop :=
  ∃ L : ℝ,
    Tendsto (fun n : ℕ ↦ (EntropyFormula.Growth1324.a n : ℝ) ^ (1 / (n : ℝ))) atTop (𝓝 L) ∧
    IsGreatest values L

/-- Theorem 2. The counting roots converge to a growth rate whose logarithm
is the greatest score attained by an admissible stationary word law. -/
theorem stationary_growth :
    ∃ L : ℝ,
      Tendsto (fun n : ℕ ↦ (EntropyFormula.Growth1324.a n : ℝ) ^ (1 / (n : ℝ))) atTop (𝓝 L) ∧
      IsGreatest ((fun P : RowLaw.Law 4 ↦ ProjectedEntropy.score P 0) '' {P | Admissible P})
        (Real.log L) := by
  exact EntropyFormula1324.stationary_growth

/-- The first sentence of Theorem 22. The feasible integral scores are exactly
the scores of the admissible stationary laws in Theorem 2, before exponentiation. -/
theorem integral_scores_eq_stationary_scores :
    {r : ℝ | ∃ (p : Fin 4 → I → I) (q : Fin 2 → I → I) (Y₁ Y₂ U : I × I → I),
      Feasible p q Y₁ Y₂ U ∧ r = 4 * E p - 2 * E q} =
    (fun P : RowLaw.Law 4 ↦ ProjectedEntropy.score P 0) '' {P | Admissible P} := by
  exact EntropyFormula1324.integral_scores_eq_stationary_scores

/-- The formula for L in Theorem 22. The growth rate is the greatest exponentiated
integral score. -/
theorem attainedGrowth : AttainedGrowth := by
  exact EntropyFormula1324.attainedGrowth

end
end EntropyFormula
