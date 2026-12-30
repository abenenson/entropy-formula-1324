module

public import Growth1324.Statement
public import Mathlib.MeasureTheory.Constructions.UnitInterval
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.MeasureTheory.Measure.Prod
public import Mathlib.Order.CompleteLatticeIntervals

/-! # An attained integral formula for the growth rate

`AttainedGrowth` states the theorem. All functions below take values in the
indicated types everywhere. In particular, `I` is the closed real interval [0,1] with
its Borel measurable space, and the product measurable space on `I × I` is Borel.
-/

@[expose] public section

noncomputable section

open Filter MeasureTheory Topology
open scoped unitInterval ENNReal

namespace EntropyFormula1324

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

/-- All nine functions and the three rules for a feasible choice. -/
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
    Tendsto (fun n : ℕ ↦ (Growth1324.a n : ℝ) ^ (1 / (n : ℝ))) atTop (𝓝 L) ∧
    IsGreatest values L

end EntropyFormula1324
