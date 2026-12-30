import EntropyFormula1324.Statement
import EntropyFormula1324.RowLaw

/-! # The normalized strip for one row

Conditioning on the initial row leaves the second coordinate uniform and independent
of the stream. The initial sign picks out one of the two letters in this row.
-/

noncomputable section
open MeasureTheory Set EntropyFormula1324.RowLaw
open scoped unitInterval ENNReal
namespace EntropyFormula1324.RowClocks

def A (p : Fin 4 → I → I) (x : I) : W 4 := fun n ↦ EntropyFormula1324.letter ((F p)^[n] x)

def B (q : Fin 2 → I → I) (y : I) : W 2 := fun n ↦ halfLabel ((G q)^[n] y)

def rowSet (i : Fin 2) : Set I := if i = 0 then rowOne else rowTwo

theorem fair (P : domain) (i j : Fin 2) :
    mass (Q P i) {w | w 0 = j} = 1 / 2 := by
  have pair : ∃ a : Fin 4, ∀ b : Fin 4, (sign b = j ∧ row b = i) ↔ b = a := by
    fin_cases i <;> fin_cases j <;> decide
  obtain ⟨a, ha⟩ := pair
  have e : anchor i {w | w 0 = j} = RowLaw.initialLetter a := by
    ext w
    change (stream i w 0 = j ∧ w ∈ origin i) ↔ w 0 = a
    rw [← ha (w 0)]
    by_cases h : w ∈ origin i
    · exact and_congr (by rw [stream_first i w h]) Iff.rfl
    · change (stream i w 0 = j ∧ w ∈ origin i) ↔ sign (w 0) = j ∧ w ∈ origin i
      simp [h]
  have hm : MeasurableSet {w : W 2 | w 0 = j} :=
    (measurableSet_singleton j).preimage (measurable_pi_apply 0)
  rw [Q_mass (toUniform P) i hm, e, P.property.2.1 a]
  norm_num

variable {p : Fin 4 → I → I} {q : Fin 2 → I → I}

theorem mem_rowSet (i : Fin 2) (x : I) :
    x ∈ rowSet i ↔ row (EntropyFormula1324.letter x) = i := by
  fin_cases i
  · change (EntropyFormula1324.letter x = 0 ∨ EntropyFormula1324.letter x = 1) ↔
      row (EntropyFormula1324.letter x) = 0
    generalize EntropyFormula1324.letter x = a
    fin_cases a <;> decide
  change (EntropyFormula1324.letter x = 2 ∨ EntropyFormula1324.letter x = 3) ↔
    row (EntropyFormula1324.letter x) = 1
  generalize EntropyFormula1324.letter x = a
  fin_cases a <;> decide

theorem sign_eq (x : I) : sign (EntropyFormula1324.letter x) = signLabel x := by
  unfold signLabel
  generalize EntropyFormula1324.letter x = a
  fin_cases a <;> decide

theorem measurable_A (hf : Measurable (F p)) : Measurable (A p) := by
  have cut (c : ℝ) : MeasurableSet {x : I | (x : ℝ) < c} :=
    measurableSet_lt measurable_subtype_coe measurable_const
  have hl : Measurable EntropyFormula1324.letter :=
    Measurable.ite (cut (1/4)) measurable_const <|
      Measurable.ite (cut (2/4)) measurable_const <|
        Measurable.ite (cut (3/4)) measurable_const measurable_const
  exact Measurable.of_eval fun n ↦ hl.comp (hf.iterate n)

theorem measurable_B (hg : Measurable (G q)) : Measurable (B q) := by
  have cut : MeasurableSet {x : I | (x : ℝ) < 1/2} :=
    measurableSet_lt measurable_subtype_coe measurable_const
  have hl : Measurable halfLabel := Measurable.ite cut measurable_const measurable_const
  exact Measurable.of_eval fun n ↦ hl.comp (hg.iterate n)

def strip (i : Fin 2) : Measure (I × I) :=
  (2 : ℝ≥0∞) • squareMeasure.restrict {z : I × I | z.1 ∈ rowSet i}

def readRow (p : Fin 4 → I → I) (i : Fin 2) : I × I → W 2 × I :=
  Prod.map (stream i ∘ A p) id

theorem initial_row (p : Fin 4 → I → I) (i : Fin 2) :
    A p ⁻¹' origin i = rowSet i := by
  ext x
  exact (mem_rowSet i x).symm

theorem ae_strip (p : Fin 4 → I → I) (hf : Measurable (F p)) (i : Fin 2)
    {D : I × I → Prop} :
    (∀ᵐ z ∂strip i, D z) ↔ ∀ᵐ z ∂squareMeasure, z.1 ∈ rowSet i → D z := by
  have hm : MeasurableSet (rowSet i) := by
    rw [← initial_row p i]
    exact (clopen_origin i).2.measurableSet.preimage (measurable_A hf)
  rw [strip, Measure.ae_ennreal_smul_measure_iff (by norm_num : (2 : ℝ≥0∞) ≠ 0)]
  exact ae_restrict_iff' (hm.preimage measurable_fst)

theorem strip_law (P : domain) (i : Fin 2) (hf : Measurable (F p))
    (hA : lineMeasure.map (A p) = (P.val : Measure (W 4))) :
    MeasurePreserving (readRow p i) (strip i) ((Q P i : Measure (W 2)).prod lineMeasure) := by
  let : IsProbabilityMeasure lineMeasure := by unfold lineMeasure; infer_instance
  have ha := measurable_A hf
  have hs := measurable_stream i
  have e : ((2 : ℝ≥0∞) • lineMeasure.restrict (rowSet i)).map (stream i ∘ A p) =
      (Q P i : Measure (W 2)) := by
    change _ = (conditioned P i : Measure (W 4)).map (stream i)
    rw [conditioned_eq (toUniform P) i]
    change _ = (ENNReal.ofReal 2 • (P.val : Measure (W 4)).restrict (origin i)).map (stream i)
    rw [← hA, Measure.restrict_map ha (clopen_origin i).2.measurableSet, initial_row,
      Measure.map_smul _ (hs.comp ha).aemeasurable, Measure.map_smul _ hs.aemeasurable,
      Measure.map_map hs ha]
    norm_num
  refine ⟨(hs.comp ha).prodMap measurable_id, ?_⟩
  have eq : strip i = ((2 : ℝ≥0∞) • lineMeasure.restrict (rowSet i)).prod lineMeasure := by
    rw [Measure.prod_smul_left, Measure.restrict_prod_eq_prod_univ, prod_univ]
    rfl
  rw [eq, readRow, ← Measure.map_prod_map _ _ (hs.comp ha) measurable_id, e, Measure.map_id]

end EntropyFormula1324.RowClocks
