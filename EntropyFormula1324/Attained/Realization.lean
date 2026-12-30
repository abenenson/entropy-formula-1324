import EntropyFormula1324.GrowthReduction
import EntropyFormula1324.IntervalCoding
import EntropyFormula1324.RowClocks
import EntropyFormula1324.ScanBalance

/-! # Realizing the stationary laws on the interval and square

The orbit codes start at time zero in all four constructions. Hence the
pushforwards agree by definition, with the same endpoint conventions.
-/

namespace EntropyFormula1324.Attained
open GrowthReduction IntervalCoding

/-- Both ranks in the binary realization use the same weights and tie coordinate. -/
theorem coding : Coding where
  four p hp := by
    obtain ⟨hf, hmap, _, _, hs, hb, he⟩ := F_forward hp
    exact ⟨⟨hf, hmap⟩, law hp letter_partition, rfl, ⟨hs, hb⟩, he⟩
  binary q hq := by
    obtain ⟨hg, hmap, _, _, hs, hb, he⟩ := G_forward hq
    exact ⟨⟨hg, hmap⟩, law hq half_partition, rfl, ⟨hs, hb⟩, he⟩
  realizeFour P hP := by
    obtain ⟨hp, _, hmap, _⟩ := F_converse hP.1 hP.2
    exact ⟨weights P, hp, hmap⟩
  realizeBinary μ hμ := by
    obtain ⟨hq, _, hmap, hr⟩ := G_converse hμ.1 hμ.2
    exact ⟨weights μ, hq, hmap, hr.mono fun _ h ↦ h.1, hr.mono fun _ h ↦ h.2.1⟩

theorem scan : Scan :=
  fun _ P hA hf ↦ ScanBalance.ruleThree_iff hf P (Eq.symm hA)

/-- Reassemble the two rank identities on the product of the row law and
line measure before pulling them back to the initial strip. -/
theorem clocks : Clocks where
  initial := RowClocks.fair
  read P i _ _ _ hA hf hY hg := RowClocks.map_B P i hf hA hg hY
  build P i _ q hA hf hr := RowClocks.ruleTwo_of_rank (q := q) P i hf hA (hr.1.and hr.2)

theorem stationary_max_of_bounds :
    Lower → Upper →
      IsGreatest ((fun P : RowLaw.domain ↦ ProjectedEntropy.score P 0) '' RowLaw.matching)
        (Real.log Strip.L) :=
  GrowthReduction.isGreatest_of_bounds

theorem attainedGrowth_of_bounds : Lower → Upper → EntropyFormula1324.AttainedGrowth :=
  GrowthReduction.attainment_of_reduction coding scan clocks

end EntropyFormula1324.Attained
