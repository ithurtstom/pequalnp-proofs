import PEqualNP.Defs

theorem PEqualNP.Outside.L_meta_72523 : (∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.Monotone2 C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 10 C ∧
  C.size ≤ 14 ∧
  PEqualNP.Represents.Represents (fun (i : Fin 5) (j : Fin 5) => Nat.testBit 20494765 (5 * i.val + j.val)) C) := by
  let C : PEqualNP.CircuitLowerBounds.Circuit :=
    ⟨[⟨.or, [0, 1]⟩, ⟨.or, [5, 9]⟩, ⟨.or, [6, 11]⟩, ⟨.or, [7, 8]⟩, ⟨.or, [5, 13]⟩, ⟨.or, [6, 13]⟩, ⟨.and, [10, 14]⟩, ⟨.and, [2, 15]⟩, ⟨.and, [3, 11]⟩, ⟨.and, [4, 12]⟩, ⟨.or, [16, 17]⟩, ⟨.or, [20, 18]⟩, ⟨.or, [21, 19]⟩], 22⟩
  refine ⟨C, ?_, by decide +kernel, by decide +kernel, by decide +kernel⟩
  simp [PEqualNP.MetaComplexity.Monotone2, C]
