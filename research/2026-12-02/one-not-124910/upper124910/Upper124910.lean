import PEqualNP.Defs

namespace PEqualNP.Research.OneNot124910
open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity

def witness : Circuit :=
  ⟨[
    ⟨.or, [9, 0]⟩,
    ⟨.or, [4, 8]⟩,
    ⟨.or, [1, 13]⟩,
    ⟨.or, [2, 13]⟩,
    ⟨.or, [3, 5]⟩,
    ⟨.or, [16, 7]⟩,
    ⟨.or, [6, 17]⟩,
    ⟨.or, [12, 10]⟩,
    ⟨.or, [19, 17]⟩,
    ⟨.and, [14, 20]⟩,
    ⟨.and, [18, 12]⟩,
    ⟨.or, [21, 22]⟩,
    ⟨.and, [6, 15]⟩,
    ⟨.or, [24, 23]⟩
  ], 25⟩

theorem monotone : Monotone2 witness := by
  simp [Monotone2, witness]

theorem notCount : PEqualNP.NotBracket.notCount witness = 0 := by
  decide +kernel

set_option maxRecDepth 4096 in
set_option maxHeartbeats 2000000 in
theorem upper :
    ∃ C : PEqualNP.CircuitLowerBounds.Circuit,
      PEqualNP.MetaComplexity.FanInTwo C ∧
      PEqualNP.MetaComplexity.NestedCover.ReadsBack 12 C ∧
      PEqualNP.NotBracket.notCount C ≤ 1 ∧
      C.size ≤ 14 ∧
      PEqualNP.Represents.Represents (fun (i j : Fin 6) => Nat.testBit 13341038215 (6 * i.val + j.val)) C := by
  refine ⟨witness, ?_, ?_, ?_, ?_, ?_⟩
  · simp [FanInTwo, witness]
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel

end PEqualNP.Research.OneNot124910
