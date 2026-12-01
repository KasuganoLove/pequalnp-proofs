import PEqualNP.Defs.Represents
import PEqualNP.Defs.NestedCoverCircuit

-- A checked research upper bound, one gate above the official L-clb-167 target.
namespace PEqualNP.Research.DualCircuitResearch
open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity

def witness : Circuit :=
  ⟨[
    ⟨.and, [5, 2]⟩,
    ⟨.or, [4, 8]⟩,
    ⟨.or, [0, 9]⟩,
    ⟨.or, [7, 6]⟩,
    ⟨.or, [5, 2]⟩,
    ⟨.and, [1, 6]⟩,
    ⟨.or, [11, 1]⟩,
    ⟨.and, [12, 14]⟩,
    ⟨.and, [0, 9]⟩,
    ⟨.or, [13, 10]⟩,
    ⟨.or, [3, 16]⟩,
    ⟨.or, [12, 14]⟩,
    ⟨.and, [1, 7]⟩,
    ⟨.or, [20, 18]⟩,
    ⟨.and, [17, 19]⟩,
    ⟨.or, [21, 15]⟩
  ], 22⟩

theorem monotone : Monotone2 witness := by
  simp [Monotone2, witness]

theorem readsBack : PEqualNP.MetaComplexity.NestedCover.ReadsBack 8 witness := by
  unfold PEqualNP.MetaComplexity.NestedCover.ReadsBack
  decide +kernel

theorem size : witness.size = 16 := rfl

theorem outputsInRange : witness.output < 8 + witness.size ∧ 23 < 8 + witness.size := by
  decide +kernel

set_option maxRecDepth 4096 in
set_option maxHeartbeats 2000000 in
theorem represents :
    PEqualNP.Represents.Represents (fun (i j : Fin 4) => Nat.testBit 862 (4 * i.val + j.val)) witness := by
  decide +kernel

set_option maxRecDepth 4096 in
set_option maxHeartbeats 2000000 in
theorem representsComplement :
    PEqualNP.Represents.Represents (fun (i j : Fin 4) => !(Nat.testBit 862 (4 * i.val + j.val))) {witness with output := 23} := by
  decide +kernel

end PEqualNP.Research.DualCircuitResearch
