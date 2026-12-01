import PEqualNP.Defs.Represents
import PEqualNP.Defs.NestedCoverCircuit

-- Research certificates for the circuits actually found by CPU search.
-- Every associated official task asks for at most ten gates.
-- These witnesses use eleven or twelve gates and DO NOT prove those tasks.
-- No minimality or new upstream contribution is claimed.

namespace PEqualNP.Research.CircuitResearch

open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity

-- L-meta-19527: searched target ten; actual witness 11.
def witness19527 : Circuit :=
  ⟨[
    ⟨.and, [0, 7]⟩,
    ⟨.or, [4, 3]⟩,
    ⟨.and, [1, 9]⟩,
    ⟨.or, [10, 8]⟩,
    ⟨.not, [11]⟩,
    ⟨.and, [14, 13]⟩,
    ⟨.and, [6, 4]⟩,
    ⟨.or, [16, 15]⟩,
    ⟨.and, [11, 5]⟩,
    ⟨.or, [17, 18]⟩,
    ⟨.or, [12, 19]⟩
  ], 20⟩

theorem witness19527_fanInTwo : FanInTwo witness19527 := by
  simp [FanInTwo, witness19527]

theorem witness19527_readsBack : PEqualNP.MetaComplexity.NestedCover.ReadsBack 10 witness19527 := by
  unfold PEqualNP.MetaComplexity.NestedCover.ReadsBack
  decide +kernel

theorem witness19527_size : witness19527.size = 11 := rfl

set_option maxRecDepth 4096 in
set_option maxHeartbeats 2000000 in
theorem witness19527_represents :
    PEqualNP.Represents.Represents (fun (i j : Fin 5) => Nat.testBit 3187468 (5 * i.val + j.val)) witness19527 := by
  decide +kernel

-- L-meta-19679: searched target ten; actual witness 11.
def witness19679 : Circuit :=
  ⟨[
    ⟨.or, [0, 3]⟩,
    ⟨.or, [7, 10]⟩,
    ⟨.or, [7, 5]⟩,
    ⟨.or, [11, 9]⟩,
    ⟨.and, [0, 9]⟩,
    ⟨.not, [13]⟩,
    ⟨.or, [4, 6]⟩,
    ⟨.and, [12, 10]⟩,
    ⟨.and, [16, 15]⟩,
    ⟨.or, [18, 17]⟩,
    ⟨.or, [19, 14]⟩
  ], 20⟩

theorem witness19679_fanInTwo : FanInTwo witness19679 := by
  simp [FanInTwo, witness19679]

theorem witness19679_readsBack : PEqualNP.MetaComplexity.NestedCover.ReadsBack 10 witness19679 := by
  unfold PEqualNP.MetaComplexity.NestedCover.ReadsBack
  decide +kernel

theorem witness19679_size : witness19679.size = 11 := rfl

set_option maxRecDepth 4096 in
set_option maxHeartbeats 2000000 in
theorem witness19679_represents :
    PEqualNP.Represents.Represents (fun (i j : Fin 5) => Nat.testBit 11700309 (5 * i.val + j.val)) witness19679 := by
  decide +kernel

-- L-meta-19703: searched target ten; actual witness 11.
def witness19703 : Circuit :=
  ⟨[
    ⟨.or, [5, 4]⟩,
    ⟨.or, [3, 0]⟩,
    ⟨.or, [1, 8]⟩,
    ⟨.and, [12, 10]⟩,
    ⟨.or, [10, 1]⟩,
    ⟨.or, [9, 13]⟩,
    ⟨.or, [3, 15]⟩,
    ⟨.and, [11, 9]⟩,
    ⟨.not, [16]⟩,
    ⟨.and, [18, 14]⟩,
    ⟨.or, [17, 19]⟩
  ], 20⟩

theorem witness19703_fanInTwo : FanInTwo witness19703 := by
  simp [FanInTwo, witness19703]

theorem witness19703_readsBack : PEqualNP.MetaComplexity.NestedCover.ReadsBack 10 witness19703 := by
  unfold PEqualNP.MetaComplexity.NestedCover.ReadsBack
  decide +kernel

theorem witness19703_size : witness19703.size = 11 := rfl

set_option maxRecDepth 4096 in
set_option maxHeartbeats 2000000 in
theorem witness19703_represents :
    PEqualNP.Represents.Represents (fun (i j : Fin 5) => Nat.testBit 7865809 (5 * i.val + j.val)) witness19703 := by
  decide +kernel

-- L-meta-19517: searched target ten; actual witness 12.
def witness19517 : Circuit :=
  ⟨[
    ⟨.or, [4, 0]⟩,
    ⟨.and, [10, 7]⟩,
    ⟨.and, [4, 8]⟩,
    ⟨.or, [0, 3]⟩,
    ⟨.or, [13, 7]⟩,
    ⟨.or, [13, 1]⟩,
    ⟨.or, [14, 12]⟩,
    ⟨.and, [9, 15]⟩,
    ⟨.or, [16, 9]⟩,
    ⟨.not, [18]⟩,
    ⟨.or, [17, 19]⟩,
    ⟨.or, [20, 11]⟩
  ], 21⟩

theorem witness19517_fanInTwo : FanInTwo witness19517 := by
  simp [FanInTwo, witness19517]

theorem witness19517_readsBack : PEqualNP.MetaComplexity.NestedCover.ReadsBack 10 witness19517 := by
  unfold PEqualNP.MetaComplexity.NestedCover.ReadsBack
  decide +kernel

theorem witness19517_size : witness19517.size = 12 := rfl

set_option maxRecDepth 4096 in
set_option maxHeartbeats 2000000 in
theorem witness19517_represents :
    PEqualNP.Represents.Represents (fun (i j : Fin 5) => Nat.testBit 7876468 (5 * i.val + j.val)) witness19517 := by
  decide +kernel

-- L-meta-19519: searched target ten; actual witness 12.
def witness19519 : Circuit :=
  ⟨[
    ⟨.or, [5, 6]⟩,
    ⟨.or, [1, 3]⟩,
    ⟨.or, [7, 5]⟩,
    ⟨.and, [10, 4]⟩,
    ⟨.and, [9, 11]⟩,
    ⟨.not, [12]⟩,
    ⟨.or, [12, 0]⟩,
    ⟨.or, [1, 2]⟩,
    ⟨.or, [17, 15]⟩,
    ⟨.and, [18, 16]⟩,
    ⟨.or, [19, 13]⟩,
    ⟨.or, [20, 14]⟩
  ], 21⟩

theorem witness19519_fanInTwo : FanInTwo witness19519 := by
  simp [FanInTwo, witness19519]

theorem witness19519_readsBack : PEqualNP.MetaComplexity.NestedCover.ReadsBack 10 witness19519 := by
  unfold PEqualNP.MetaComplexity.NestedCover.ReadsBack
  decide +kernel

theorem witness19519_size : witness19519.size = 12 := rfl

set_option maxRecDepth 4096 in
set_option maxHeartbeats 2000000 in
theorem witness19519_represents :
    PEqualNP.Represents.Represents (fun (i j : Fin 5) => Nat.testBit 3675834 (5 * i.val + j.val)) witness19519 := by
  decide +kernel

-- L-meta-19524: searched target ten; actual witness 12.
def witness19524 : Circuit :=
  ⟨[
    ⟨.or, [2, 0]⟩,
    ⟨.or, [9, 4]⟩,
    ⟨.or, [7, 9]⟩,
    ⟨.or, [7, 5]⟩,
    ⟨.not, [12]⟩,
    ⟨.or, [0, 14]⟩,
    ⟨.and, [10, 13]⟩,
    ⟨.or, [3, 15]⟩,
    ⟨.and, [17, 11]⟩,
    ⟨.and, [1, 6]⟩,
    ⟨.or, [18, 16]⟩,
    ⟨.or, [19, 20]⟩
  ], 21⟩

theorem witness19524_fanInTwo : FanInTwo witness19524 := by
  simp [FanInTwo, witness19524]

theorem witness19524_readsBack : PEqualNP.MetaComplexity.NestedCover.ReadsBack 10 witness19524 := by
  unfold PEqualNP.MetaComplexity.NestedCover.ReadsBack
  decide +kernel

theorem witness19524_size : witness19524.size = 12 := rfl

set_option maxRecDepth 4096 in
set_option maxHeartbeats 2000000 in
theorem witness19524_represents :
    PEqualNP.Represents.Represents (fun (i j : Fin 5) => Nat.testBit 12063829 (5 * i.val + j.val)) witness19524 := by
  decide +kernel

-- L-meta-19673: searched target ten; actual witness 12.
def witness19673 : Circuit :=
  ⟨[
    ⟨.or, [6, 8]⟩,
    ⟨.or, [3, 4]⟩,
    ⟨.or, [10, 1]⟩,
    ⟨.not, [12]⟩,
    ⟨.or, [0, 5]⟩,
    ⟨.and, [1, 10]⟩,
    ⟨.and, [14, 13]⟩,
    ⟨.and, [11, 6]⟩,
    ⟨.or, [15, 16]⟩,
    ⟨.and, [2, 7]⟩,
    ⟨.or, [18, 17]⟩,
    ⟨.or, [19, 20]⟩
  ], 21⟩

theorem witness19673_fanInTwo : FanInTwo witness19673 := by
  simp [FanInTwo, witness19673]

theorem witness19673_readsBack : PEqualNP.MetaComplexity.NestedCover.ReadsBack 10 witness19673 := by
  unfold PEqualNP.MetaComplexity.NestedCover.ReadsBack
  decide +kernel

theorem witness19673_size : witness19673.size = 12 := rfl

set_option maxRecDepth 4096 in
set_option maxHeartbeats 2000000 in
theorem witness19673_represents :
    PEqualNP.Represents.Represents (fun (i j : Fin 5) => Nat.testBit 3249493 (5 * i.val + j.val)) witness19673 := by
  decide +kernel

end PEqualNP.Research.CircuitResearch
