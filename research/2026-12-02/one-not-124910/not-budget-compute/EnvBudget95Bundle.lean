import BudgetInputNode
import BudgetInputExpand
import BudgetInputPermutation

-- Source: EnvBudget95Subs.lean

namespace PEqualNP.Research.Budget95

open PEqualNP.Outside.V_meta_125422__k13_aux

open PEqualNP.Research.NotBudgetSoundness

def b95_inputs : List Nat := [63, 4032, 258048, 16515072, 1056964608, 67645734912, 1090785345, 2181570690, 4363141380, 8726282760, 17452565520, 34905131040]

def b95_lanes_0 : List (Nat × Nat) := []
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem b95_0 : SubRefuteNI b95_inputs 45760 3 1 :=
  prove_nodeNI true b95_inputs (lanes := b95_lanes_0)
    ball_nil (by decide +kernel)

def b95_lanes_1 : List (Nat × Nat) := []
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem b95_1 : SubRefuteNI b95_inputs 9663677001 3 1 :=
  prove_nodeNI true b95_inputs (lanes := b95_lanes_1)
    ball_nil (by decide +kernel)

def b95_lanes_2 : List (Nat × Nat) := []
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem b95_2 : SubRefuteNI b95_inputs 9663713856 3 1 :=
  prove_nodeNI true b95_inputs (lanes := b95_lanes_2)
    ball_nil (by decide +kernel)

def b95_lanes_3 : List (Nat × Nat) := []
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem b95_3 : SubRefuteNI b95_inputs 13958696960 3 1 :=
  prove_nodeNI true b95_inputs (lanes := b95_lanes_3)
    ball_nil (by decide +kernel)

def b95_lanes_4 : List (Nat × Nat) := []
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem b95_4 : SubRefuteNI b95_inputs 845 3 1 :=
  prove_nodeNI true b95_inputs (lanes := b95_lanes_4)
    ball_nil (by decide +kernel)

def b95_lanes_5 : List (Nat × Nat) := [(845,4)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem b95_5 : SubRefuteNI b95_inputs 975 4 1 :=
  prove_nodeNI true b95_inputs (lanes := b95_lanes_5)
    (ball_cons b95_4 ball_nil) (by decide +kernel)

def b95_lanes_6 : List (Nat × Nat) := []
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem b95_6 : SubRefuteNI b95_inputs 11811160075 3 1 :=
  prove_nodeNI true b95_inputs (lanes := b95_lanes_6)
    ball_nil (by decide +kernel)

def b95_lanes_7 : List (Nat × Nat) := [(11811160075,4)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem b95_7 : SubRefuteNI b95_inputs 16106127375 4 1 :=
  prove_nodeNI true b95_inputs (lanes := b95_lanes_7)
    (ball_cons b95_6 ball_nil) (by decide +kernel)

def b95_lanes_8 : List (Nat × Nat) := []
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem b95_8 : SubRefuteNI b95_inputs 58254 4 1 :=
  prove_nodeNI true b95_inputs (lanes := b95_lanes_8)
    ball_nil (by decide +kernel)

def b95_lanes_9 : List (Nat × Nat) := []
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem b95_9 : SubRefuteNI b95_inputs 15032442894 4 1 :=
  prove_nodeNI true b95_inputs (lanes := b95_lanes_9)
    ball_nil (by decide +kernel)

def b95_lanes_10 : List (Nat × Nat) := []
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem b95_10 : SubRefuteNI b95_inputs 15032443776 4 1 :=
  prove_nodeNI true b95_inputs (lanes := b95_lanes_10)
    ball_nil (by decide +kernel)

def b95_lanes_11 : List (Nat × Nat) := []
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem b95_11 : SubRefuteNI b95_inputs 45771 5 1 :=
  prove_nodeNI true b95_inputs (lanes := b95_lanes_11)
    ball_nil (by decide +kernel)

def b95_lanes_12 : List (Nat × Nat) := []
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem b95_12 : SubRefuteNI b95_inputs 54093 5 1 :=
  prove_nodeNI true b95_inputs (lanes := b95_lanes_12)
    ball_nil (by decide +kernel)

def b95_lanes_13 : List (Nat × Nat) := []
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem b95_13 : SubRefuteNI b95_inputs 11811160779 5 1 :=
  prove_nodeNI true b95_inputs (lanes := b95_lanes_13)
    ball_nil (by decide +kernel)

def b95_lanes_14 : List (Nat × Nat) := []
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem b95_14 : SubRefuteNI b95_inputs 11811205131 5 1 :=
  prove_nodeNI true b95_inputs (lanes := b95_lanes_14)
    ball_nil (by decide +kernel)

def b95_lanes_15 : List (Nat × Nat) := []
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem b95_15 : SubRefuteNI b95_inputs 11811205824 5 1 :=
  prove_nodeNI true b95_inputs (lanes := b95_lanes_15)
    ball_nil (by decide +kernel)

def b95_lanes_16 : List (Nat × Nat) := []
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem b95_16 : SubRefuteNI b95_inputs 13958644557 5 1 :=
  prove_nodeNI true b95_inputs (lanes := b95_lanes_16)
    ball_nil (by decide +kernel)

def b95_lanes_17 : List (Nat × Nat) := []
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem b95_17 : SubRefuteNI b95_inputs 13958696973 5 1 :=
  prove_nodeNI true b95_inputs (lanes := b95_lanes_17)
    ball_nil (by decide +kernel)

def b95_lanes_18 : List (Nat × Nat) := []
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem b95_18 : SubRefuteNI b95_inputs 13958697792 5 1 :=
  prove_nodeNI true b95_inputs (lanes := b95_lanes_18)
    ball_nil (by decide +kernel)

def b95_lanes_19 : List (Nat × Nat) := []
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem b95_19 : SubRefuteNI b95_inputs 15032386446 5 1 :=
  prove_nodeNI true b95_inputs (lanes := b95_lanes_19)
    ball_nil (by decide +kernel)

def b95_lanes_20 : List (Nat × Nat) := [(58254,5),(15032442894,5),(15032443776,5),(15032386446,6)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem b95_20 : SubRefuteNI b95_inputs 15032443790 6 1 :=
  prove_nodeNI true b95_inputs (lanes := b95_lanes_20)
    (ball_cons b95_8 (ball_cons b95_9 (ball_cons b95_10 (ball_cons b95_19 ball_nil)))) (by decide +kernel)

def b95_lanes_21 : List (Nat × Nat) := [(11811205824,6),(11811205131,6),(11811160779,6),(45771,6)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem b95_21 : SubRefuteNI b95_inputs 11811205835 7 1 :=
  prove_nodeNI true b95_inputs (lanes := b95_lanes_21)
    (ball_cons b95_15 (ball_cons b95_14 (ball_cons b95_13 (ball_cons b95_11 ball_nil)))) (by decide +kernel)

def b95_lanes_22 : List (Nat × Nat) := [(13958697792,6),(13958696973,6),(13958644557,6),(54093,6)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem b95_22 : SubRefuteNI b95_inputs 13958697805 7 1 :=
  prove_nodeNI true b95_inputs (lanes := b95_lanes_22)
    (ball_cons b95_18 (ball_cons b95_17 (ball_cons b95_16 (ball_cons b95_12 ball_nil)))) (by decide +kernel)

def b95_main_lanes : List (Nat × Nat) := [(45760,4),(9663677001,4),(9663713856,4),(13958696960,4),(975,5),(16106127375,5),(58254,5),(15032442894,5),(15032443776,5),(45771,6),(54093,6),(11811160779,6),(11811205131,6),(11811205824,6),(13958644557,6),(13958696973,6),(13958697792,6),(15032386446,6),(15032443790,7),(11811205835,8),(13958697805,8)]
theorem b95_main_lanes_checked : ∀ p ∈ b95_main_lanes,
    SubRefuteNI b95_inputs p.1 (p.2 - 1) 1 :=
  (ball_cons b95_0 (ball_cons b95_1 (ball_cons b95_2 (ball_cons b95_3 (ball_cons b95_5 (ball_cons b95_7 (ball_cons b95_8 (ball_cons b95_9 (ball_cons b95_10 (ball_cons b95_11 (ball_cons b95_12 (ball_cons b95_13 (ball_cons b95_14 (ball_cons b95_15 (ball_cons b95_16 (ball_cons b95_17 (ball_cons b95_18 (ball_cons b95_19 (ball_cons b95_20 (ball_cons b95_21 (ball_cons b95_22 ball_nil)))))))))))))))))))))

end PEqualNP.Research.Budget95

-- Source: Budget95ChunksBase.lean

namespace PEqualNP.Research.Budget95Chunks
open PEqualNP.Outside.V_meta_125422__k13_aux
open PEqualNP.Research.NotBudgetCompute
open PEqualNP.Research.NotBudgetSoundness

def inputs : List Nat := [63, 4032, 258048, 16515072, 1056964608, 67645734912, 1090785345, 2181570690, 4363141380, 8726282760, 17452565520, 34905131040]
def cell : Nat := 16106189775
def target : Nat := TARGET_FULL &&& cell
def ngoal : Nat := cell ^^^ target
def gateCount : Nat := 9
def notBudget : Nat := 1
def lanes : List (Nat × Nat) := [(45760,4),(9663677001,4),(9663713856,4),(13958696960,4),(975,5),(16106127375,5),(58254,5),(15032442894,5),(15032443776,5),(45771,6),(54093,6),(11811160779,6),(11811205131,6),(11811205824,6),(13958644557,6),(13958696973,6),(13958697792,6),(15032386446,6),(15032443790,7),(11811205835,8),(13958697805,8)]
def m60 : Nat := 2 ^ (mkPairs cell target (List.range NM)).length - 1
def guard : Nat := packedGuard lanes.length
def notGoal (s : Nat × St) : Bool := !isGoalW target s.2.ws
def refuted (k : Nat) (s : Nat × St) : Bool :=
  !noptN true cell target ngoal m60 guard k s.1 s.2.ls s.2.pz s.2.ws

def allRootStates : List (Nat × St) :=
  (rootsNI inputs cell target gateCount lanes).map (fun s => (notBudget, s))

def statesR : List (Nat × St) := allRootStates

def statesR_5 : List (Nat × St) :=
  ((statesR.drop 5).take 1).flatMap
    (fun s => kidsN true cell m60 guard 8 s.1 s.2)

def statesR_7 : List (Nat × St) :=
  ((statesR.drop 7).take 1).flatMap
    (fun s => kidsN true cell m60 guard 8 s.1 s.2)

def statesR_10 : List (Nat × St) :=
  ((statesR.drop 10).take 1).flatMap
    (fun s => kidsN true cell m60 guard 8 s.1 s.2)

def statesR_12 : List (Nat × St) :=
  ((statesR.drop 12).take 1).flatMap
    (fun s => kidsN true cell m60 guard 8 s.1 s.2)

def statesR_24 : List (Nat × St) :=
  ((statesR.drop 24).take 1).flatMap
    (fun s => kidsN true cell m60 guard 8 s.1 s.2)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem profile_root_wires :
    statesR.map (fun s => s.2.ws.map W.tt) = [[15, 960, 61440, 1073745985, 2147491970, 4294983940], [15, 960, 16106127360, 1073745985, 2147491970, 4294983940], [15, 61440, 16106127360, 1073745985, 2147491970, 4294983940], [960, 61440, 16106127360, 1073745985, 2147491970, 4294983940], [15, 960, 61440, 16106127360, 1073745985, 2147491970, 4294983940], [15, 960, 61440, 1073745985, 2147491970, 8589967880], [15, 960, 16106127360, 1073745985, 2147491970, 8589967880], [15, 61440, 16106127360, 1073745985, 2147491970, 8589967880], [960, 61440, 16106127360, 1073745985, 2147491970, 8589967880], [15, 960, 61440, 16106127360, 1073745985, 2147491970, 8589967880], [15, 960, 61440, 1073745985, 4294983940, 8589967880], [15, 960, 16106127360, 1073745985, 4294983940, 8589967880], [15, 61440, 16106127360, 1073745985, 4294983940, 8589967880], [960, 61440, 16106127360, 1073745985, 4294983940, 8589967880], [15, 960, 61440, 16106127360, 1073745985, 4294983940, 8589967880], [15, 960, 61440, 2147491970, 4294983940, 8589967880], [15, 960, 16106127360, 2147491970, 4294983940, 8589967880], [15, 61440, 16106127360, 2147491970, 4294983940, 8589967880], [960, 61440, 16106127360, 2147491970, 4294983940, 8589967880], [15, 960, 61440, 16106127360, 2147491970, 4294983940, 8589967880], [15, 960, 61440, 1073745985, 2147491970, 4294983940, 8589967880], [15, 960, 16106127360, 1073745985, 2147491970, 4294983940, 8589967880], [15, 61440, 16106127360, 1073745985, 2147491970, 4294983940, 8589967880], [960, 61440, 16106127360, 1073745985, 2147491970, 4294983940, 8589967880], [15, 960, 61440, 16106127360, 1073745985, 2147491970, 4294983940, 8589967880]] := by decide +kernel

end PEqualNP.Research.Budget95Chunks

-- Source: Budget95ChunksSliceR_0_2.lean

namespace PEqualNP.Research.Budget95Chunks
open PEqualNP.Outside.V_meta_125422__k13_aux
open PEqualNP.Research.NotBudgetCompute
open PEqualNP.Research.NotBudgetSoundness

-- Native scheduling estimate: 554 calls, 11765 candidates.
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem sliceR_0_2 :
    ((statesR.drop 0).take 2).all (refuted 9) = true := by
  decide +kernel

end PEqualNP.Research.Budget95Chunks

-- Source: Budget95ChunksSliceR_2_2.lean

namespace PEqualNP.Research.Budget95Chunks
open PEqualNP.Outside.V_meta_125422__k13_aux
open PEqualNP.Research.NotBudgetCompute
open PEqualNP.Research.NotBudgetSoundness

-- Native scheduling estimate: 735 calls, 15697 candidates.
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem sliceR_2_2 :
    ((statesR.drop 2).take 2).all (refuted 9) = true := by
  decide +kernel

end PEqualNP.Research.Budget95Chunks

-- Source: Budget95ChunksSliceR_4_1.lean

namespace PEqualNP.Research.Budget95Chunks
open PEqualNP.Outside.V_meta_125422__k13_aux
open PEqualNP.Research.NotBudgetCompute
open PEqualNP.Research.NotBudgetSoundness

-- Native scheduling estimate: 316 calls, 8456 candidates.
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem sliceR_4_1 :
    ((statesR.drop 4).take 1).all (refuted 9) = true := by
  decide +kernel

end PEqualNP.Research.Budget95Chunks

-- Source: Budget95ChunksSliceR_5_0_13.lean

namespace PEqualNP.Research.Budget95Chunks
open PEqualNP.Outside.V_meta_125422__k13_aux
open PEqualNP.Research.NotBudgetCompute
open PEqualNP.Research.NotBudgetSoundness

-- Native scheduling estimate: 740 calls, 13283 candidates.
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem sliceR_5_0_13 :
    ((statesR_5.drop 0).take 13).all (refuted 8) = true := by
  decide +kernel

end PEqualNP.Research.Budget95Chunks

-- Source: Budget95ChunksSliceR_5_13_21.lean

namespace PEqualNP.Research.Budget95Chunks
open PEqualNP.Outside.V_meta_125422__k13_aux
open PEqualNP.Research.NotBudgetCompute
open PEqualNP.Research.NotBudgetSoundness

-- Native scheduling estimate: 470 calls, 7576 candidates.
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem sliceR_5_13_21 :
    ((statesR_5.drop 13).take 21).all (refuted 8) = true := by
  decide +kernel

end PEqualNP.Research.Budget95Chunks

-- Source: Budget95ChunksMergeR_5.lean

namespace PEqualNP.Research.Budget95Chunks
open PEqualNP.Outside.V_meta_125422__k13_aux
open PEqualNP.Research.NotBudgetCompute
open PEqualNP.Research.NotBudgetSoundness

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem lengthR_5 : statesR_5.length = 34 := by decide +kernel

theorem allR_5 : statesR_5.all (refuted 8) = true := by
  have tail_34 : (statesR_5.drop 34).all (refuted 8) = true :=
    all_drop_of_length_le statesR_5 (refuted 8) 34 (Nat.le_of_eq lengthR_5)
  have tail_13 : (statesR_5.drop 13).all (refuted 8) = true :=
    all_drop_take_merge statesR_5 (refuted 8) 13 21 sliceR_5_13_21 tail_34
  have tail_0 : (statesR_5.drop 0).all (refuted 8) = true :=
    all_drop_take_merge statesR_5 (refuted 8) 0 13 sliceR_5_0_13 tail_13
  simpa only [List.drop_zero] using tail_0

end PEqualNP.Research.Budget95Chunks

-- Source: Budget95ChunksLiftR_5.lean

namespace PEqualNP.Research.Budget95Chunks
open PEqualNP.Outside.V_meta_125422__k13_aux
open PEqualNP.Research.NotBudgetCompute
open PEqualNP.Research.NotBudgetSoundness

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem nonGoalR_5 :
    ((statesR.drop 5).take 1).all notGoal = true := by decide +kernel

theorem liftR_5 : ((statesR.drop 5).take 1).all (refuted 9) = true := by
  exact expand_refuteN true cell target ngoal m60 guard 6
    ((statesR.drop 5).take 1) nonGoalR_5 allR_5

end PEqualNP.Research.Budget95Chunks

-- Source: Budget95ChunksSliceR_6_1.lean

namespace PEqualNP.Research.Budget95Chunks
open PEqualNP.Outside.V_meta_125422__k13_aux
open PEqualNP.Research.NotBudgetCompute
open PEqualNP.Research.NotBudgetSoundness

-- Native scheduling estimate: 579 calls, 13309 candidates.
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem sliceR_6_1 :
    ((statesR.drop 6).take 1).all (refuted 9) = true := by
  decide +kernel

end PEqualNP.Research.Budget95Chunks

-- Source: Budget95ChunksSliceR_7_0_25.lean

namespace PEqualNP.Research.Budget95Chunks
open PEqualNP.Outside.V_meta_125422__k13_aux
open PEqualNP.Research.NotBudgetCompute
open PEqualNP.Research.NotBudgetSoundness

-- Native scheduling estimate: 742 calls, 15197 candidates.
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem sliceR_7_0_25 :
    ((statesR_7.drop 0).take 25).all (refuted 8) = true := by
  decide +kernel

end PEqualNP.Research.Budget95Chunks

-- Source: Budget95ChunksSliceR_7_25_9.lean

namespace PEqualNP.Research.Budget95Chunks
open PEqualNP.Outside.V_meta_125422__k13_aux
open PEqualNP.Research.NotBudgetCompute
open PEqualNP.Research.NotBudgetSoundness

-- Native scheduling estimate: 58 calls, 1351 candidates.
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem sliceR_7_25_9 :
    ((statesR_7.drop 25).take 9).all (refuted 8) = true := by
  decide +kernel

end PEqualNP.Research.Budget95Chunks

-- Source: Budget95ChunksMergeR_7.lean

namespace PEqualNP.Research.Budget95Chunks
open PEqualNP.Outside.V_meta_125422__k13_aux
open PEqualNP.Research.NotBudgetCompute
open PEqualNP.Research.NotBudgetSoundness

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem lengthR_7 : statesR_7.length = 34 := by decide +kernel

theorem allR_7 : statesR_7.all (refuted 8) = true := by
  have tail_34 : (statesR_7.drop 34).all (refuted 8) = true :=
    all_drop_of_length_le statesR_7 (refuted 8) 34 (Nat.le_of_eq lengthR_7)
  have tail_25 : (statesR_7.drop 25).all (refuted 8) = true :=
    all_drop_take_merge statesR_7 (refuted 8) 25 9 sliceR_7_25_9 tail_34
  have tail_0 : (statesR_7.drop 0).all (refuted 8) = true :=
    all_drop_take_merge statesR_7 (refuted 8) 0 25 sliceR_7_0_25 tail_25
  simpa only [List.drop_zero] using tail_0

end PEqualNP.Research.Budget95Chunks

-- Source: Budget95ChunksLiftR_7.lean

namespace PEqualNP.Research.Budget95Chunks
open PEqualNP.Outside.V_meta_125422__k13_aux
open PEqualNP.Research.NotBudgetCompute
open PEqualNP.Research.NotBudgetSoundness

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem nonGoalR_7 :
    ((statesR.drop 7).take 1).all notGoal = true := by decide +kernel

theorem liftR_7 : ((statesR.drop 7).take 1).all (refuted 9) = true := by
  exact expand_refuteN true cell target ngoal m60 guard 6
    ((statesR.drop 7).take 1) nonGoalR_7 allR_7

end PEqualNP.Research.Budget95Chunks

-- Source: Budget95ChunksSliceR_8_1.lean

namespace PEqualNP.Research.Budget95Chunks
open PEqualNP.Outside.V_meta_125422__k13_aux
open PEqualNP.Research.NotBudgetCompute
open PEqualNP.Research.NotBudgetSoundness

-- Native scheduling estimate: 524 calls, 12180 candidates.
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem sliceR_8_1 :
    ((statesR.drop 8).take 1).all (refuted 9) = true := by
  decide +kernel

end PEqualNP.Research.Budget95Chunks

-- Source: Budget95ChunksSliceR_9_1.lean

namespace PEqualNP.Research.Budget95Chunks
open PEqualNP.Outside.V_meta_125422__k13_aux
open PEqualNP.Research.NotBudgetCompute
open PEqualNP.Research.NotBudgetSoundness

-- Native scheduling estimate: 729 calls, 18850 candidates.
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem sliceR_9_1 :
    ((statesR.drop 9).take 1).all (refuted 9) = true := by
  decide +kernel

end PEqualNP.Research.Budget95Chunks

-- Source: Budget95ChunksSliceR_10_0_20.lean

namespace PEqualNP.Research.Budget95Chunks
open PEqualNP.Outside.V_meta_125422__k13_aux
open PEqualNP.Research.NotBudgetCompute
open PEqualNP.Research.NotBudgetSoundness

-- Native scheduling estimate: 748 calls, 14008 candidates.
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem sliceR_10_0_20 :
    ((statesR_10.drop 0).take 20).all (refuted 8) = true := by
  decide +kernel

end PEqualNP.Research.Budget95Chunks

-- Source: Budget95ChunksSliceR_10_20_14.lean

namespace PEqualNP.Research.Budget95Chunks
open PEqualNP.Outside.V_meta_125422__k13_aux
open PEqualNP.Research.NotBudgetCompute
open PEqualNP.Research.NotBudgetSoundness

-- Native scheduling estimate: 161 calls, 2540 candidates.
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem sliceR_10_20_14 :
    ((statesR_10.drop 20).take 14).all (refuted 8) = true := by
  decide +kernel

end PEqualNP.Research.Budget95Chunks

-- Source: Budget95ChunksMergeR_10.lean

namespace PEqualNP.Research.Budget95Chunks
open PEqualNP.Outside.V_meta_125422__k13_aux
open PEqualNP.Research.NotBudgetCompute
open PEqualNP.Research.NotBudgetSoundness

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem lengthR_10 : statesR_10.length = 34 := by decide +kernel

theorem allR_10 : statesR_10.all (refuted 8) = true := by
  have tail_34 : (statesR_10.drop 34).all (refuted 8) = true :=
    all_drop_of_length_le statesR_10 (refuted 8) 34 (Nat.le_of_eq lengthR_10)
  have tail_20 : (statesR_10.drop 20).all (refuted 8) = true :=
    all_drop_take_merge statesR_10 (refuted 8) 20 14 sliceR_10_20_14 tail_34
  have tail_0 : (statesR_10.drop 0).all (refuted 8) = true :=
    all_drop_take_merge statesR_10 (refuted 8) 0 20 sliceR_10_0_20 tail_20
  simpa only [List.drop_zero] using tail_0

end PEqualNP.Research.Budget95Chunks

-- Source: Budget95ChunksLiftR_10.lean

namespace PEqualNP.Research.Budget95Chunks
open PEqualNP.Outside.V_meta_125422__k13_aux
open PEqualNP.Research.NotBudgetCompute
open PEqualNP.Research.NotBudgetSoundness

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem nonGoalR_10 :
    ((statesR.drop 10).take 1).all notGoal = true := by decide +kernel

theorem liftR_10 : ((statesR.drop 10).take 1).all (refuted 9) = true := by
  exact expand_refuteN true cell target ngoal m60 guard 6
    ((statesR.drop 10).take 1) nonGoalR_10 allR_10

end PEqualNP.Research.Budget95Chunks

-- Source: Budget95ChunksSliceR_11_1.lean

namespace PEqualNP.Research.Budget95Chunks
open PEqualNP.Outside.V_meta_125422__k13_aux
open PEqualNP.Research.NotBudgetCompute
open PEqualNP.Research.NotBudgetSoundness

-- Native scheduling estimate: 581 calls, 13357 candidates.
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem sliceR_11_1 :
    ((statesR.drop 11).take 1).all (refuted 9) = true := by
  decide +kernel

end PEqualNP.Research.Budget95Chunks

-- Source: Budget95ChunksSliceR_12_0_13.lean

namespace PEqualNP.Research.Budget95Chunks
open PEqualNP.Outside.V_meta_125422__k13_aux
open PEqualNP.Research.NotBudgetCompute
open PEqualNP.Research.NotBudgetSoundness

-- Native scheduling estimate: 597 calls, 11696 candidates.
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem sliceR_12_0_13 :
    ((statesR_12.drop 0).take 13).all (refuted 8) = true := by
  decide +kernel

end PEqualNP.Research.Budget95Chunks

-- Source: Budget95ChunksSliceR_12_13_21.lean

namespace PEqualNP.Research.Budget95Chunks
open PEqualNP.Outside.V_meta_125422__k13_aux
open PEqualNP.Research.NotBudgetCompute
open PEqualNP.Research.NotBudgetSoundness

-- Native scheduling estimate: 461 calls, 9088 candidates.
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem sliceR_12_13_21 :
    ((statesR_12.drop 13).take 21).all (refuted 8) = true := by
  decide +kernel

end PEqualNP.Research.Budget95Chunks

-- Source: Budget95ChunksMergeR_12.lean

namespace PEqualNP.Research.Budget95Chunks
open PEqualNP.Outside.V_meta_125422__k13_aux
open PEqualNP.Research.NotBudgetCompute
open PEqualNP.Research.NotBudgetSoundness

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem lengthR_12 : statesR_12.length = 34 := by decide +kernel

theorem allR_12 : statesR_12.all (refuted 8) = true := by
  have tail_34 : (statesR_12.drop 34).all (refuted 8) = true :=
    all_drop_of_length_le statesR_12 (refuted 8) 34 (Nat.le_of_eq lengthR_12)
  have tail_13 : (statesR_12.drop 13).all (refuted 8) = true :=
    all_drop_take_merge statesR_12 (refuted 8) 13 21 sliceR_12_13_21 tail_34
  have tail_0 : (statesR_12.drop 0).all (refuted 8) = true :=
    all_drop_take_merge statesR_12 (refuted 8) 0 13 sliceR_12_0_13 tail_13
  simpa only [List.drop_zero] using tail_0

end PEqualNP.Research.Budget95Chunks

-- Source: Budget95ChunksLiftR_12.lean

namespace PEqualNP.Research.Budget95Chunks
open PEqualNP.Outside.V_meta_125422__k13_aux
open PEqualNP.Research.NotBudgetCompute
open PEqualNP.Research.NotBudgetSoundness

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem nonGoalR_12 :
    ((statesR.drop 12).take 1).all notGoal = true := by decide +kernel

theorem liftR_12 : ((statesR.drop 12).take 1).all (refuted 9) = true := by
  exact expand_refuteN true cell target ngoal m60 guard 6
    ((statesR.drop 12).take 1) nonGoalR_12 allR_12

end PEqualNP.Research.Budget95Chunks

-- Source: Budget95ChunksSliceR_13_1.lean

namespace PEqualNP.Research.Budget95Chunks
open PEqualNP.Outside.V_meta_125422__k13_aux
open PEqualNP.Research.NotBudgetCompute
open PEqualNP.Research.NotBudgetSoundness

-- Native scheduling estimate: 524 calls, 12132 candidates.
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem sliceR_13_1 :
    ((statesR.drop 13).take 1).all (refuted 9) = true := by
  decide +kernel

end PEqualNP.Research.Budget95Chunks

-- Source: Budget95ChunksSliceR_14_1.lean

namespace PEqualNP.Research.Budget95Chunks
open PEqualNP.Outside.V_meta_125422__k13_aux
open PEqualNP.Research.NotBudgetCompute
open PEqualNP.Research.NotBudgetSoundness

-- Native scheduling estimate: 730 calls, 18850 candidates.
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem sliceR_14_1 :
    ((statesR.drop 14).take 1).all (refuted 9) = true := by
  decide +kernel

end PEqualNP.Research.Budget95Chunks

-- Source: Budget95ChunksSliceR_15_1.lean

namespace PEqualNP.Research.Budget95Chunks
open PEqualNP.Outside.V_meta_125422__k13_aux
open PEqualNP.Research.NotBudgetCompute
open PEqualNP.Research.NotBudgetSoundness

-- Native scheduling estimate: 384 calls, 7797 candidates.
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem sliceR_15_1 :
    ((statesR.drop 15).take 1).all (refuted 9) = true := by
  decide +kernel

end PEqualNP.Research.Budget95Chunks

-- Source: Budget95ChunksSliceR_16_1.lean

namespace PEqualNP.Research.Budget95Chunks
open PEqualNP.Outside.V_meta_125422__k13_aux
open PEqualNP.Research.NotBudgetCompute
open PEqualNP.Research.NotBudgetSoundness

-- Native scheduling estimate: 571 calls, 11550 candidates.
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem sliceR_16_1 :
    ((statesR.drop 16).take 1).all (refuted 9) = true := by
  decide +kernel

end PEqualNP.Research.Budget95Chunks

-- Source: Budget95ChunksSliceR_17_2.lean

namespace PEqualNP.Research.Budget95Chunks
open PEqualNP.Outside.V_meta_125422__k13_aux
open PEqualNP.Research.NotBudgetCompute
open PEqualNP.Research.NotBudgetSoundness

-- Native scheduling estimate: 577 calls, 13598 candidates.
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem sliceR_17_2 :
    ((statesR.drop 17).take 2).all (refuted 9) = true := by
  decide +kernel

end PEqualNP.Research.Budget95Chunks

-- Source: Budget95ChunksSliceR_19_2.lean

namespace PEqualNP.Research.Budget95Chunks
open PEqualNP.Outside.V_meta_125422__k13_aux
open PEqualNP.Research.NotBudgetCompute
open PEqualNP.Research.NotBudgetSoundness

-- Native scheduling estimate: 663 calls, 18291 candidates.
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem sliceR_19_2 :
    ((statesR.drop 19).take 2).all (refuted 9) = true := by
  decide +kernel

end PEqualNP.Research.Budget95Chunks

-- Source: Budget95ChunksSliceR_21_1.lean

namespace PEqualNP.Research.Budget95Chunks
open PEqualNP.Outside.V_meta_125422__k13_aux
open PEqualNP.Research.NotBudgetCompute
open PEqualNP.Research.NotBudgetSoundness

-- Native scheduling estimate: 499 calls, 13876 candidates.
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem sliceR_21_1 :
    ((statesR.drop 21).take 1).all (refuted 9) = true := by
  decide +kernel

end PEqualNP.Research.Budget95Chunks

-- Source: Budget95ChunksSliceR_22_2.lean

namespace PEqualNP.Research.Budget95Chunks
open PEqualNP.Outside.V_meta_125422__k13_aux
open PEqualNP.Research.NotBudgetCompute
open PEqualNP.Research.NotBudgetSoundness

-- Native scheduling estimate: 672 calls, 19671 candidates.
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem sliceR_22_2 :
    ((statesR.drop 22).take 2).all (refuted 9) = true := by
  decide +kernel

end PEqualNP.Research.Budget95Chunks

-- Source: Budget95ChunksSliceR_24_0_18.lean

namespace PEqualNP.Research.Budget95Chunks
open PEqualNP.Outside.V_meta_125422__k13_aux
open PEqualNP.Research.NotBudgetCompute
open PEqualNP.Research.NotBudgetSoundness

-- Native scheduling estimate: 746 calls, 26153 candidates.
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem sliceR_24_0_18 :
    ((statesR_24.drop 0).take 18).all (refuted 8) = true := by
  decide +kernel

end PEqualNP.Research.Budget95Chunks

-- Source: Budget95ChunksSliceR_24_18_11.lean

namespace PEqualNP.Research.Budget95Chunks
open PEqualNP.Outside.V_meta_125422__k13_aux
open PEqualNP.Research.NotBudgetCompute
open PEqualNP.Research.NotBudgetSoundness

-- Native scheduling estimate: 601 calls, 21680 candidates.
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem sliceR_24_18_11 :
    ((statesR_24.drop 18).take 11).all (refuted 8) = true := by
  decide +kernel

end PEqualNP.Research.Budget95Chunks

-- Source: Budget95ChunksSliceR_24_29_17.lean

namespace PEqualNP.Research.Budget95Chunks
open PEqualNP.Outside.V_meta_125422__k13_aux
open PEqualNP.Research.NotBudgetCompute
open PEqualNP.Research.NotBudgetSoundness

-- Native scheduling estimate: 703 calls, 24163 candidates.
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem sliceR_24_29_17 :
    ((statesR_24.drop 29).take 17).all (refuted 8) = true := by
  decide +kernel

end PEqualNP.Research.Budget95Chunks

-- Source: Budget95ChunksSliceR_24_46_26.lean

namespace PEqualNP.Research.Budget95Chunks
open PEqualNP.Outside.V_meta_125422__k13_aux
open PEqualNP.Research.NotBudgetCompute
open PEqualNP.Research.NotBudgetSoundness

-- Native scheduling estimate: 363 calls, 12971 candidates.
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem sliceR_24_46_26 :
    ((statesR_24.drop 46).take 26).all (refuted 8) = true := by
  decide +kernel

end PEqualNP.Research.Budget95Chunks

-- Source: Budget95ChunksMergeR_24.lean

namespace PEqualNP.Research.Budget95Chunks
open PEqualNP.Outside.V_meta_125422__k13_aux
open PEqualNP.Research.NotBudgetCompute
open PEqualNP.Research.NotBudgetSoundness

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem lengthR_24 : statesR_24.length = 72 := by decide +kernel

theorem allR_24 : statesR_24.all (refuted 8) = true := by
  have tail_72 : (statesR_24.drop 72).all (refuted 8) = true :=
    all_drop_of_length_le statesR_24 (refuted 8) 72 (Nat.le_of_eq lengthR_24)
  have tail_46 : (statesR_24.drop 46).all (refuted 8) = true :=
    all_drop_take_merge statesR_24 (refuted 8) 46 26 sliceR_24_46_26 tail_72
  have tail_29 : (statesR_24.drop 29).all (refuted 8) = true :=
    all_drop_take_merge statesR_24 (refuted 8) 29 17 sliceR_24_29_17 tail_46
  have tail_18 : (statesR_24.drop 18).all (refuted 8) = true :=
    all_drop_take_merge statesR_24 (refuted 8) 18 11 sliceR_24_18_11 tail_29
  have tail_0 : (statesR_24.drop 0).all (refuted 8) = true :=
    all_drop_take_merge statesR_24 (refuted 8) 0 18 sliceR_24_0_18 tail_18
  simpa only [List.drop_zero] using tail_0

end PEqualNP.Research.Budget95Chunks

-- Source: Budget95ChunksLiftR_24.lean

namespace PEqualNP.Research.Budget95Chunks
open PEqualNP.Outside.V_meta_125422__k13_aux
open PEqualNP.Research.NotBudgetCompute
open PEqualNP.Research.NotBudgetSoundness

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem nonGoalR_24 :
    ((statesR.drop 24).take 1).all notGoal = true := by decide +kernel

theorem liftR_24 : ((statesR.drop 24).take 1).all (refuted 9) = true := by
  exact expand_refuteN true cell target ngoal m60 guard 6
    ((statesR.drop 24).take 1) nonGoalR_24 allR_24

end PEqualNP.Research.Budget95Chunks

-- Source: Budget95ChunksMergeR.lean

namespace PEqualNP.Research.Budget95Chunks
open PEqualNP.Outside.V_meta_125422__k13_aux
open PEqualNP.Research.NotBudgetCompute
open PEqualNP.Research.NotBudgetSoundness

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem lengthR : statesR.length = 25 := by decide +kernel

theorem allR : statesR.all (refuted 9) = true := by
  have tail_25 : (statesR.drop 25).all (refuted 9) = true :=
    all_drop_of_length_le statesR (refuted 9) 25 (Nat.le_of_eq lengthR)
  have tail_24 : (statesR.drop 24).all (refuted 9) = true :=
    all_drop_take_merge statesR (refuted 9) 24 1 liftR_24 tail_25
  have tail_22 : (statesR.drop 22).all (refuted 9) = true :=
    all_drop_take_merge statesR (refuted 9) 22 2 sliceR_22_2 tail_24
  have tail_21 : (statesR.drop 21).all (refuted 9) = true :=
    all_drop_take_merge statesR (refuted 9) 21 1 sliceR_21_1 tail_22
  have tail_19 : (statesR.drop 19).all (refuted 9) = true :=
    all_drop_take_merge statesR (refuted 9) 19 2 sliceR_19_2 tail_21
  have tail_17 : (statesR.drop 17).all (refuted 9) = true :=
    all_drop_take_merge statesR (refuted 9) 17 2 sliceR_17_2 tail_19
  have tail_16 : (statesR.drop 16).all (refuted 9) = true :=
    all_drop_take_merge statesR (refuted 9) 16 1 sliceR_16_1 tail_17
  have tail_15 : (statesR.drop 15).all (refuted 9) = true :=
    all_drop_take_merge statesR (refuted 9) 15 1 sliceR_15_1 tail_16
  have tail_14 : (statesR.drop 14).all (refuted 9) = true :=
    all_drop_take_merge statesR (refuted 9) 14 1 sliceR_14_1 tail_15
  have tail_13 : (statesR.drop 13).all (refuted 9) = true :=
    all_drop_take_merge statesR (refuted 9) 13 1 sliceR_13_1 tail_14
  have tail_12 : (statesR.drop 12).all (refuted 9) = true :=
    all_drop_take_merge statesR (refuted 9) 12 1 liftR_12 tail_13
  have tail_11 : (statesR.drop 11).all (refuted 9) = true :=
    all_drop_take_merge statesR (refuted 9) 11 1 sliceR_11_1 tail_12
  have tail_10 : (statesR.drop 10).all (refuted 9) = true :=
    all_drop_take_merge statesR (refuted 9) 10 1 liftR_10 tail_11
  have tail_9 : (statesR.drop 9).all (refuted 9) = true :=
    all_drop_take_merge statesR (refuted 9) 9 1 sliceR_9_1 tail_10
  have tail_8 : (statesR.drop 8).all (refuted 9) = true :=
    all_drop_take_merge statesR (refuted 9) 8 1 sliceR_8_1 tail_9
  have tail_7 : (statesR.drop 7).all (refuted 9) = true :=
    all_drop_take_merge statesR (refuted 9) 7 1 liftR_7 tail_8
  have tail_6 : (statesR.drop 6).all (refuted 9) = true :=
    all_drop_take_merge statesR (refuted 9) 6 1 sliceR_6_1 tail_7
  have tail_5 : (statesR.drop 5).all (refuted 9) = true :=
    all_drop_take_merge statesR (refuted 9) 5 1 liftR_5 tail_6
  have tail_4 : (statesR.drop 4).all (refuted 9) = true :=
    all_drop_take_merge statesR (refuted 9) 4 1 sliceR_4_1 tail_5
  have tail_2 : (statesR.drop 2).all (refuted 9) = true :=
    all_drop_take_merge statesR (refuted 9) 2 2 sliceR_2_2 tail_4
  have tail_0 : (statesR.drop 0).all (refuted 9) = true :=
    all_drop_take_merge statesR (refuted 9) 0 2 sliceR_0_2 tail_2
  simpa only [List.drop_zero] using tail_0

end PEqualNP.Research.Budget95Chunks

-- Source: Budget95ChunksAll.lean

namespace PEqualNP.Research.Budget95Chunks
open PEqualNP.Outside.V_meta_125422__k13_aux
open PEqualNP.Research.NotBudgetCompute
open PEqualNP.Research.NotBudgetSoundness

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem nodeParameters :
    checkNodeI inputs cell target ngoal m60 guard (packedBInit gateCount lanes)
      gateCount lanes (mkInpwI inputs cell target lanes) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem refutedNode : runNodeNI true inputs cell gateCount notBudget lanes = true := by
  have hr : statesR.all (refuted gateCount) = true := by
    simpa only [gateCount] using allR
  have hc := nodeParameters
  dsimp only [statesR, allRootStates, refuted, target, ngoal, m60, guard] at hr hc
  have hf : refuted gateCount = (fun s : Nat × St =>
      !noptN true cell (TARGET_FULL &&& cell) (cell ^^^ (TARGET_FULL &&& cell))
        (2 ^ (mkPairs cell (TARGET_FULL &&& cell) (List.range NM)).length - 1)
        (packedGuard lanes.length) gateCount s.1 s.2.ls s.2.pz s.2.ws) := by
    funext s
    simp only [refuted, target, ngoal, m60, guard]
  rw [hf] at hr
  rw [runNodeNI_eq_tagged]
  simp only [Bool.and_eq_true]
  exact ⟨hc, hr⟩

theorem lowerBound
    (hL : ∀ p ∈ lanes, SubRefuteNI inputs p.1 (p.2 - 1) notBudget) :
    SubRefuteNI inputs cell gateCount notBudget :=
  prove_nodeNI true inputs hL refutedNode

end PEqualNP.Research.Budget95Chunks

-- Source: EnvBudget95Case.lean

namespace PEqualNP.Research.Budget95
open PEqualNP.Outside.V_meta_125422__k13_aux
open PEqualNP.Research.NotBudgetSoundness
open PEqualNP.Research.InputPermutation

theorem b95_main : SubRefuteNI b95_inputs 16106189775 9 1 :=
  PEqualNP.Research.Budget95Chunks.lowerBound b95_main_lanes_checked

def b95_rowSwap : List (Nat × Nat) :=
  [(18,30),(19,31),(20,32),(21,33),(22,34),(23,35)]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem b95_mirror : SubRefuteNI b95_inputs 3994575 9 1 :=
  transportNI b95_rowSwap (I := b95_inputs) (J := b95_inputs)
    (M := 3994575) (M' := 16106189775)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) b95_main

end PEqualNP.Research.Budget95
