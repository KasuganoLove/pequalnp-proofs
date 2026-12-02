import BudgetInputExpand
import BudgetInputNode

-- Source: Root4055MainBase.lean

namespace PEqualNP.Research.Root4055Main
open PEqualNP.Outside.V_meta_125422__k13_aux
open PEqualNP.Research.NotBudgetCompute
open PEqualNP.Research.NotBudgetSoundness

def inputs : List Nat := [63, 4032, 258048, 1056964608, 1090785345, 2181570690, 4363141380, 8726282760, 17452565520]
def cell : Nat := 33814345695
def target : Nat := TARGET_FULL &&& cell
def ngoal : Nat := cell ^^^ target
def gateCount : Nat := 12
def notBudget : Nat := 1
def lanes : List (Nat × Nat) := [(6442451334,5),(6543114246,5),(10737418890,5),(10905190410,5),(15036055566,5),(15036056448,5),(15270936576,5),(11995755200,7),(20401173715,7),(3993615,8),(119275975,8),(119304199,8),(187478027,8),(255591360,8),(255651840,8),(7633662400,9),(24696157655,9),(33294251999,11),(494262109,12)]
def m60 : Nat := 2 ^ (mkPairs cell target (List.range NM)).length - 1
def guard : Nat := packedGuard lanes.length
def notGoal (s : Nat × St) : Bool := !isGoalW target s.2.ws
def refuted (k : Nat) (s : Nat × St) : Bool :=
  !noptN true cell target ngoal m60 guard k s.1 s.2.ls s.2.pz s.2.ws

def allRootStates : List (Nat × St) :=
  (rootsNI inputs cell target gateCount lanes).map (fun s => (notBudget, s))

def statesR : List (Nat × St) := allRootStates

def statesR_0 : List (Nat × St) :=
  ((statesR.drop 0).take 1).flatMap
    (fun s => kidsN true cell m60 guard 11 s.1 s.2)

def statesR_0_1 : List (Nat × St) :=
  ((statesR_0.drop 1).take 1).flatMap
    (fun s => kidsN true cell m60 guard 10 s.1 s.2)

def statesR_0_2 : List (Nat × St) :=
  ((statesR_0.drop 2).take 1).flatMap
    (fun s => kidsN true cell m60 guard 10 s.1 s.2)

def statesR_0_3 : List (Nat × St) :=
  ((statesR_0.drop 3).take 1).flatMap
    (fun s => kidsN true cell m60 guard 10 s.1 s.2)

def statesR_0_5 : List (Nat × St) :=
  ((statesR_0.drop 5).take 1).flatMap
    (fun s => kidsN true cell m60 guard 10 s.1 s.2)

def statesR_0_6 : List (Nat × St) :=
  ((statesR_0.drop 6).take 1).flatMap
    (fun s => kidsN true cell m60 guard 10 s.1 s.2)

def statesR_0_7 : List (Nat × St) :=
  ((statesR_0.drop 7).take 1).flatMap
    (fun s => kidsN true cell m60 guard 10 s.1 s.2)

def statesR_0_13 : List (Nat × St) :=
  ((statesR_0.drop 13).take 1).flatMap
    (fun s => kidsN true cell m60 guard 10 s.1 s.2)

def statesR_0_15 : List (Nat × St) :=
  ((statesR_0.drop 15).take 1).flatMap
    (fun s => kidsN true cell m60 guard 10 s.1 s.2)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem profile_root_wires :
    statesR.map (fun s => s.2.ws.map W.tt) = [[31, 1984, 126976, 520093696, 1090785345, 4363141380, 8726282760, 17452565520]] := by decide +kernel

end PEqualNP.Research.Root4055Main

-- Source: Root4055MainSliceR_0_0_1.lean

namespace PEqualNP.Research.Root4055Main
open PEqualNP.Outside.V_meta_125422__k13_aux
open PEqualNP.Research.NotBudgetCompute
open PEqualNP.Research.NotBudgetSoundness

-- Native scheduling estimate: 255 calls, 8257 candidates.
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem sliceR_0_0_1 :
    ((statesR_0.drop 0).take 1).all (refuted 11) = true := by
  decide +kernel

end PEqualNP.Research.Root4055Main

-- Source: Root4055MainSliceR_0_1_0_3.lean

namespace PEqualNP.Research.Root4055Main
open PEqualNP.Outside.V_meta_125422__k13_aux
open PEqualNP.Research.NotBudgetCompute
open PEqualNP.Research.NotBudgetSoundness

-- Native scheduling estimate: 675 calls, 13077 candidates.
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem sliceR_0_1_0_3 :
    ((statesR_0_1.drop 0).take 3).all (refuted 10) = true := by
  decide +kernel

end PEqualNP.Research.Root4055Main

-- Source: Root4055MainSliceR_0_1_3_2.lean

namespace PEqualNP.Research.Root4055Main
open PEqualNP.Outside.V_meta_125422__k13_aux
open PEqualNP.Research.NotBudgetCompute
open PEqualNP.Research.NotBudgetSoundness

-- Native scheduling estimate: 518 calls, 10727 candidates.
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem sliceR_0_1_3_2 :
    ((statesR_0_1.drop 3).take 2).all (refuted 10) = true := by
  decide +kernel

end PEqualNP.Research.Root4055Main

-- Source: Root4055MainSliceR_0_1_5_6.lean

namespace PEqualNP.Research.Root4055Main
open PEqualNP.Outside.V_meta_125422__k13_aux
open PEqualNP.Research.NotBudgetCompute
open PEqualNP.Research.NotBudgetSoundness

-- Native scheduling estimate: 679 calls, 14880 candidates.
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem sliceR_0_1_5_6 :
    ((statesR_0_1.drop 5).take 6).all (refuted 10) = true := by
  decide +kernel

end PEqualNP.Research.Root4055Main

-- Source: Root4055MainSliceR_0_1_11_13.lean

namespace PEqualNP.Research.Root4055Main
open PEqualNP.Outside.V_meta_125422__k13_aux
open PEqualNP.Research.NotBudgetCompute
open PEqualNP.Research.NotBudgetSoundness

-- Native scheduling estimate: 575 calls, 16252 candidates.
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem sliceR_0_1_11_13 :
    ((statesR_0_1.drop 11).take 13).all (refuted 10) = true := by
  decide +kernel

end PEqualNP.Research.Root4055Main

-- Source: Root4055MainMergeR_0_1.lean

namespace PEqualNP.Research.Root4055Main
open PEqualNP.Outside.V_meta_125422__k13_aux
open PEqualNP.Research.NotBudgetCompute
open PEqualNP.Research.NotBudgetSoundness

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem lengthR_0_1 : statesR_0_1.length = 24 := by decide +kernel

theorem allR_0_1 : statesR_0_1.all (refuted 10) = true := by
  have tail_24 : (statesR_0_1.drop 24).all (refuted 10) = true :=
    all_drop_of_length_le statesR_0_1 (refuted 10) 24 (Nat.le_of_eq lengthR_0_1)
  have tail_11 : (statesR_0_1.drop 11).all (refuted 10) = true :=
    all_drop_take_merge statesR_0_1 (refuted 10) 11 13 sliceR_0_1_11_13 tail_24
  have tail_5 : (statesR_0_1.drop 5).all (refuted 10) = true :=
    all_drop_take_merge statesR_0_1 (refuted 10) 5 6 sliceR_0_1_5_6 tail_11
  have tail_3 : (statesR_0_1.drop 3).all (refuted 10) = true :=
    all_drop_take_merge statesR_0_1 (refuted 10) 3 2 sliceR_0_1_3_2 tail_5
  have tail_0 : (statesR_0_1.drop 0).all (refuted 10) = true :=
    all_drop_take_merge statesR_0_1 (refuted 10) 0 3 sliceR_0_1_0_3 tail_3
  simpa only [List.drop_zero] using tail_0

end PEqualNP.Research.Root4055Main

-- Source: Root4055MainLiftR_0_1.lean

namespace PEqualNP.Research.Root4055Main
open PEqualNP.Outside.V_meta_125422__k13_aux
open PEqualNP.Research.NotBudgetCompute
open PEqualNP.Research.NotBudgetSoundness

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem nonGoalR_0_1 :
    ((statesR_0.drop 1).take 1).all notGoal = true := by decide +kernel

theorem liftR_0_1 : ((statesR_0.drop 1).take 1).all (refuted 11) = true := by
  exact expand_refuteN true cell target ngoal m60 guard 8
    ((statesR_0.drop 1).take 1) nonGoalR_0_1 allR_0_1

end PEqualNP.Research.Root4055Main

-- Source: Root4055MainSliceR_0_2_0_1.lean

namespace PEqualNP.Research.Root4055Main
open PEqualNP.Outside.V_meta_125422__k13_aux
open PEqualNP.Research.NotBudgetCompute
open PEqualNP.Research.NotBudgetSoundness

-- Native scheduling estimate: 363 calls, 10097 candidates.
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem sliceR_0_2_0_1 :
    ((statesR_0_2.drop 0).take 1).all (refuted 10) = true := by
  decide +kernel

end PEqualNP.Research.Root4055Main

-- Source: Root4055MainSliceR_0_2_1_1.lean

namespace PEqualNP.Research.Root4055Main
open PEqualNP.Outside.V_meta_125422__k13_aux
open PEqualNP.Research.NotBudgetCompute
open PEqualNP.Research.NotBudgetSoundness

-- Native scheduling estimate: 531 calls, 8813 candidates.
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem sliceR_0_2_1_1 :
    ((statesR_0_2.drop 1).take 1).all (refuted 10) = true := by
  decide +kernel

end PEqualNP.Research.Root4055Main

-- Source: Root4055MainSliceR_0_2_2_4.lean

namespace PEqualNP.Research.Root4055Main
open PEqualNP.Outside.V_meta_125422__k13_aux
open PEqualNP.Research.NotBudgetCompute
open PEqualNP.Research.NotBudgetSoundness

-- Native scheduling estimate: 730 calls, 20216 candidates.
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem sliceR_0_2_2_4 :
    ((statesR_0_2.drop 2).take 4).all (refuted 10) = true := by
  decide +kernel

end PEqualNP.Research.Root4055Main

-- Source: Root4055MainSliceR_0_2_6_6.lean

namespace PEqualNP.Research.Root4055Main
open PEqualNP.Outside.V_meta_125422__k13_aux
open PEqualNP.Research.NotBudgetCompute
open PEqualNP.Research.NotBudgetSoundness

-- Native scheduling estimate: 619 calls, 11866 candidates.
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem sliceR_0_2_6_6 :
    ((statesR_0_2.drop 6).take 6).all (refuted 10) = true := by
  decide +kernel

end PEqualNP.Research.Root4055Main

-- Source: Root4055MainSliceR_0_2_12_9.lean

namespace PEqualNP.Research.Root4055Main
open PEqualNP.Outside.V_meta_125422__k13_aux
open PEqualNP.Research.NotBudgetCompute
open PEqualNP.Research.NotBudgetSoundness

-- Native scheduling estimate: 736 calls, 15646 candidates.
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem sliceR_0_2_12_9 :
    ((statesR_0_2.drop 12).take 9).all (refuted 10) = true := by
  decide +kernel

end PEqualNP.Research.Root4055Main

-- Source: Root4055MainMergeR_0_2.lean

namespace PEqualNP.Research.Root4055Main
open PEqualNP.Outside.V_meta_125422__k13_aux
open PEqualNP.Research.NotBudgetCompute
open PEqualNP.Research.NotBudgetSoundness

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem lengthR_0_2 : statesR_0_2.length = 21 := by decide +kernel

theorem allR_0_2 : statesR_0_2.all (refuted 10) = true := by
  have tail_21 : (statesR_0_2.drop 21).all (refuted 10) = true :=
    all_drop_of_length_le statesR_0_2 (refuted 10) 21 (Nat.le_of_eq lengthR_0_2)
  have tail_12 : (statesR_0_2.drop 12).all (refuted 10) = true :=
    all_drop_take_merge statesR_0_2 (refuted 10) 12 9 sliceR_0_2_12_9 tail_21
  have tail_6 : (statesR_0_2.drop 6).all (refuted 10) = true :=
    all_drop_take_merge statesR_0_2 (refuted 10) 6 6 sliceR_0_2_6_6 tail_12
  have tail_2 : (statesR_0_2.drop 2).all (refuted 10) = true :=
    all_drop_take_merge statesR_0_2 (refuted 10) 2 4 sliceR_0_2_2_4 tail_6
  have tail_1 : (statesR_0_2.drop 1).all (refuted 10) = true :=
    all_drop_take_merge statesR_0_2 (refuted 10) 1 1 sliceR_0_2_1_1 tail_2
  have tail_0 : (statesR_0_2.drop 0).all (refuted 10) = true :=
    all_drop_take_merge statesR_0_2 (refuted 10) 0 1 sliceR_0_2_0_1 tail_1
  simpa only [List.drop_zero] using tail_0

end PEqualNP.Research.Root4055Main

-- Source: Root4055MainLiftR_0_2.lean

namespace PEqualNP.Research.Root4055Main
open PEqualNP.Outside.V_meta_125422__k13_aux
open PEqualNP.Research.NotBudgetCompute
open PEqualNP.Research.NotBudgetSoundness

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem nonGoalR_0_2 :
    ((statesR_0.drop 2).take 1).all notGoal = true := by decide +kernel

theorem liftR_0_2 : ((statesR_0.drop 2).take 1).all (refuted 11) = true := by
  exact expand_refuteN true cell target ngoal m60 guard 8
    ((statesR_0.drop 2).take 1) nonGoalR_0_2 allR_0_2

end PEqualNP.Research.Root4055Main

-- Source: Root4055MainSliceR_0_3_0_7.lean

namespace PEqualNP.Research.Root4055Main
open PEqualNP.Outside.V_meta_125422__k13_aux
open PEqualNP.Research.NotBudgetCompute
open PEqualNP.Research.NotBudgetSoundness

-- Native scheduling estimate: 649 calls, 18111 candidates.
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem sliceR_0_3_0_7 :
    ((statesR_0_3.drop 0).take 7).all (refuted 10) = true := by
  decide +kernel

end PEqualNP.Research.Root4055Main

-- Source: Root4055MainSliceR_0_3_7_10.lean

namespace PEqualNP.Research.Root4055Main
open PEqualNP.Outside.V_meta_125422__k13_aux
open PEqualNP.Research.NotBudgetCompute
open PEqualNP.Research.NotBudgetSoundness

-- Native scheduling estimate: 373 calls, 11032 candidates.
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem sliceR_0_3_7_10 :
    ((statesR_0_3.drop 7).take 10).all (refuted 10) = true := by
  decide +kernel

end PEqualNP.Research.Root4055Main

-- Source: Root4055MainMergeR_0_3.lean

namespace PEqualNP.Research.Root4055Main
open PEqualNP.Outside.V_meta_125422__k13_aux
open PEqualNP.Research.NotBudgetCompute
open PEqualNP.Research.NotBudgetSoundness

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem lengthR_0_3 : statesR_0_3.length = 17 := by decide +kernel

theorem allR_0_3 : statesR_0_3.all (refuted 10) = true := by
  have tail_17 : (statesR_0_3.drop 17).all (refuted 10) = true :=
    all_drop_of_length_le statesR_0_3 (refuted 10) 17 (Nat.le_of_eq lengthR_0_3)
  have tail_7 : (statesR_0_3.drop 7).all (refuted 10) = true :=
    all_drop_take_merge statesR_0_3 (refuted 10) 7 10 sliceR_0_3_7_10 tail_17
  have tail_0 : (statesR_0_3.drop 0).all (refuted 10) = true :=
    all_drop_take_merge statesR_0_3 (refuted 10) 0 7 sliceR_0_3_0_7 tail_7
  simpa only [List.drop_zero] using tail_0

end PEqualNP.Research.Root4055Main

-- Source: Root4055MainLiftR_0_3.lean

namespace PEqualNP.Research.Root4055Main
open PEqualNP.Outside.V_meta_125422__k13_aux
open PEqualNP.Research.NotBudgetCompute
open PEqualNP.Research.NotBudgetSoundness

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem nonGoalR_0_3 :
    ((statesR_0.drop 3).take 1).all notGoal = true := by decide +kernel

theorem liftR_0_3 : ((statesR_0.drop 3).take 1).all (refuted 11) = true := by
  exact expand_refuteN true cell target ngoal m60 guard 8
    ((statesR_0.drop 3).take 1) nonGoalR_0_3 allR_0_3

end PEqualNP.Research.Root4055Main

-- Source: Root4055MainSliceR_0_4_1.lean

namespace PEqualNP.Research.Root4055Main
open PEqualNP.Outside.V_meta_125422__k13_aux
open PEqualNP.Research.NotBudgetCompute
open PEqualNP.Research.NotBudgetSoundness

-- Native scheduling estimate: 447 calls, 11684 candidates.
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem sliceR_0_4_1 :
    ((statesR_0.drop 4).take 1).all (refuted 11) = true := by
  decide +kernel

end PEqualNP.Research.Root4055Main

-- Source: Root4055MainSliceR_0_5_0_9.lean

namespace PEqualNP.Research.Root4055Main
open PEqualNP.Outside.V_meta_125422__k13_aux
open PEqualNP.Research.NotBudgetCompute
open PEqualNP.Research.NotBudgetSoundness

-- Native scheduling estimate: 691 calls, 15058 candidates.
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem sliceR_0_5_0_9 :
    ((statesR_0_5.drop 0).take 9).all (refuted 10) = true := by
  decide +kernel

end PEqualNP.Research.Root4055Main

-- Source: Root4055MainSliceR_0_5_9_13.lean

namespace PEqualNP.Research.Root4055Main
open PEqualNP.Outside.V_meta_125422__k13_aux
open PEqualNP.Research.NotBudgetCompute
open PEqualNP.Research.NotBudgetSoundness

-- Native scheduling estimate: 603 calls, 15490 candidates.
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem sliceR_0_5_9_13 :
    ((statesR_0_5.drop 9).take 13).all (refuted 10) = true := by
  decide +kernel

end PEqualNP.Research.Root4055Main

-- Source: Root4055MainMergeR_0_5.lean

namespace PEqualNP.Research.Root4055Main
open PEqualNP.Outside.V_meta_125422__k13_aux
open PEqualNP.Research.NotBudgetCompute
open PEqualNP.Research.NotBudgetSoundness

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem lengthR_0_5 : statesR_0_5.length = 22 := by decide +kernel

theorem allR_0_5 : statesR_0_5.all (refuted 10) = true := by
  have tail_22 : (statesR_0_5.drop 22).all (refuted 10) = true :=
    all_drop_of_length_le statesR_0_5 (refuted 10) 22 (Nat.le_of_eq lengthR_0_5)
  have tail_9 : (statesR_0_5.drop 9).all (refuted 10) = true :=
    all_drop_take_merge statesR_0_5 (refuted 10) 9 13 sliceR_0_5_9_13 tail_22
  have tail_0 : (statesR_0_5.drop 0).all (refuted 10) = true :=
    all_drop_take_merge statesR_0_5 (refuted 10) 0 9 sliceR_0_5_0_9 tail_9
  simpa only [List.drop_zero] using tail_0

end PEqualNP.Research.Root4055Main

-- Source: Root4055MainLiftR_0_5.lean

namespace PEqualNP.Research.Root4055Main
open PEqualNP.Outside.V_meta_125422__k13_aux
open PEqualNP.Research.NotBudgetCompute
open PEqualNP.Research.NotBudgetSoundness

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem nonGoalR_0_5 :
    ((statesR_0.drop 5).take 1).all notGoal = true := by decide +kernel

theorem liftR_0_5 : ((statesR_0.drop 5).take 1).all (refuted 11) = true := by
  exact expand_refuteN true cell target ngoal m60 guard 8
    ((statesR_0.drop 5).take 1) nonGoalR_0_5 allR_0_5

end PEqualNP.Research.Root4055Main

-- Source: Root4055MainSliceR_0_6_0_13.lean

namespace PEqualNP.Research.Root4055Main
open PEqualNP.Outside.V_meta_125422__k13_aux
open PEqualNP.Research.NotBudgetCompute
open PEqualNP.Research.NotBudgetSoundness

-- Native scheduling estimate: 720 calls, 18600 candidates.
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem sliceR_0_6_0_13 :
    ((statesR_0_6.drop 0).take 13).all (refuted 10) = true := by
  decide +kernel

end PEqualNP.Research.Root4055Main

-- Source: Root4055MainSliceR_0_6_13_1.lean

namespace PEqualNP.Research.Root4055Main
open PEqualNP.Outside.V_meta_125422__k13_aux
open PEqualNP.Research.NotBudgetCompute
open PEqualNP.Research.NotBudgetSoundness

-- Native scheduling estimate: 48 calls, 1962 candidates.
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem sliceR_0_6_13_1 :
    ((statesR_0_6.drop 13).take 1).all (refuted 10) = true := by
  decide +kernel

end PEqualNP.Research.Root4055Main

-- Source: Root4055MainMergeR_0_6.lean

namespace PEqualNP.Research.Root4055Main
open PEqualNP.Outside.V_meta_125422__k13_aux
open PEqualNP.Research.NotBudgetCompute
open PEqualNP.Research.NotBudgetSoundness

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem lengthR_0_6 : statesR_0_6.length = 14 := by decide +kernel

theorem allR_0_6 : statesR_0_6.all (refuted 10) = true := by
  have tail_14 : (statesR_0_6.drop 14).all (refuted 10) = true :=
    all_drop_of_length_le statesR_0_6 (refuted 10) 14 (Nat.le_of_eq lengthR_0_6)
  have tail_13 : (statesR_0_6.drop 13).all (refuted 10) = true :=
    all_drop_take_merge statesR_0_6 (refuted 10) 13 1 sliceR_0_6_13_1 tail_14
  have tail_0 : (statesR_0_6.drop 0).all (refuted 10) = true :=
    all_drop_take_merge statesR_0_6 (refuted 10) 0 13 sliceR_0_6_0_13 tail_13
  simpa only [List.drop_zero] using tail_0

end PEqualNP.Research.Root4055Main

-- Source: Root4055MainLiftR_0_6.lean

namespace PEqualNP.Research.Root4055Main
open PEqualNP.Outside.V_meta_125422__k13_aux
open PEqualNP.Research.NotBudgetCompute
open PEqualNP.Research.NotBudgetSoundness

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem nonGoalR_0_6 :
    ((statesR_0.drop 6).take 1).all notGoal = true := by decide +kernel

theorem liftR_0_6 : ((statesR_0.drop 6).take 1).all (refuted 11) = true := by
  exact expand_refuteN true cell target ngoal m60 guard 8
    ((statesR_0.drop 6).take 1) nonGoalR_0_6 allR_0_6

end PEqualNP.Research.Root4055Main

-- Source: Root4055MainSliceR_0_7_0_7.lean

namespace PEqualNP.Research.Root4055Main
open PEqualNP.Outside.V_meta_125422__k13_aux
open PEqualNP.Research.NotBudgetCompute
open PEqualNP.Research.NotBudgetSoundness

-- Native scheduling estimate: 720 calls, 15455 candidates.
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem sliceR_0_7_0_7 :
    ((statesR_0_7.drop 0).take 7).all (refuted 10) = true := by
  decide +kernel

end PEqualNP.Research.Root4055Main

-- Source: Root4055MainSliceR_0_7_7_7.lean

namespace PEqualNP.Research.Root4055Main
open PEqualNP.Outside.V_meta_125422__k13_aux
open PEqualNP.Research.NotBudgetCompute
open PEqualNP.Research.NotBudgetSoundness

-- Native scheduling estimate: 75 calls, 2387 candidates.
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem sliceR_0_7_7_7 :
    ((statesR_0_7.drop 7).take 7).all (refuted 10) = true := by
  decide +kernel

end PEqualNP.Research.Root4055Main

-- Source: Root4055MainMergeR_0_7.lean

namespace PEqualNP.Research.Root4055Main
open PEqualNP.Outside.V_meta_125422__k13_aux
open PEqualNP.Research.NotBudgetCompute
open PEqualNP.Research.NotBudgetSoundness

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem lengthR_0_7 : statesR_0_7.length = 14 := by decide +kernel

theorem allR_0_7 : statesR_0_7.all (refuted 10) = true := by
  have tail_14 : (statesR_0_7.drop 14).all (refuted 10) = true :=
    all_drop_of_length_le statesR_0_7 (refuted 10) 14 (Nat.le_of_eq lengthR_0_7)
  have tail_7 : (statesR_0_7.drop 7).all (refuted 10) = true :=
    all_drop_take_merge statesR_0_7 (refuted 10) 7 7 sliceR_0_7_7_7 tail_14
  have tail_0 : (statesR_0_7.drop 0).all (refuted 10) = true :=
    all_drop_take_merge statesR_0_7 (refuted 10) 0 7 sliceR_0_7_0_7 tail_7
  simpa only [List.drop_zero] using tail_0

end PEqualNP.Research.Root4055Main

-- Source: Root4055MainLiftR_0_7.lean

namespace PEqualNP.Research.Root4055Main
open PEqualNP.Outside.V_meta_125422__k13_aux
open PEqualNP.Research.NotBudgetCompute
open PEqualNP.Research.NotBudgetSoundness

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem nonGoalR_0_7 :
    ((statesR_0.drop 7).take 1).all notGoal = true := by decide +kernel

theorem liftR_0_7 : ((statesR_0.drop 7).take 1).all (refuted 11) = true := by
  exact expand_refuteN true cell target ngoal m60 guard 8
    ((statesR_0.drop 7).take 1) nonGoalR_0_7 allR_0_7

end PEqualNP.Research.Root4055Main

-- Source: Root4055MainSliceR_0_8_2.lean

namespace PEqualNP.Research.Root4055Main
open PEqualNP.Outside.V_meta_125422__k13_aux
open PEqualNP.Research.NotBudgetCompute
open PEqualNP.Research.NotBudgetSoundness

-- Native scheduling estimate: 670 calls, 20305 candidates.
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem sliceR_0_8_2 :
    ((statesR_0.drop 8).take 2).all (refuted 11) = true := by
  decide +kernel

end PEqualNP.Research.Root4055Main

-- Source: Root4055MainSliceR_0_10_3.lean

namespace PEqualNP.Research.Root4055Main
open PEqualNP.Outside.V_meta_125422__k13_aux
open PEqualNP.Research.NotBudgetCompute
open PEqualNP.Research.NotBudgetSoundness

-- Native scheduling estimate: 447 calls, 12891 candidates.
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem sliceR_0_10_3 :
    ((statesR_0.drop 10).take 3).all (refuted 11) = true := by
  decide +kernel

end PEqualNP.Research.Root4055Main

-- Source: Root4055MainSliceR_0_13_0_9.lean

namespace PEqualNP.Research.Root4055Main
open PEqualNP.Outside.V_meta_125422__k13_aux
open PEqualNP.Research.NotBudgetCompute
open PEqualNP.Research.NotBudgetSoundness

-- Native scheduling estimate: 553 calls, 13442 candidates.
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem sliceR_0_13_0_9 :
    ((statesR_0_13.drop 0).take 9).all (refuted 10) = true := by
  decide +kernel

end PEqualNP.Research.Root4055Main

-- Source: Root4055MainSliceR_0_13_9_16.lean

namespace PEqualNP.Research.Root4055Main
open PEqualNP.Outside.V_meta_125422__k13_aux
open PEqualNP.Research.NotBudgetCompute
open PEqualNP.Research.NotBudgetSoundness

-- Native scheduling estimate: 653 calls, 16853 candidates.
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem sliceR_0_13_9_16 :
    ((statesR_0_13.drop 9).take 16).all (refuted 10) = true := by
  decide +kernel

end PEqualNP.Research.Root4055Main

-- Source: Root4055MainMergeR_0_13.lean

namespace PEqualNP.Research.Root4055Main
open PEqualNP.Outside.V_meta_125422__k13_aux
open PEqualNP.Research.NotBudgetCompute
open PEqualNP.Research.NotBudgetSoundness

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem lengthR_0_13 : statesR_0_13.length = 25 := by decide +kernel

theorem allR_0_13 : statesR_0_13.all (refuted 10) = true := by
  have tail_25 : (statesR_0_13.drop 25).all (refuted 10) = true :=
    all_drop_of_length_le statesR_0_13 (refuted 10) 25 (Nat.le_of_eq lengthR_0_13)
  have tail_9 : (statesR_0_13.drop 9).all (refuted 10) = true :=
    all_drop_take_merge statesR_0_13 (refuted 10) 9 16 sliceR_0_13_9_16 tail_25
  have tail_0 : (statesR_0_13.drop 0).all (refuted 10) = true :=
    all_drop_take_merge statesR_0_13 (refuted 10) 0 9 sliceR_0_13_0_9 tail_9
  simpa only [List.drop_zero] using tail_0

end PEqualNP.Research.Root4055Main

-- Source: Root4055MainLiftR_0_13.lean

namespace PEqualNP.Research.Root4055Main
open PEqualNP.Outside.V_meta_125422__k13_aux
open PEqualNP.Research.NotBudgetCompute
open PEqualNP.Research.NotBudgetSoundness

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem nonGoalR_0_13 :
    ((statesR_0.drop 13).take 1).all notGoal = true := by decide +kernel

theorem liftR_0_13 : ((statesR_0.drop 13).take 1).all (refuted 11) = true := by
  exact expand_refuteN true cell target ngoal m60 guard 8
    ((statesR_0.drop 13).take 1) nonGoalR_0_13 allR_0_13

end PEqualNP.Research.Root4055Main

-- Source: Root4055MainSliceR_0_14_1.lean

namespace PEqualNP.Research.Root4055Main
open PEqualNP.Outside.V_meta_125422__k13_aux
open PEqualNP.Research.NotBudgetCompute
open PEqualNP.Research.NotBudgetSoundness

-- Native scheduling estimate: 159 calls, 4976 candidates.
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem sliceR_0_14_1 :
    ((statesR_0.drop 14).take 1).all (refuted 11) = true := by
  decide +kernel

end PEqualNP.Research.Root4055Main

-- Source: Root4055MainSliceR_0_15_0_5.lean

namespace PEqualNP.Research.Root4055Main
open PEqualNP.Outside.V_meta_125422__k13_aux
open PEqualNP.Research.NotBudgetCompute
open PEqualNP.Research.NotBudgetSoundness

-- Native scheduling estimate: 660 calls, 12714 candidates.
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem sliceR_0_15_0_5 :
    ((statesR_0_15.drop 0).take 5).all (refuted 10) = true := by
  decide +kernel

end PEqualNP.Research.Root4055Main

-- Source: Root4055MainSliceR_0_15_5_11.lean

namespace PEqualNP.Research.Root4055Main
open PEqualNP.Outside.V_meta_125422__k13_aux
open PEqualNP.Research.NotBudgetCompute
open PEqualNP.Research.NotBudgetSoundness

-- Native scheduling estimate: 507 calls, 13144 candidates.
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem sliceR_0_15_5_11 :
    ((statesR_0_15.drop 5).take 11).all (refuted 10) = true := by
  decide +kernel

end PEqualNP.Research.Root4055Main

-- Source: Root4055MainMergeR_0_15.lean

namespace PEqualNP.Research.Root4055Main
open PEqualNP.Outside.V_meta_125422__k13_aux
open PEqualNP.Research.NotBudgetCompute
open PEqualNP.Research.NotBudgetSoundness

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem lengthR_0_15 : statesR_0_15.length = 16 := by decide +kernel

theorem allR_0_15 : statesR_0_15.all (refuted 10) = true := by
  have tail_16 : (statesR_0_15.drop 16).all (refuted 10) = true :=
    all_drop_of_length_le statesR_0_15 (refuted 10) 16 (Nat.le_of_eq lengthR_0_15)
  have tail_5 : (statesR_0_15.drop 5).all (refuted 10) = true :=
    all_drop_take_merge statesR_0_15 (refuted 10) 5 11 sliceR_0_15_5_11 tail_16
  have tail_0 : (statesR_0_15.drop 0).all (refuted 10) = true :=
    all_drop_take_merge statesR_0_15 (refuted 10) 0 5 sliceR_0_15_0_5 tail_5
  simpa only [List.drop_zero] using tail_0

end PEqualNP.Research.Root4055Main

-- Source: Root4055MainLiftR_0_15.lean

namespace PEqualNP.Research.Root4055Main
open PEqualNP.Outside.V_meta_125422__k13_aux
open PEqualNP.Research.NotBudgetCompute
open PEqualNP.Research.NotBudgetSoundness

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem nonGoalR_0_15 :
    ((statesR_0.drop 15).take 1).all notGoal = true := by decide +kernel

theorem liftR_0_15 : ((statesR_0.drop 15).take 1).all (refuted 11) = true := by
  exact expand_refuteN true cell target ngoal m60 guard 8
    ((statesR_0.drop 15).take 1) nonGoalR_0_15 allR_0_15

end PEqualNP.Research.Root4055Main

-- Source: Root4055MainSliceR_0_16_4.lean

namespace PEqualNP.Research.Root4055Main
open PEqualNP.Outside.V_meta_125422__k13_aux
open PEqualNP.Research.NotBudgetCompute
open PEqualNP.Research.NotBudgetSoundness

-- Native scheduling estimate: 633 calls, 20259 candidates.
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem sliceR_0_16_4 :
    ((statesR_0.drop 16).take 4).all (refuted 11) = true := by
  decide +kernel

end PEqualNP.Research.Root4055Main

-- Source: Root4055MainSliceR_0_20_1.lean

namespace PEqualNP.Research.Root4055Main
open PEqualNP.Outside.V_meta_125422__k13_aux
open PEqualNP.Research.NotBudgetCompute
open PEqualNP.Research.NotBudgetSoundness

-- Native scheduling estimate: 581 calls, 17996 candidates.
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem sliceR_0_20_1 :
    ((statesR_0.drop 20).take 1).all (refuted 11) = true := by
  decide +kernel

end PEqualNP.Research.Root4055Main

-- Source: Root4055MainSliceR_0_21_3.lean

namespace PEqualNP.Research.Root4055Main
open PEqualNP.Outside.V_meta_125422__k13_aux
open PEqualNP.Research.NotBudgetCompute
open PEqualNP.Research.NotBudgetSoundness

-- Native scheduling estimate: 680 calls, 22195 candidates.
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem sliceR_0_21_3 :
    ((statesR_0.drop 21).take 3).all (refuted 11) = true := by
  decide +kernel

end PEqualNP.Research.Root4055Main

-- Source: Root4055MainSliceR_0_24_9.lean

namespace PEqualNP.Research.Root4055Main
open PEqualNP.Outside.V_meta_125422__k13_aux
open PEqualNP.Research.NotBudgetCompute
open PEqualNP.Research.NotBudgetSoundness

-- Native scheduling estimate: 216 calls, 7715 candidates.
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem sliceR_0_24_9 :
    ((statesR_0.drop 24).take 9).all (refuted 11) = true := by
  decide +kernel

end PEqualNP.Research.Root4055Main

-- Source: Root4055MainMergeR_0.lean

namespace PEqualNP.Research.Root4055Main
open PEqualNP.Outside.V_meta_125422__k13_aux
open PEqualNP.Research.NotBudgetCompute
open PEqualNP.Research.NotBudgetSoundness

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem lengthR_0 : statesR_0.length = 33 := by decide +kernel

theorem allR_0 : statesR_0.all (refuted 11) = true := by
  have tail_33 : (statesR_0.drop 33).all (refuted 11) = true :=
    all_drop_of_length_le statesR_0 (refuted 11) 33 (Nat.le_of_eq lengthR_0)
  have tail_24 : (statesR_0.drop 24).all (refuted 11) = true :=
    all_drop_take_merge statesR_0 (refuted 11) 24 9 sliceR_0_24_9 tail_33
  have tail_21 : (statesR_0.drop 21).all (refuted 11) = true :=
    all_drop_take_merge statesR_0 (refuted 11) 21 3 sliceR_0_21_3 tail_24
  have tail_20 : (statesR_0.drop 20).all (refuted 11) = true :=
    all_drop_take_merge statesR_0 (refuted 11) 20 1 sliceR_0_20_1 tail_21
  have tail_16 : (statesR_0.drop 16).all (refuted 11) = true :=
    all_drop_take_merge statesR_0 (refuted 11) 16 4 sliceR_0_16_4 tail_20
  have tail_15 : (statesR_0.drop 15).all (refuted 11) = true :=
    all_drop_take_merge statesR_0 (refuted 11) 15 1 liftR_0_15 tail_16
  have tail_14 : (statesR_0.drop 14).all (refuted 11) = true :=
    all_drop_take_merge statesR_0 (refuted 11) 14 1 sliceR_0_14_1 tail_15
  have tail_13 : (statesR_0.drop 13).all (refuted 11) = true :=
    all_drop_take_merge statesR_0 (refuted 11) 13 1 liftR_0_13 tail_14
  have tail_10 : (statesR_0.drop 10).all (refuted 11) = true :=
    all_drop_take_merge statesR_0 (refuted 11) 10 3 sliceR_0_10_3 tail_13
  have tail_8 : (statesR_0.drop 8).all (refuted 11) = true :=
    all_drop_take_merge statesR_0 (refuted 11) 8 2 sliceR_0_8_2 tail_10
  have tail_7 : (statesR_0.drop 7).all (refuted 11) = true :=
    all_drop_take_merge statesR_0 (refuted 11) 7 1 liftR_0_7 tail_8
  have tail_6 : (statesR_0.drop 6).all (refuted 11) = true :=
    all_drop_take_merge statesR_0 (refuted 11) 6 1 liftR_0_6 tail_7
  have tail_5 : (statesR_0.drop 5).all (refuted 11) = true :=
    all_drop_take_merge statesR_0 (refuted 11) 5 1 liftR_0_5 tail_6
  have tail_4 : (statesR_0.drop 4).all (refuted 11) = true :=
    all_drop_take_merge statesR_0 (refuted 11) 4 1 sliceR_0_4_1 tail_5
  have tail_3 : (statesR_0.drop 3).all (refuted 11) = true :=
    all_drop_take_merge statesR_0 (refuted 11) 3 1 liftR_0_3 tail_4
  have tail_2 : (statesR_0.drop 2).all (refuted 11) = true :=
    all_drop_take_merge statesR_0 (refuted 11) 2 1 liftR_0_2 tail_3
  have tail_1 : (statesR_0.drop 1).all (refuted 11) = true :=
    all_drop_take_merge statesR_0 (refuted 11) 1 1 liftR_0_1 tail_2
  have tail_0 : (statesR_0.drop 0).all (refuted 11) = true :=
    all_drop_take_merge statesR_0 (refuted 11) 0 1 sliceR_0_0_1 tail_1
  simpa only [List.drop_zero] using tail_0

end PEqualNP.Research.Root4055Main

-- Source: Root4055MainLiftR_0.lean

namespace PEqualNP.Research.Root4055Main
open PEqualNP.Outside.V_meta_125422__k13_aux
open PEqualNP.Research.NotBudgetCompute
open PEqualNP.Research.NotBudgetSoundness

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem nonGoalR_0 :
    ((statesR.drop 0).take 1).all notGoal = true := by decide +kernel

theorem liftR_0 : ((statesR.drop 0).take 1).all (refuted 12) = true := by
  exact expand_refuteN true cell target ngoal m60 guard 9
    ((statesR.drop 0).take 1) nonGoalR_0 allR_0

end PEqualNP.Research.Root4055Main

-- Source: Root4055MainMergeR.lean

namespace PEqualNP.Research.Root4055Main
open PEqualNP.Outside.V_meta_125422__k13_aux
open PEqualNP.Research.NotBudgetCompute
open PEqualNP.Research.NotBudgetSoundness

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem lengthR : statesR.length = 1 := by decide +kernel

theorem allR : statesR.all (refuted 12) = true := by
  have tail_1 : (statesR.drop 1).all (refuted 12) = true :=
    all_drop_of_length_le statesR (refuted 12) 1 (Nat.le_of_eq lengthR)
  have tail_0 : (statesR.drop 0).all (refuted 12) = true :=
    all_drop_take_merge statesR (refuted 12) 0 1 liftR_0 tail_1
  simpa only [List.drop_zero] using tail_0

end PEqualNP.Research.Root4055Main

-- Source: Root4055MainAll.lean

namespace PEqualNP.Research.Root4055Main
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

end PEqualNP.Research.Root4055Main
