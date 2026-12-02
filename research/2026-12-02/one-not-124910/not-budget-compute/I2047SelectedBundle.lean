import BudgetInputExpand
import BudgetInputNode

set_option maxRecDepth 100000
set_option maxHeartbeats 0

-- I2047DirectChunksBase
namespace PEqualNP.Research.I2047DirectChunks
open PEqualNP.Outside.V_meta_125422__k13_aux
open PEqualNP.Research.NotBudgetCompute
open PEqualNP.Research.NotBudgetSoundness

def inputs : List Nat := [63, 4032, 258048, 16515072, 1056964608, 67645734912, 1090785345, 2181570690, 4363141380, 8726282760, 17452565520]
def cell : Nat := 801045487
def target : Nat := TARGET_FULL &&& cell
def ngoal : Nat := cell ^^^ target
def gateCount : Nat := 11
def notBudget : Nat := 1
def lanes : List (Nat × Nat) := [(12516335,10),(732871403,10),(800852975,10),(801042479,10),(801045440,9),(10385895,8),(11983725,8),(654473703,8),(664537575,8),(664694823,8),(732695275,8),(732868651,8),(766774125,8),(766955565,8),(178923,7),(11274987,7),(12061614,7),(732868608,7),(754977645,7),(766955520,7),(783810606,7),(11448363,6),(587348195,6),(664537536,6),(721423083,6),(2929344,6),(596379875,5),(732695232,5),(145635,5),(11012778,5),(238608384,5),(587348160,5),(630456357,5),(647495718,5),(688036416,5),(698613801,5),(715653162,5),(749731884,5),(174762,4),(11184768,4),(596520960,4),(620759397,4),(637689894,4),(704815146,4)]
def m60 : Nat := 2 ^ (mkPairs cell target (List.range NM)).length - 1
def guard : Nat := packedGuard lanes.length
def notGoal (s : Nat × St) : Bool := !isGoalW target s.2.ws
def refuted (k : Nat) (s : Nat × St) : Bool :=
  !noptN true cell target ngoal m60 guard k s.1 s.2.ls s.2.pz s.2.ws

def allRootStates : List (Nat × St) :=
  (rootsNI inputs cell target gateCount lanes).map (fun s => (notBudget, s))

def selectedStates : List (Nat × St) := ((allRootStates.drop 2).take 1) ++ ((allRootStates.drop 5).take 1)

def statesR : List (Nat × St) := selectedStates

def statesR_0 : List (Nat × St) :=
  ((statesR.drop 0).take 1).flatMap
    (fun s => kidsN true cell m60 guard 10 s.1 s.2)

def statesR_0_16 : List (Nat × St) :=
  ((statesR_0.drop 16).take 1).flatMap
    (fun s => kidsN true cell m60 guard 9 s.1 s.2)

def statesR_1 : List (Nat × St) :=
  ((statesR.drop 1).take 1).flatMap
    (fun s => kidsN true cell m60 guard 10 s.1 s.2)

def statesR_1_1 : List (Nat × St) :=
  ((statesR_1.drop 1).take 1).flatMap
    (fun s => kidsN true cell m60 guard 9 s.1 s.2)

def statesR_1_15 : List (Nat × St) :=
  ((statesR_1.drop 15).take 1).flatMap
    (fun s => kidsN true cell m60 guard 9 s.1 s.2)

def statesR_1_27 : List (Nat × St) :=
  ((statesR_1.drop 27).take 1).flatMap
    (fun s => kidsN true cell m60 guard 9 s.1 s.2)

def statesR_1_29 : List (Nat × St) :=
  ((statesR_1.drop 29).take 1).flatMap
    (fun s => kidsN true cell m60 guard 9 s.1 s.2)

def statesR_1_31 : List (Nat × St) :=
  ((statesR_1.drop 31).take 1).flatMap
    (fun s => kidsN true cell m60 guard 9 s.1 s.2)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem profile_root_wires :
    statesR.map (fun s => s.2.ws.map W.tt) = [[47, 3008, 12320768, 788529152, 17043521, 34087042, 68174084, 136348168], [47, 3008, 192512, 12320768, 788529152, 17043521, 34087042, 68174084, 136348168]] := by decide +kernel

end PEqualNP.Research.I2047DirectChunks

-- I2047DirectChunksSliceR_0_0_5
namespace PEqualNP.Research.I2047DirectChunks
open PEqualNP.Outside.V_meta_125422__k13_aux
open PEqualNP.Research.NotBudgetCompute
open PEqualNP.Research.NotBudgetSoundness

-- Native scheduling estimate: 437 calls, 17662 candidates.
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem sliceR_0_0_5 :
    ((statesR_0.drop 0).take 5).all (refuted 10) = true := by
  decide +kernel

end PEqualNP.Research.I2047DirectChunks

-- I2047DirectChunksSliceR_0_5_6
namespace PEqualNP.Research.I2047DirectChunks
open PEqualNP.Outside.V_meta_125422__k13_aux
open PEqualNP.Research.NotBudgetCompute
open PEqualNP.Research.NotBudgetSoundness

-- Native scheduling estimate: 717 calls, 23832 candidates.
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem sliceR_0_5_6 :
    ((statesR_0.drop 5).take 6).all (refuted 10) = true := by
  decide +kernel

end PEqualNP.Research.I2047DirectChunks

-- I2047DirectChunksSliceR_0_11_4
namespace PEqualNP.Research.I2047DirectChunks
open PEqualNP.Outside.V_meta_125422__k13_aux
open PEqualNP.Research.NotBudgetCompute
open PEqualNP.Research.NotBudgetSoundness

-- Native scheduling estimate: 735 calls, 24810 candidates.
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem sliceR_0_11_4 :
    ((statesR_0.drop 11).take 4).all (refuted 10) = true := by
  decide +kernel

end PEqualNP.Research.I2047DirectChunks

-- I2047DirectChunksSliceR_0_15_1
namespace PEqualNP.Research.I2047DirectChunks
open PEqualNP.Outside.V_meta_125422__k13_aux
open PEqualNP.Research.NotBudgetCompute
open PEqualNP.Research.NotBudgetSoundness

-- Native scheduling estimate: 58 calls, 2733 candidates.
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem sliceR_0_15_1 :
    ((statesR_0.drop 15).take 1).all (refuted 10) = true := by
  decide +kernel

end PEqualNP.Research.I2047DirectChunks

-- I2047DirectChunksSliceR_0_16_0_12
namespace PEqualNP.Research.I2047DirectChunks
open PEqualNP.Outside.V_meta_125422__k13_aux
open PEqualNP.Research.NotBudgetCompute
open PEqualNP.Research.NotBudgetSoundness

-- Native scheduling estimate: 743 calls, 18216 candidates.
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem sliceR_0_16_0_12 :
    ((statesR_0_16.drop 0).take 12).all (refuted 9) = true := by
  decide +kernel

end PEqualNP.Research.I2047DirectChunks

-- I2047DirectChunksSliceR_0_16_12_12
namespace PEqualNP.Research.I2047DirectChunks
open PEqualNP.Outside.V_meta_125422__k13_aux
open PEqualNP.Research.NotBudgetCompute
open PEqualNP.Research.NotBudgetSoundness

-- Native scheduling estimate: 224 calls, 5347 candidates.
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem sliceR_0_16_12_12 :
    ((statesR_0_16.drop 12).take 12).all (refuted 9) = true := by
  decide +kernel

end PEqualNP.Research.I2047DirectChunks

-- I2047DirectChunksMergeR_0_16
namespace PEqualNP.Research.I2047DirectChunks
open PEqualNP.Outside.V_meta_125422__k13_aux
open PEqualNP.Research.NotBudgetCompute
open PEqualNP.Research.NotBudgetSoundness

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem lengthR_0_16 : statesR_0_16.length = 24 := by decide +kernel

theorem allR_0_16 : statesR_0_16.all (refuted 9) = true := by
  have tail_24 : (statesR_0_16.drop 24).all (refuted 9) = true :=
    all_drop_of_length_le statesR_0_16 (refuted 9) 24 (Nat.le_of_eq lengthR_0_16)
  have tail_12 : (statesR_0_16.drop 12).all (refuted 9) = true :=
    all_drop_take_merge statesR_0_16 (refuted 9) 12 12 sliceR_0_16_12_12 tail_24
  have tail_0 : (statesR_0_16.drop 0).all (refuted 9) = true :=
    all_drop_take_merge statesR_0_16 (refuted 9) 0 12 sliceR_0_16_0_12 tail_12
  simpa only [List.drop_zero] using tail_0

end PEqualNP.Research.I2047DirectChunks

-- I2047DirectChunksLiftR_0_16
namespace PEqualNP.Research.I2047DirectChunks
open PEqualNP.Outside.V_meta_125422__k13_aux
open PEqualNP.Research.NotBudgetCompute
open PEqualNP.Research.NotBudgetSoundness

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem nonGoalR_0_16 :
    ((statesR_0.drop 16).take 1).all notGoal = true := by decide +kernel

theorem liftR_0_16 : ((statesR_0.drop 16).take 1).all (refuted 10) = true := by
  exact expand_refuteN true cell target ngoal m60 guard 7
    ((statesR_0.drop 16).take 1) nonGoalR_0_16 allR_0_16

end PEqualNP.Research.I2047DirectChunks

-- I2047DirectChunksSliceR_0_17_5
namespace PEqualNP.Research.I2047DirectChunks
open PEqualNP.Outside.V_meta_125422__k13_aux
open PEqualNP.Research.NotBudgetCompute
open PEqualNP.Research.NotBudgetSoundness

-- Native scheduling estimate: 531 calls, 17820 candidates.
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem sliceR_0_17_5 :
    ((statesR_0.drop 17).take 5).all (refuted 10) = true := by
  decide +kernel

end PEqualNP.Research.I2047DirectChunks

-- I2047DirectChunksSliceR_0_22_7
namespace PEqualNP.Research.I2047DirectChunks
open PEqualNP.Outside.V_meta_125422__k13_aux
open PEqualNP.Research.NotBudgetCompute
open PEqualNP.Research.NotBudgetSoundness

-- Native scheduling estimate: 716 calls, 24347 candidates.
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem sliceR_0_22_7 :
    ((statesR_0.drop 22).take 7).all (refuted 10) = true := by
  decide +kernel

end PEqualNP.Research.I2047DirectChunks

-- I2047DirectChunksSliceR_0_29_11
namespace PEqualNP.Research.I2047DirectChunks
open PEqualNP.Outside.V_meta_125422__k13_aux
open PEqualNP.Research.NotBudgetCompute
open PEqualNP.Research.NotBudgetSoundness

-- Native scheduling estimate: 135 calls, 5273 candidates.
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem sliceR_0_29_11 :
    ((statesR_0.drop 29).take 11).all (refuted 10) = true := by
  decide +kernel

end PEqualNP.Research.I2047DirectChunks

-- I2047DirectChunksMergeR_0
namespace PEqualNP.Research.I2047DirectChunks
open PEqualNP.Outside.V_meta_125422__k13_aux
open PEqualNP.Research.NotBudgetCompute
open PEqualNP.Research.NotBudgetSoundness

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem lengthR_0 : statesR_0.length = 40 := by decide +kernel

theorem allR_0 : statesR_0.all (refuted 10) = true := by
  have tail_40 : (statesR_0.drop 40).all (refuted 10) = true :=
    all_drop_of_length_le statesR_0 (refuted 10) 40 (Nat.le_of_eq lengthR_0)
  have tail_29 : (statesR_0.drop 29).all (refuted 10) = true :=
    all_drop_take_merge statesR_0 (refuted 10) 29 11 sliceR_0_29_11 tail_40
  have tail_22 : (statesR_0.drop 22).all (refuted 10) = true :=
    all_drop_take_merge statesR_0 (refuted 10) 22 7 sliceR_0_22_7 tail_29
  have tail_17 : (statesR_0.drop 17).all (refuted 10) = true :=
    all_drop_take_merge statesR_0 (refuted 10) 17 5 sliceR_0_17_5 tail_22
  have tail_16 : (statesR_0.drop 16).all (refuted 10) = true :=
    all_drop_take_merge statesR_0 (refuted 10) 16 1 liftR_0_16 tail_17
  have tail_15 : (statesR_0.drop 15).all (refuted 10) = true :=
    all_drop_take_merge statesR_0 (refuted 10) 15 1 sliceR_0_15_1 tail_16
  have tail_11 : (statesR_0.drop 11).all (refuted 10) = true :=
    all_drop_take_merge statesR_0 (refuted 10) 11 4 sliceR_0_11_4 tail_15
  have tail_5 : (statesR_0.drop 5).all (refuted 10) = true :=
    all_drop_take_merge statesR_0 (refuted 10) 5 6 sliceR_0_5_6 tail_11
  have tail_0 : (statesR_0.drop 0).all (refuted 10) = true :=
    all_drop_take_merge statesR_0 (refuted 10) 0 5 sliceR_0_0_5 tail_5
  simpa only [List.drop_zero] using tail_0

end PEqualNP.Research.I2047DirectChunks

-- I2047DirectChunksLiftR_0
namespace PEqualNP.Research.I2047DirectChunks
open PEqualNP.Outside.V_meta_125422__k13_aux
open PEqualNP.Research.NotBudgetCompute
open PEqualNP.Research.NotBudgetSoundness

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem nonGoalR_0 :
    ((statesR.drop 0).take 1).all notGoal = true := by decide +kernel

theorem liftR_0 : ((statesR.drop 0).take 1).all (refuted 11) = true := by
  exact expand_refuteN true cell target ngoal m60 guard 8
    ((statesR.drop 0).take 1) nonGoalR_0 allR_0

end PEqualNP.Research.I2047DirectChunks

-- I2047DirectChunksSliceR_1_0_1
namespace PEqualNP.Research.I2047DirectChunks
open PEqualNP.Outside.V_meta_125422__k13_aux
open PEqualNP.Research.NotBudgetCompute
open PEqualNP.Research.NotBudgetSoundness

-- Native scheduling estimate: 39 calls, 2030 candidates.
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem sliceR_1_0_1 :
    ((statesR_1.drop 0).take 1).all (refuted 10) = true := by
  decide +kernel

end PEqualNP.Research.I2047DirectChunks

-- I2047DirectChunksSliceR_1_1_0_17
namespace PEqualNP.Research.I2047DirectChunks
open PEqualNP.Outside.V_meta_125422__k13_aux
open PEqualNP.Research.NotBudgetCompute
open PEqualNP.Research.NotBudgetSoundness

-- Native scheduling estimate: 707 calls, 30206 candidates.
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem sliceR_1_1_0_17 :
    ((statesR_1_1.drop 0).take 17).all (refuted 9) = true := by
  decide +kernel

end PEqualNP.Research.I2047DirectChunks

-- I2047DirectChunksSliceR_1_1_17_4
namespace PEqualNP.Research.I2047DirectChunks
open PEqualNP.Outside.V_meta_125422__k13_aux
open PEqualNP.Research.NotBudgetCompute
open PEqualNP.Research.NotBudgetSoundness

-- Native scheduling estimate: 656 calls, 24258 candidates.
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem sliceR_1_1_17_4 :
    ((statesR_1_1.drop 17).take 4).all (refuted 9) = true := by
  decide +kernel

end PEqualNP.Research.I2047DirectChunks

-- I2047DirectChunksSliceR_1_1_21_11
namespace PEqualNP.Research.I2047DirectChunks
open PEqualNP.Outside.V_meta_125422__k13_aux
open PEqualNP.Research.NotBudgetCompute
open PEqualNP.Research.NotBudgetSoundness

-- Native scheduling estimate: 339 calls, 11463 candidates.
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem sliceR_1_1_21_11 :
    ((statesR_1_1.drop 21).take 11).all (refuted 9) = true := by
  decide +kernel

end PEqualNP.Research.I2047DirectChunks

-- I2047DirectChunksMergeR_1_1
namespace PEqualNP.Research.I2047DirectChunks
open PEqualNP.Outside.V_meta_125422__k13_aux
open PEqualNP.Research.NotBudgetCompute
open PEqualNP.Research.NotBudgetSoundness

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem lengthR_1_1 : statesR_1_1.length = 32 := by decide +kernel

theorem allR_1_1 : statesR_1_1.all (refuted 9) = true := by
  have tail_32 : (statesR_1_1.drop 32).all (refuted 9) = true :=
    all_drop_of_length_le statesR_1_1 (refuted 9) 32 (Nat.le_of_eq lengthR_1_1)
  have tail_21 : (statesR_1_1.drop 21).all (refuted 9) = true :=
    all_drop_take_merge statesR_1_1 (refuted 9) 21 11 sliceR_1_1_21_11 tail_32
  have tail_17 : (statesR_1_1.drop 17).all (refuted 9) = true :=
    all_drop_take_merge statesR_1_1 (refuted 9) 17 4 sliceR_1_1_17_4 tail_21
  have tail_0 : (statesR_1_1.drop 0).all (refuted 9) = true :=
    all_drop_take_merge statesR_1_1 (refuted 9) 0 17 sliceR_1_1_0_17 tail_17
  simpa only [List.drop_zero] using tail_0

end PEqualNP.Research.I2047DirectChunks

-- I2047DirectChunksLiftR_1_1
namespace PEqualNP.Research.I2047DirectChunks
open PEqualNP.Outside.V_meta_125422__k13_aux
open PEqualNP.Research.NotBudgetCompute
open PEqualNP.Research.NotBudgetSoundness

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem nonGoalR_1_1 :
    ((statesR_1.drop 1).take 1).all notGoal = true := by decide +kernel

theorem liftR_1_1 : ((statesR_1.drop 1).take 1).all (refuted 10) = true := by
  exact expand_refuteN true cell target ngoal m60 guard 7
    ((statesR_1.drop 1).take 1) nonGoalR_1_1 allR_1_1

end PEqualNP.Research.I2047DirectChunks

-- I2047DirectChunksSliceR_1_2_5
namespace PEqualNP.Research.I2047DirectChunks
open PEqualNP.Outside.V_meta_125422__k13_aux
open PEqualNP.Research.NotBudgetCompute
open PEqualNP.Research.NotBudgetSoundness

-- Native scheduling estimate: 328 calls, 17646 candidates.
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem sliceR_1_2_5 :
    ((statesR_1.drop 2).take 5).all (refuted 10) = true := by
  decide +kernel

end PEqualNP.Research.I2047DirectChunks

-- I2047DirectChunksSliceR_1_7_2
namespace PEqualNP.Research.I2047DirectChunks
open PEqualNP.Outside.V_meta_125422__k13_aux
open PEqualNP.Research.NotBudgetCompute
open PEqualNP.Research.NotBudgetSoundness

-- Native scheduling estimate: 667 calls, 34079 candidates.
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem sliceR_1_7_2 :
    ((statesR_1.drop 7).take 2).all (refuted 10) = true := by
  decide +kernel

end PEqualNP.Research.I2047DirectChunks

-- I2047DirectChunksSliceR_1_9_2
namespace PEqualNP.Research.I2047DirectChunks
open PEqualNP.Outside.V_meta_125422__k13_aux
open PEqualNP.Research.NotBudgetCompute
open PEqualNP.Research.NotBudgetSoundness

-- Native scheduling estimate: 629 calls, 22519 candidates.
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem sliceR_1_9_2 :
    ((statesR_1.drop 9).take 2).all (refuted 10) = true := by
  decide +kernel

end PEqualNP.Research.I2047DirectChunks

-- I2047DirectChunksSliceR_1_11_3
namespace PEqualNP.Research.I2047DirectChunks
open PEqualNP.Outside.V_meta_125422__k13_aux
open PEqualNP.Research.NotBudgetCompute
open PEqualNP.Research.NotBudgetSoundness

-- Native scheduling estimate: 498 calls, 19889 candidates.
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem sliceR_1_11_3 :
    ((statesR_1.drop 11).take 3).all (refuted 10) = true := by
  decide +kernel

end PEqualNP.Research.I2047DirectChunks

-- I2047DirectChunksSliceR_1_14_1
namespace PEqualNP.Research.I2047DirectChunks
open PEqualNP.Outside.V_meta_125422__k13_aux
open PEqualNP.Research.NotBudgetCompute
open PEqualNP.Research.NotBudgetSoundness

-- Native scheduling estimate: 570 calls, 25451 candidates.
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem sliceR_1_14_1 :
    ((statesR_1.drop 14).take 1).all (refuted 10) = true := by
  decide +kernel

end PEqualNP.Research.I2047DirectChunks

-- I2047DirectChunksSliceR_1_15_0_8
namespace PEqualNP.Research.I2047DirectChunks
open PEqualNP.Outside.V_meta_125422__k13_aux
open PEqualNP.Research.NotBudgetCompute
open PEqualNP.Research.NotBudgetSoundness

-- Native scheduling estimate: 720 calls, 27331 candidates.
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem sliceR_1_15_0_8 :
    ((statesR_1_15.drop 0).take 8).all (refuted 9) = true := by
  decide +kernel

end PEqualNP.Research.I2047DirectChunks

-- I2047DirectChunksSliceR_1_15_8_16
namespace PEqualNP.Research.I2047DirectChunks
open PEqualNP.Outside.V_meta_125422__k13_aux
open PEqualNP.Research.NotBudgetCompute
open PEqualNP.Research.NotBudgetSoundness

-- Native scheduling estimate: 475 calls, 21301 candidates.
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem sliceR_1_15_8_16 :
    ((statesR_1_15.drop 8).take 16).all (refuted 9) = true := by
  decide +kernel

end PEqualNP.Research.I2047DirectChunks

-- I2047DirectChunksMergeR_1_15
namespace PEqualNP.Research.I2047DirectChunks
open PEqualNP.Outside.V_meta_125422__k13_aux
open PEqualNP.Research.NotBudgetCompute
open PEqualNP.Research.NotBudgetSoundness

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem lengthR_1_15 : statesR_1_15.length = 24 := by decide +kernel

theorem allR_1_15 : statesR_1_15.all (refuted 9) = true := by
  have tail_24 : (statesR_1_15.drop 24).all (refuted 9) = true :=
    all_drop_of_length_le statesR_1_15 (refuted 9) 24 (Nat.le_of_eq lengthR_1_15)
  have tail_8 : (statesR_1_15.drop 8).all (refuted 9) = true :=
    all_drop_take_merge statesR_1_15 (refuted 9) 8 16 sliceR_1_15_8_16 tail_24
  have tail_0 : (statesR_1_15.drop 0).all (refuted 9) = true :=
    all_drop_take_merge statesR_1_15 (refuted 9) 0 8 sliceR_1_15_0_8 tail_8
  simpa only [List.drop_zero] using tail_0

end PEqualNP.Research.I2047DirectChunks

-- I2047DirectChunksLiftR_1_15
namespace PEqualNP.Research.I2047DirectChunks
open PEqualNP.Outside.V_meta_125422__k13_aux
open PEqualNP.Research.NotBudgetCompute
open PEqualNP.Research.NotBudgetSoundness

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem nonGoalR_1_15 :
    ((statesR_1.drop 15).take 1).all notGoal = true := by decide +kernel

theorem liftR_1_15 : ((statesR_1.drop 15).take 1).all (refuted 10) = true := by
  exact expand_refuteN true cell target ngoal m60 guard 7
    ((statesR_1.drop 15).take 1) nonGoalR_1_15 allR_1_15

end PEqualNP.Research.I2047DirectChunks

-- I2047DirectChunksSliceR_1_16_6
namespace PEqualNP.Research.I2047DirectChunks
open PEqualNP.Outside.V_meta_125422__k13_aux
open PEqualNP.Research.NotBudgetCompute
open PEqualNP.Research.NotBudgetSoundness

-- Native scheduling estimate: 551 calls, 27302 candidates.
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem sliceR_1_16_6 :
    ((statesR_1.drop 16).take 6).all (refuted 10) = true := by
  decide +kernel

end PEqualNP.Research.I2047DirectChunks

-- I2047DirectChunksSliceR_1_22_5
namespace PEqualNP.Research.I2047DirectChunks
open PEqualNP.Outside.V_meta_125422__k13_aux
open PEqualNP.Research.NotBudgetCompute
open PEqualNP.Research.NotBudgetSoundness

-- Native scheduling estimate: 687 calls, 30400 candidates.
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem sliceR_1_22_5 :
    ((statesR_1.drop 22).take 5).all (refuted 10) = true := by
  decide +kernel

end PEqualNP.Research.I2047DirectChunks

-- I2047DirectChunksSliceR_1_27_0_10
namespace PEqualNP.Research.I2047DirectChunks
open PEqualNP.Outside.V_meta_125422__k13_aux
open PEqualNP.Research.NotBudgetCompute
open PEqualNP.Research.NotBudgetSoundness

-- Native scheduling estimate: 431 calls, 18399 candidates.
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem sliceR_1_27_0_10 :
    ((statesR_1_27.drop 0).take 10).all (refuted 9) = true := by
  decide +kernel

end PEqualNP.Research.I2047DirectChunks

-- I2047DirectChunksSliceR_1_27_10_2
namespace PEqualNP.Research.I2047DirectChunks
open PEqualNP.Outside.V_meta_125422__k13_aux
open PEqualNP.Research.NotBudgetCompute
open PEqualNP.Research.NotBudgetSoundness

-- Native scheduling estimate: 594 calls, 16197 candidates.
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem sliceR_1_27_10_2 :
    ((statesR_1_27.drop 10).take 2).all (refuted 9) = true := by
  decide +kernel

end PEqualNP.Research.I2047DirectChunks

-- I2047DirectChunksSliceR_1_27_12_9
namespace PEqualNP.Research.I2047DirectChunks
open PEqualNP.Outside.V_meta_125422__k13_aux
open PEqualNP.Research.NotBudgetCompute
open PEqualNP.Research.NotBudgetSoundness

-- Native scheduling estimate: 637 calls, 22857 candidates.
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem sliceR_1_27_12_9 :
    ((statesR_1_27.drop 12).take 9).all (refuted 9) = true := by
  decide +kernel

end PEqualNP.Research.I2047DirectChunks

-- I2047DirectChunksSliceR_1_27_21_12
namespace PEqualNP.Research.I2047DirectChunks
open PEqualNP.Outside.V_meta_125422__k13_aux
open PEqualNP.Research.NotBudgetCompute
open PEqualNP.Research.NotBudgetSoundness

-- Native scheduling estimate: 347 calls, 11998 candidates.
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem sliceR_1_27_21_12 :
    ((statesR_1_27.drop 21).take 12).all (refuted 9) = true := by
  decide +kernel

end PEqualNP.Research.I2047DirectChunks

-- I2047DirectChunksMergeR_1_27
namespace PEqualNP.Research.I2047DirectChunks
open PEqualNP.Outside.V_meta_125422__k13_aux
open PEqualNP.Research.NotBudgetCompute
open PEqualNP.Research.NotBudgetSoundness

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem lengthR_1_27 : statesR_1_27.length = 33 := by decide +kernel

theorem allR_1_27 : statesR_1_27.all (refuted 9) = true := by
  have tail_33 : (statesR_1_27.drop 33).all (refuted 9) = true :=
    all_drop_of_length_le statesR_1_27 (refuted 9) 33 (Nat.le_of_eq lengthR_1_27)
  have tail_21 : (statesR_1_27.drop 21).all (refuted 9) = true :=
    all_drop_take_merge statesR_1_27 (refuted 9) 21 12 sliceR_1_27_21_12 tail_33
  have tail_12 : (statesR_1_27.drop 12).all (refuted 9) = true :=
    all_drop_take_merge statesR_1_27 (refuted 9) 12 9 sliceR_1_27_12_9 tail_21
  have tail_10 : (statesR_1_27.drop 10).all (refuted 9) = true :=
    all_drop_take_merge statesR_1_27 (refuted 9) 10 2 sliceR_1_27_10_2 tail_12
  have tail_0 : (statesR_1_27.drop 0).all (refuted 9) = true :=
    all_drop_take_merge statesR_1_27 (refuted 9) 0 10 sliceR_1_27_0_10 tail_10
  simpa only [List.drop_zero] using tail_0

end PEqualNP.Research.I2047DirectChunks

-- I2047DirectChunksLiftR_1_27
namespace PEqualNP.Research.I2047DirectChunks
open PEqualNP.Outside.V_meta_125422__k13_aux
open PEqualNP.Research.NotBudgetCompute
open PEqualNP.Research.NotBudgetSoundness

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem nonGoalR_1_27 :
    ((statesR_1.drop 27).take 1).all notGoal = true := by decide +kernel

theorem liftR_1_27 : ((statesR_1.drop 27).take 1).all (refuted 10) = true := by
  exact expand_refuteN true cell target ngoal m60 guard 7
    ((statesR_1.drop 27).take 1) nonGoalR_1_27 allR_1_27

end PEqualNP.Research.I2047DirectChunks

-- I2047DirectChunksSliceR_1_28_1
namespace PEqualNP.Research.I2047DirectChunks
open PEqualNP.Outside.V_meta_125422__k13_aux
open PEqualNP.Research.NotBudgetCompute
open PEqualNP.Research.NotBudgetSoundness

-- Native scheduling estimate: 280 calls, 11778 candidates.
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem sliceR_1_28_1 :
    ((statesR_1.drop 28).take 1).all (refuted 10) = true := by
  decide +kernel

end PEqualNP.Research.I2047DirectChunks

-- I2047DirectChunksSliceR_1_29_0_13
namespace PEqualNP.Research.I2047DirectChunks
open PEqualNP.Outside.V_meta_125422__k13_aux
open PEqualNP.Research.NotBudgetCompute
open PEqualNP.Research.NotBudgetSoundness

-- Native scheduling estimate: 740 calls, 28158 candidates.
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem sliceR_1_29_0_13 :
    ((statesR_1_29.drop 0).take 13).all (refuted 9) = true := by
  decide +kernel

end PEqualNP.Research.I2047DirectChunks

-- I2047DirectChunksSliceR_1_29_13_13
namespace PEqualNP.Research.I2047DirectChunks
open PEqualNP.Outside.V_meta_125422__k13_aux
open PEqualNP.Research.NotBudgetCompute
open PEqualNP.Research.NotBudgetSoundness

-- Native scheduling estimate: 482 calls, 18357 candidates.
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem sliceR_1_29_13_13 :
    ((statesR_1_29.drop 13).take 13).all (refuted 9) = true := by
  decide +kernel

end PEqualNP.Research.I2047DirectChunks

-- I2047DirectChunksMergeR_1_29
namespace PEqualNP.Research.I2047DirectChunks
open PEqualNP.Outside.V_meta_125422__k13_aux
open PEqualNP.Research.NotBudgetCompute
open PEqualNP.Research.NotBudgetSoundness

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem lengthR_1_29 : statesR_1_29.length = 26 := by decide +kernel

theorem allR_1_29 : statesR_1_29.all (refuted 9) = true := by
  have tail_26 : (statesR_1_29.drop 26).all (refuted 9) = true :=
    all_drop_of_length_le statesR_1_29 (refuted 9) 26 (Nat.le_of_eq lengthR_1_29)
  have tail_13 : (statesR_1_29.drop 13).all (refuted 9) = true :=
    all_drop_take_merge statesR_1_29 (refuted 9) 13 13 sliceR_1_29_13_13 tail_26
  have tail_0 : (statesR_1_29.drop 0).all (refuted 9) = true :=
    all_drop_take_merge statesR_1_29 (refuted 9) 0 13 sliceR_1_29_0_13 tail_13
  simpa only [List.drop_zero] using tail_0

end PEqualNP.Research.I2047DirectChunks

-- I2047DirectChunksLiftR_1_29
namespace PEqualNP.Research.I2047DirectChunks
open PEqualNP.Outside.V_meta_125422__k13_aux
open PEqualNP.Research.NotBudgetCompute
open PEqualNP.Research.NotBudgetSoundness

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem nonGoalR_1_29 :
    ((statesR_1.drop 29).take 1).all notGoal = true := by decide +kernel

theorem liftR_1_29 : ((statesR_1.drop 29).take 1).all (refuted 10) = true := by
  exact expand_refuteN true cell target ngoal m60 guard 7
    ((statesR_1.drop 29).take 1) nonGoalR_1_29 allR_1_29

end PEqualNP.Research.I2047DirectChunks

-- I2047DirectChunksSliceR_1_30_1
namespace PEqualNP.Research.I2047DirectChunks
open PEqualNP.Outside.V_meta_125422__k13_aux
open PEqualNP.Research.NotBudgetCompute
open PEqualNP.Research.NotBudgetSoundness

-- Native scheduling estimate: 250 calls, 11506 candidates.
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem sliceR_1_30_1 :
    ((statesR_1.drop 30).take 1).all (refuted 10) = true := by
  decide +kernel

end PEqualNP.Research.I2047DirectChunks

-- I2047DirectChunksSliceR_1_31_0_10
namespace PEqualNP.Research.I2047DirectChunks
open PEqualNP.Outside.V_meta_125422__k13_aux
open PEqualNP.Research.NotBudgetCompute
open PEqualNP.Research.NotBudgetSoundness

-- Native scheduling estimate: 596 calls, 22418 candidates.
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem sliceR_1_31_0_10 :
    ((statesR_1_31.drop 0).take 10).all (refuted 9) = true := by
  decide +kernel

end PEqualNP.Research.I2047DirectChunks

-- I2047DirectChunksSliceR_1_31_10_6
namespace PEqualNP.Research.I2047DirectChunks
open PEqualNP.Outside.V_meta_125422__k13_aux
open PEqualNP.Research.NotBudgetCompute
open PEqualNP.Research.NotBudgetSoundness

-- Native scheduling estimate: 640 calls, 21964 candidates.
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem sliceR_1_31_10_6 :
    ((statesR_1_31.drop 10).take 6).all (refuted 9) = true := by
  decide +kernel

end PEqualNP.Research.I2047DirectChunks

-- I2047DirectChunksSliceR_1_31_16_11
namespace PEqualNP.Research.I2047DirectChunks
open PEqualNP.Outside.V_meta_125422__k13_aux
open PEqualNP.Research.NotBudgetCompute
open PEqualNP.Research.NotBudgetSoundness

-- Native scheduling estimate: 216 calls, 7816 candidates.
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem sliceR_1_31_16_11 :
    ((statesR_1_31.drop 16).take 11).all (refuted 9) = true := by
  decide +kernel

end PEqualNP.Research.I2047DirectChunks

-- I2047DirectChunksMergeR_1_31
namespace PEqualNP.Research.I2047DirectChunks
open PEqualNP.Outside.V_meta_125422__k13_aux
open PEqualNP.Research.NotBudgetCompute
open PEqualNP.Research.NotBudgetSoundness

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem lengthR_1_31 : statesR_1_31.length = 27 := by decide +kernel

theorem allR_1_31 : statesR_1_31.all (refuted 9) = true := by
  have tail_27 : (statesR_1_31.drop 27).all (refuted 9) = true :=
    all_drop_of_length_le statesR_1_31 (refuted 9) 27 (Nat.le_of_eq lengthR_1_31)
  have tail_16 : (statesR_1_31.drop 16).all (refuted 9) = true :=
    all_drop_take_merge statesR_1_31 (refuted 9) 16 11 sliceR_1_31_16_11 tail_27
  have tail_10 : (statesR_1_31.drop 10).all (refuted 9) = true :=
    all_drop_take_merge statesR_1_31 (refuted 9) 10 6 sliceR_1_31_10_6 tail_16
  have tail_0 : (statesR_1_31.drop 0).all (refuted 9) = true :=
    all_drop_take_merge statesR_1_31 (refuted 9) 0 10 sliceR_1_31_0_10 tail_10
  simpa only [List.drop_zero] using tail_0

end PEqualNP.Research.I2047DirectChunks

-- I2047DirectChunksLiftR_1_31
namespace PEqualNP.Research.I2047DirectChunks
open PEqualNP.Outside.V_meta_125422__k13_aux
open PEqualNP.Research.NotBudgetCompute
open PEqualNP.Research.NotBudgetSoundness

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem nonGoalR_1_31 :
    ((statesR_1.drop 31).take 1).all notGoal = true := by decide +kernel

theorem liftR_1_31 : ((statesR_1.drop 31).take 1).all (refuted 10) = true := by
  exact expand_refuteN true cell target ngoal m60 guard 7
    ((statesR_1.drop 31).take 1) nonGoalR_1_31 allR_1_31

end PEqualNP.Research.I2047DirectChunks

-- I2047DirectChunksSliceR_1_32_1
namespace PEqualNP.Research.I2047DirectChunks
open PEqualNP.Outside.V_meta_125422__k13_aux
open PEqualNP.Research.NotBudgetCompute
open PEqualNP.Research.NotBudgetSoundness

-- Native scheduling estimate: 108 calls, 4411 candidates.
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem sliceR_1_32_1 :
    ((statesR_1.drop 32).take 1).all (refuted 10) = true := by
  decide +kernel

end PEqualNP.Research.I2047DirectChunks

-- I2047DirectChunksSliceR_1_33_4
namespace PEqualNP.Research.I2047DirectChunks
open PEqualNP.Outside.V_meta_125422__k13_aux
open PEqualNP.Research.NotBudgetCompute
open PEqualNP.Research.NotBudgetSoundness

-- Native scheduling estimate: 732 calls, 29863 candidates.
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem sliceR_1_33_4 :
    ((statesR_1.drop 33).take 4).all (refuted 10) = true := by
  decide +kernel

end PEqualNP.Research.I2047DirectChunks

-- I2047DirectChunksSliceR_1_37_11
namespace PEqualNP.Research.I2047DirectChunks
open PEqualNP.Outside.V_meta_125422__k13_aux
open PEqualNP.Research.NotBudgetCompute
open PEqualNP.Research.NotBudgetSoundness

-- Native scheduling estimate: 746 calls, 35155 candidates.
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem sliceR_1_37_11 :
    ((statesR_1.drop 37).take 11).all (refuted 10) = true := by
  decide +kernel

end PEqualNP.Research.I2047DirectChunks

-- I2047DirectChunksSliceR_1_48_8
namespace PEqualNP.Research.I2047DirectChunks
open PEqualNP.Outside.V_meta_125422__k13_aux
open PEqualNP.Research.NotBudgetCompute
open PEqualNP.Research.NotBudgetSoundness

-- Native scheduling estimate: 64 calls, 3495 candidates.
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem sliceR_1_48_8 :
    ((statesR_1.drop 48).take 8).all (refuted 10) = true := by
  decide +kernel

end PEqualNP.Research.I2047DirectChunks

-- I2047DirectChunksMergeR_1
namespace PEqualNP.Research.I2047DirectChunks
open PEqualNP.Outside.V_meta_125422__k13_aux
open PEqualNP.Research.NotBudgetCompute
open PEqualNP.Research.NotBudgetSoundness

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem lengthR_1 : statesR_1.length = 56 := by decide +kernel

theorem allR_1 : statesR_1.all (refuted 10) = true := by
  have tail_56 : (statesR_1.drop 56).all (refuted 10) = true :=
    all_drop_of_length_le statesR_1 (refuted 10) 56 (Nat.le_of_eq lengthR_1)
  have tail_48 : (statesR_1.drop 48).all (refuted 10) = true :=
    all_drop_take_merge statesR_1 (refuted 10) 48 8 sliceR_1_48_8 tail_56
  have tail_37 : (statesR_1.drop 37).all (refuted 10) = true :=
    all_drop_take_merge statesR_1 (refuted 10) 37 11 sliceR_1_37_11 tail_48
  have tail_33 : (statesR_1.drop 33).all (refuted 10) = true :=
    all_drop_take_merge statesR_1 (refuted 10) 33 4 sliceR_1_33_4 tail_37
  have tail_32 : (statesR_1.drop 32).all (refuted 10) = true :=
    all_drop_take_merge statesR_1 (refuted 10) 32 1 sliceR_1_32_1 tail_33
  have tail_31 : (statesR_1.drop 31).all (refuted 10) = true :=
    all_drop_take_merge statesR_1 (refuted 10) 31 1 liftR_1_31 tail_32
  have tail_30 : (statesR_1.drop 30).all (refuted 10) = true :=
    all_drop_take_merge statesR_1 (refuted 10) 30 1 sliceR_1_30_1 tail_31
  have tail_29 : (statesR_1.drop 29).all (refuted 10) = true :=
    all_drop_take_merge statesR_1 (refuted 10) 29 1 liftR_1_29 tail_30
  have tail_28 : (statesR_1.drop 28).all (refuted 10) = true :=
    all_drop_take_merge statesR_1 (refuted 10) 28 1 sliceR_1_28_1 tail_29
  have tail_27 : (statesR_1.drop 27).all (refuted 10) = true :=
    all_drop_take_merge statesR_1 (refuted 10) 27 1 liftR_1_27 tail_28
  have tail_22 : (statesR_1.drop 22).all (refuted 10) = true :=
    all_drop_take_merge statesR_1 (refuted 10) 22 5 sliceR_1_22_5 tail_27
  have tail_16 : (statesR_1.drop 16).all (refuted 10) = true :=
    all_drop_take_merge statesR_1 (refuted 10) 16 6 sliceR_1_16_6 tail_22
  have tail_15 : (statesR_1.drop 15).all (refuted 10) = true :=
    all_drop_take_merge statesR_1 (refuted 10) 15 1 liftR_1_15 tail_16
  have tail_14 : (statesR_1.drop 14).all (refuted 10) = true :=
    all_drop_take_merge statesR_1 (refuted 10) 14 1 sliceR_1_14_1 tail_15
  have tail_11 : (statesR_1.drop 11).all (refuted 10) = true :=
    all_drop_take_merge statesR_1 (refuted 10) 11 3 sliceR_1_11_3 tail_14
  have tail_9 : (statesR_1.drop 9).all (refuted 10) = true :=
    all_drop_take_merge statesR_1 (refuted 10) 9 2 sliceR_1_9_2 tail_11
  have tail_7 : (statesR_1.drop 7).all (refuted 10) = true :=
    all_drop_take_merge statesR_1 (refuted 10) 7 2 sliceR_1_7_2 tail_9
  have tail_2 : (statesR_1.drop 2).all (refuted 10) = true :=
    all_drop_take_merge statesR_1 (refuted 10) 2 5 sliceR_1_2_5 tail_7
  have tail_1 : (statesR_1.drop 1).all (refuted 10) = true :=
    all_drop_take_merge statesR_1 (refuted 10) 1 1 liftR_1_1 tail_2
  have tail_0 : (statesR_1.drop 0).all (refuted 10) = true :=
    all_drop_take_merge statesR_1 (refuted 10) 0 1 sliceR_1_0_1 tail_1
  simpa only [List.drop_zero] using tail_0

end PEqualNP.Research.I2047DirectChunks

-- I2047DirectChunksLiftR_1
namespace PEqualNP.Research.I2047DirectChunks
open PEqualNP.Outside.V_meta_125422__k13_aux
open PEqualNP.Research.NotBudgetCompute
open PEqualNP.Research.NotBudgetSoundness

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem nonGoalR_1 :
    ((statesR.drop 1).take 1).all notGoal = true := by decide +kernel

theorem liftR_1 : ((statesR.drop 1).take 1).all (refuted 11) = true := by
  exact expand_refuteN true cell target ngoal m60 guard 8
    ((statesR.drop 1).take 1) nonGoalR_1 allR_1

end PEqualNP.Research.I2047DirectChunks

-- I2047DirectChunksMergeR
namespace PEqualNP.Research.I2047DirectChunks
open PEqualNP.Outside.V_meta_125422__k13_aux
open PEqualNP.Research.NotBudgetCompute
open PEqualNP.Research.NotBudgetSoundness

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem lengthR : statesR.length = 2 := by decide +kernel

theorem allR : statesR.all (refuted 11) = true := by
  have tail_2 : (statesR.drop 2).all (refuted 11) = true :=
    all_drop_of_length_le statesR (refuted 11) 2 (Nat.le_of_eq lengthR)
  have tail_1 : (statesR.drop 1).all (refuted 11) = true :=
    all_drop_take_merge statesR (refuted 11) 1 1 liftR_1 tail_2
  have tail_0 : (statesR.drop 0).all (refuted 11) = true :=
    all_drop_take_merge statesR (refuted 11) 0 1 liftR_0 tail_1
  simpa only [List.drop_zero] using tail_0

end PEqualNP.Research.I2047DirectChunks

-- I2047DirectChunksAll
namespace PEqualNP.Research.I2047DirectChunks
open PEqualNP.Outside.V_meta_125422__k13_aux
open PEqualNP.Research.NotBudgetCompute
open PEqualNP.Research.NotBudgetSoundness

theorem selectedRootsRefuted :
    selectedStates.all (refuted gateCount) = true := by
  simpa only [statesR, gateCount] using allR

end PEqualNP.Research.I2047DirectChunks
