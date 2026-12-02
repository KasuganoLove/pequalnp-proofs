import BudgetInputExpand
import BudgetInputNode

namespace PEqualNP.Research.I2047TenProbeA
open PEqualNP.Outside.V_meta_125422__k13_aux
open PEqualNP.Research.NotBudgetCompute
open PEqualNP.Research.NotBudgetSoundness

def inputs : List Nat := [63, 4032, 258048, 16515072, 1056964608, 67645734912, 1090785345, 2181570690, 4363141380, 8726282760, 17452565520]
def cell : Nat := 801045487
def target : Nat := TARGET_FULL &&& cell
def ngoal : Nat := cell ^^^ target
def gateCount : Nat := 11
def notBudget : Nat := 1
def lanes : List (Nat × Nat) := [(12516335,10),(732871403,10),(800852975,10),(801042479,10),(654473703,8),(11274987,7),(754977645,7),(766955520,7),(783810606,7),(664537536,6)]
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

def statesR_0_12 : List (Nat × St) :=
  ((statesR_0.drop 12).take 1).flatMap
    (fun s => kidsN true cell m60 guard 9 s.1 s.2)

def statesR_0_16 : List (Nat × St) :=
  ((statesR_0.drop 16).take 1).flatMap
    (fun s => kidsN true cell m60 guard 9 s.1 s.2)

def statesR_1 : List (Nat × St) :=
  ((statesR.drop 1).take 1).flatMap
    (fun s => kidsN true cell m60 guard 10 s.1 s.2)

def statesR_1_1 : List (Nat × St) :=
  ((statesR_1.drop 1).take 1).flatMap
    (fun s => kidsN true cell m60 guard 9 s.1 s.2)

def statesR_1_9 : List (Nat × St) :=
  ((statesR_1.drop 9).take 1).flatMap
    (fun s => kidsN true cell m60 guard 9 s.1 s.2)

def statesR_1_14 : List (Nat × St) :=
  ((statesR_1.drop 14).take 1).flatMap
    (fun s => kidsN true cell m60 guard 9 s.1 s.2)

def statesR_1_15 : List (Nat × St) :=
  ((statesR_1.drop 15).take 1).flatMap
    (fun s => kidsN true cell m60 guard 9 s.1 s.2)

def statesR_1_17 : List (Nat × St) :=
  ((statesR_1.drop 17).take 1).flatMap
    (fun s => kidsN true cell m60 guard 9 s.1 s.2)

def statesR_1_27 : List (Nat × St) :=
  ((statesR_1.drop 27).take 1).flatMap
    (fun s => kidsN true cell m60 guard 9 s.1 s.2)

def statesR_1_28 : List (Nat × St) :=
  ((statesR_1.drop 28).take 1).flatMap
    (fun s => kidsN true cell m60 guard 9 s.1 s.2)

def statesR_1_29 : List (Nat × St) :=
  ((statesR_1.drop 29).take 1).flatMap
    (fun s => kidsN true cell m60 guard 9 s.1 s.2)

def statesR_1_31 : List (Nat × St) :=
  ((statesR_1.drop 31).take 1).flatMap
    (fun s => kidsN true cell m60 guard 9 s.1 s.2)

def statesR_1_33 : List (Nat × St) :=
  ((statesR_1.drop 33).take 1).flatMap
    (fun s => kidsN true cell m60 guard 9 s.1 s.2)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem profile_root_wires :
    statesR.map (fun s => s.2.ws.map W.tt) = [[47, 3008, 12320768, 788529152, 17043521, 34087042, 68174084, 136348168], [47, 3008, 192512, 12320768, 788529152, 17043521, 34087042, 68174084, 136348168]] := by decide +kernel

end PEqualNP.Research.I2047TenProbeA

namespace PEqualNP.Research.I2047TenProbeA
open PEqualNP.Outside.V_meta_125422__k13_aux
open PEqualNP.Research.NotBudgetCompute
open PEqualNP.Research.NotBudgetSoundness

-- Native scheduling estimate: 659 calls, 18932 candidates.
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem sliceR_0_17_2 :
    ((statesR_0.drop 17).take 2).all (refuted 10) = true := by
  decide +kernel

end PEqualNP.Research.I2047TenProbeA
