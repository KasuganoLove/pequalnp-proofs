import BudgetInputExpand
import BudgetInputNode

namespace PEqualNP.Research.NI2007Case
open PEqualNP.Outside.V_meta_125422__k13_aux
open PEqualNP.Research.NotBudgetCompute
open PEqualNP.Research.NotBudgetSoundness

def inputs : List Nat := [63, 4032, 258048, 1056964608, 1090785345, 2181570690, 4363141380, 8726282760, 17452565520]
def cell : Nat := 51266908207
def target : Nat := TARGET_FULL &&& cell
def ngoal : Nat := cell ^^^ target
def gateCount : Nat := 11
def notBudget : Nat := 1
def lanes : List (Nat × Nat) := [(766955520,8),(732868608,7),(11448363,7),(664694784,7),(10383399,7),(783810606,9),(766771245,9),(50478379055,9)]
def m60 : Nat := 2 ^ (mkPairs cell target (List.range NM)).length - 1
def guard : Nat := packedGuard lanes.length
def notGoal (s : Nat × St) : Bool := !isGoalW target s.2.ws
def refuted (k : Nat) (s : Nat × St) : Bool :=
  !noptN true cell target ngoal m60 guard k s.1 s.2.ls s.2.pz s.2.ws

def statesR : List (Nat × St) :=
  (rootsNI inputs cell target gateCount lanes).map (fun s => (notBudget, s))

def statesR_0 : List (Nat × St) :=
  ((statesR.drop 0).take 1).flatMap
    (fun s => kidsN true cell m60 guard 10 s.1 s.2)

def statesR_0_0 : List (Nat × St) :=
  ((statesR_0.drop 0).take 1).flatMap
    (fun s => kidsN true cell m60 guard 9 s.1 s.2)

def statesR_0_8 : List (Nat × St) :=
  ((statesR_0.drop 8).take 1).flatMap
    (fun s => kidsN true cell m60 guard 9 s.1 s.2)

end PEqualNP.Research.NI2007Case
