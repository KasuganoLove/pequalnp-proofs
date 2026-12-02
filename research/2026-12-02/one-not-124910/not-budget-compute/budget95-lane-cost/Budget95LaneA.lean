import BudgetInputExpand
import BudgetInputNode

namespace PEqualNP.Research.Budget95LaneA
open PEqualNP.Outside.V_meta_125422__k13_aux
open PEqualNP.Research.NotBudgetCompute
open PEqualNP.Research.NotBudgetSoundness

set_option maxRecDepth 100000
set_option maxHeartbeats 0

def inputs : List Nat := [63, 4032, 258048, 16515072, 1056964608, 67645734912, 1090785345, 2181570690, 4363141380, 8726282760, 17452565520, 34905131040]
def cell : Nat := 16106189775
def target : Nat := TARGET_FULL &&& cell
def ngoal : Nat := cell ^^^ target
def gateCount : Nat := 9
def notBudget : Nat := 1
def lanes : List (Nat × Nat) := [(45760,4),(9663677001,4),(9663713856,4),(13958696960,4),(975,5),(16106127375,5),(58254,5),(15032442894,5),(15032443776,5),(45771,6),(54093,6),(11811160779,6),(11811205131,6),(11811205824,6),(13958644557,6),(13958696973,6),(13958697792,6),(15032386446,6),(15032443790,7),(11811205835,8),(13958697805,8)]
def m60 : Nat := 2 ^ (mkPairs cell target (List.range NM)).length - 1
def guard : Nat := packedGuard lanes.length
def refuted (k : Nat) (s : Nat × St) : Bool :=
  !noptN true cell target ngoal m60 guard k s.1 s.2.ls s.2.pz s.2.ws

def allRootStates : List (Nat × St) :=
  (rootsNI inputs cell target gateCount lanes).map (fun s => (notBudget, s))
def selectedStates : List (Nat × St) := (allRootStates.drop 9).take 1

-- The two variants cover the same complete root, not different child slices.
theorem selected_root_checked :
    selectedStates.map (fun s => s.2.ws.map W.tt) = [[15, 960, 61440, 16106127360, 1073745985, 2147491970, 8589967880]] := by
  decide +kernel

-- Native planning: 729 calls and 18850 candidates in both variants.
theorem selected_root_refuted : selectedStates.all (refuted gateCount) = true := by
  decide +kernel

end PEqualNP.Research.Budget95LaneA
