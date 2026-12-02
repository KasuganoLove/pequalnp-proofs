import BudgetNode

namespace PEqualNP.Research.NotBudgetSoundness

open PEqualNP.Outside.V_meta_125422__k13_aux
open PEqualNP.Outside.NotBudgetResearch (buildN)
open PEqualNP.Research.NotBudgetCompute

/- I contains truth columns, before restriction to the current cell mask.
Duplicate and constant projections do not provide additional live wires. -/
def avMI (I : List Nat) (M : Nat) : Finset Nat :=
  (I.map (· &&& M)).toFinset.filter (fun w => w ≠ 0 ∧ w ≠ M)

def SubRefuteNI (I : List Nat) (M k budget : Nat) : Prop :=
  ¬ buildN (bopM M) (uopM M) (TARGET_FULL &&& M) k budget (avMI I M)

def mkInpwI (I : List Nat) (M target : Nat) (lanes : List (Nat × Nat)) : List W :=
  let pairs := mkPairs M target (List.range NM)
  let raw := (I.map (fun x => Nat.land x M)).filter
    (fun y => !Nat.beq y 0 && !Nat.beq y M)
  (dedupNat raw []).map (mkW pairs lanes)

def checkNodeI (I : List Nat) (M target ngoal m60 guard binit K : Nat)
    (lanes : List (Nat × Nat)) (inpw : List W) : Bool :=
  let pairs := mkPairs M target (List.range NM)
  Nat.beq (Nat.land M CELL_FULL) M &&
  Nat.beq target (Nat.land TARGET_FULL M) && !Nat.beq target 0 && !Nat.beq target M &&
  Nat.beq ngoal (Nat.xor M target) &&
  Nat.beq m60 (2 ^ pairs.length - 1) &&
  Nat.beq guard (packedGuard lanes.length) &&
  Nat.beq binit (packedBInit K lanes) &&
  Nat.ble K 30 &&
  lanes.all (fun p => Nat.beq (Nat.land p.1 M) p.1 &&
    !Nat.beq (Nat.land TARGET_FULL p.1) 0 && !Nat.beq (Nat.land TARGET_FULL p.1) p.1 &&
    Nat.ble 1 p.2 && Nat.ble p.2 31) &&
  decide (inpw.map W.tt).Nodup &&
  inpw.all (checkW M pairs lanes) &&
  I.all (fun x => let y := Nat.land x M;
    Nat.beq y 0 || Nat.beq y M || (inpw.map W.tt).contains y) &&
  inpw.all (fun w => (I.map (fun x => Nat.land x M)).contains w.tt)

def rootsNI (I : List Nat) (M target K : Nat) (lanes : List (Nat × Nat)) : List St :=
  let pairs := mkPairs M target (List.range NM)
  let m60 := 2 ^ pairs.length - 1
  let guard := packedGuard lanes.length
  let binit := packedBInit K lanes
  let inpw := mkInpwI I M target lanes
  (inpw.sublists.filter (okRoot m60 guard binit K)).map
    (fun l => ⟨0, binit - sumC l, l⟩)

def runNodeNI (strongZero : Bool) (I : List Nat) (M K budget : Nat)
    (lanes : List (Nat × Nat)) : Bool :=
  let target := TARGET_FULL &&& M
  let ngoal := M ^^^ target
  let pairs := mkPairs M target (List.range NM)
  let m60 := 2 ^ pairs.length - 1
  let guard := packedGuard lanes.length
  let binit := packedBInit K lanes
  let inpw := mkInpwI I M target lanes
  checkNodeI I M target ngoal m60 guard binit K lanes inpw &&
    (rootsNI I M target K lanes).all
      (fun s => !noptN strongZero M target ngoal m60 guard K budget s.ls s.pz s.ws)

theorem avMI_all (M : Nat) : avMI INP_ALL M = avM M := rfl

theorem SubRefuteNI_all (M k budget : Nat) :
    SubRefuteNI INP_ALL M k budget ↔ SubRefuteN M k budget := Iff.rfl

theorem mkInpwI_all (M target : Nat) (lanes : List (Nat × Nat)) :
    mkInpwI INP_ALL M target lanes = mkInpw M target lanes := rfl

theorem checkNodeI_all (M target ngoal m60 guard binit K : Nat)
    (lanes : List (Nat × Nat)) (inpw : List W) :
    checkNodeI INP_ALL M target ngoal m60 guard binit K lanes inpw =
      checkNode M target ngoal m60 guard binit K lanes inpw := rfl

theorem rootsNI_all (M target K : Nat) (lanes : List (Nat × Nat)) :
    rootsNI INP_ALL M target K lanes = rootsN M target K lanes := rfl

theorem runNodeNI_all (strongZero : Bool) (M K budget : Nat)
    (lanes : List (Nat × Nat)) :
    runNodeNI strongZero INP_ALL M K budget lanes = runNodeN strongZero M K budget lanes := rfl

end PEqualNP.Research.NotBudgetSoundness
