import BudgetInputDefs
import BudgetExpand

namespace PEqualNP.Research.NotBudgetSoundness

open PEqualNP.Outside.V_meta_125422__k13_aux
open PEqualNP.Research.NotBudgetCompute

/- The same budget-tagged slice/expansion proof works for any initial inputs.
Establish the final interface symbolically, before instantiating cell masks. -/
theorem runNodeNI_eq_tagged (strongZero : Bool) (I : List Nat)
    (M K budget : Nat) (lanes : List (Nat × Nat)) :
    runNodeNI strongZero I M K budget lanes =
      (let target := TARGET_FULL &&& M
       let ngoal := M ^^^ target
       let m60 := 2 ^ (mkPairs M target (List.range NM)).length - 1
       let guard := packedGuard lanes.length
       checkNodeI I M target ngoal m60 guard (packedBInit K lanes) K lanes
           (mkInpwI I M target lanes) &&
         ((rootsNI I M target K lanes).map (fun s => (budget, s))).all
           (fun s => !noptN strongZero M target ngoal m60 guard
             K s.1 s.2.ls s.2.pz s.2.ws)) := by
  simp only [runNodeNI, List.all_map, Function.comp_def]

end PEqualNP.Research.NotBudgetSoundness
