import BudgetExpand

namespace PEqualNP.Research.NotBudgetSoundness

open PEqualNP.Outside.V_meta_125422__k13_aux
open PEqualNP.Research.NotBudgetCompute

/- Establish the runNodeN interface before instantiating its numeric arguments.
This avoids asking definitional equality to normalize a concrete search while
changing a goal from runNodeN to its component checks. -/
theorem runNodeN_eq_tagged (strongZero : Bool) (M K budget : Nat)
    (lanes : List (Nat × Nat)) :
    runNodeN strongZero M K budget lanes =
      (let target := TARGET_FULL &&& M
       let ngoal := M ^^^ target
       let m60 := 2 ^ (mkPairs M target (List.range NM)).length - 1
       let guard := packedGuard lanes.length
       checkNode M target ngoal m60 guard (packedBInit K lanes) K lanes
           (mkInpw M target lanes) &&
         ((rootsN M target K lanes).map (fun s => (budget, s))).all
           (fun s => !noptN strongZero M target ngoal m60 guard
             K s.1 s.2.ls s.2.pz s.2.ws)) := by
  simp only [runNodeN, List.all_map, Function.comp_def]

end PEqualNP.Research.NotBudgetSoundness
