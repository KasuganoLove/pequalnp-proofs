import NI2007CaseBase
import NI2007CaseMergeR_0

namespace PEqualNP.Research.NI2007Case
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

end PEqualNP.Research.NI2007Case
