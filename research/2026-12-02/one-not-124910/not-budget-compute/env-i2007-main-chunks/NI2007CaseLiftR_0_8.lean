import NI2007CaseBase
import NI2007CaseMergeR_0_8

namespace PEqualNP.Research.NI2007Case
open PEqualNP.Outside.V_meta_125422__k13_aux
open PEqualNP.Research.NotBudgetCompute
open PEqualNP.Research.NotBudgetSoundness

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem nonGoalR_0_8 :
    ((statesR_0.drop 8).take 1).all notGoal = true := by decide +kernel

theorem liftR_0_8 : ((statesR_0.drop 8).take 1).all (refuted 10) = true := by
  exact expand_refuteN true cell target ngoal m60 guard 7
    ((statesR_0.drop 8).take 1) nonGoalR_0_8 allR_0_8

end PEqualNP.Research.NI2007Case
