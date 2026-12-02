import NI2007CaseBase
import NI2007CaseLiftR_0

namespace PEqualNP.Research.NI2007Case
open PEqualNP.Outside.V_meta_125422__k13_aux
open PEqualNP.Research.NotBudgetCompute
open PEqualNP.Research.NotBudgetSoundness

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem lengthR : statesR.length = 1 := by decide +kernel

theorem allR : statesR.all (refuted 11) = true := by
  have tail_1 : (statesR.drop 1).all (refuted 11) = true :=
    all_drop_of_length_le statesR (refuted 11) 1 (Nat.le_of_eq lengthR)
  have tail_0 : (statesR.drop 0).all (refuted 11) = true :=
    all_drop_take_merge statesR (refuted 11) 0 1 liftR_0 tail_1
  simpa only [List.drop_zero] using tail_0

end PEqualNP.Research.NI2007Case
