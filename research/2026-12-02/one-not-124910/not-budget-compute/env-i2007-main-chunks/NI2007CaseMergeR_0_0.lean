import NI2007CaseBase
import NI2007CaseSliceR_0_0_0_6
import NI2007CaseSliceR_0_0_6_20

namespace PEqualNP.Research.NI2007Case
open PEqualNP.Outside.V_meta_125422__k13_aux
open PEqualNP.Research.NotBudgetCompute
open PEqualNP.Research.NotBudgetSoundness

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem lengthR_0_0 : statesR_0_0.length = 26 := by decide +kernel

theorem allR_0_0 : statesR_0_0.all (refuted 9) = true := by
  have tail_26 : (statesR_0_0.drop 26).all (refuted 9) = true :=
    all_drop_of_length_le statesR_0_0 (refuted 9) 26 (Nat.le_of_eq lengthR_0_0)
  have tail_6 : (statesR_0_0.drop 6).all (refuted 9) = true :=
    all_drop_take_merge statesR_0_0 (refuted 9) 6 20 sliceR_0_0_6_20 tail_26
  have tail_0 : (statesR_0_0.drop 0).all (refuted 9) = true :=
    all_drop_take_merge statesR_0_0 (refuted 9) 0 6 sliceR_0_0_0_6 tail_6
  simpa only [List.drop_zero] using tail_0

end PEqualNP.Research.NI2007Case
