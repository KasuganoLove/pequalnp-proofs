import NI2007CaseBase
import NI2007CaseSliceR_0_8_0_8
import NI2007CaseSliceR_0_8_8_16

namespace PEqualNP.Research.NI2007Case
open PEqualNP.Outside.V_meta_125422__k13_aux
open PEqualNP.Research.NotBudgetCompute
open PEqualNP.Research.NotBudgetSoundness

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem lengthR_0_8 : statesR_0_8.length = 24 := by decide +kernel

theorem allR_0_8 : statesR_0_8.all (refuted 9) = true := by
  have tail_24 : (statesR_0_8.drop 24).all (refuted 9) = true :=
    all_drop_of_length_le statesR_0_8 (refuted 9) 24 (Nat.le_of_eq lengthR_0_8)
  have tail_8 : (statesR_0_8.drop 8).all (refuted 9) = true :=
    all_drop_take_merge statesR_0_8 (refuted 9) 8 16 sliceR_0_8_8_16 tail_24
  have tail_0 : (statesR_0_8.drop 0).all (refuted 9) = true :=
    all_drop_take_merge statesR_0_8 (refuted 9) 0 8 sliceR_0_8_0_8 tail_8
  simpa only [List.drop_zero] using tail_0

end PEqualNP.Research.NI2007Case
