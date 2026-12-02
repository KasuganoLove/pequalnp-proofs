import NI2007CaseBase
import NI2007CaseLiftR_0_0
import NI2007CaseSliceR_0_1_2
import NI2007CaseSliceR_0_3_1
import NI2007CaseSliceR_0_4_4
import NI2007CaseLiftR_0_8
import NI2007CaseSliceR_0_9_1
import NI2007CaseSliceR_0_10_4
import NI2007CaseSliceR_0_14_2
import NI2007CaseSliceR_0_16_11

namespace PEqualNP.Research.NI2007Case
open PEqualNP.Outside.V_meta_125422__k13_aux
open PEqualNP.Research.NotBudgetCompute
open PEqualNP.Research.NotBudgetSoundness

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem lengthR_0 : statesR_0.length = 27 := by decide +kernel

theorem allR_0 : statesR_0.all (refuted 10) = true := by
  have tail_27 : (statesR_0.drop 27).all (refuted 10) = true :=
    all_drop_of_length_le statesR_0 (refuted 10) 27 (Nat.le_of_eq lengthR_0)
  have tail_16 : (statesR_0.drop 16).all (refuted 10) = true :=
    all_drop_take_merge statesR_0 (refuted 10) 16 11 sliceR_0_16_11 tail_27
  have tail_14 : (statesR_0.drop 14).all (refuted 10) = true :=
    all_drop_take_merge statesR_0 (refuted 10) 14 2 sliceR_0_14_2 tail_16
  have tail_10 : (statesR_0.drop 10).all (refuted 10) = true :=
    all_drop_take_merge statesR_0 (refuted 10) 10 4 sliceR_0_10_4 tail_14
  have tail_9 : (statesR_0.drop 9).all (refuted 10) = true :=
    all_drop_take_merge statesR_0 (refuted 10) 9 1 sliceR_0_9_1 tail_10
  have tail_8 : (statesR_0.drop 8).all (refuted 10) = true :=
    all_drop_take_merge statesR_0 (refuted 10) 8 1 liftR_0_8 tail_9
  have tail_4 : (statesR_0.drop 4).all (refuted 10) = true :=
    all_drop_take_merge statesR_0 (refuted 10) 4 4 sliceR_0_4_4 tail_8
  have tail_3 : (statesR_0.drop 3).all (refuted 10) = true :=
    all_drop_take_merge statesR_0 (refuted 10) 3 1 sliceR_0_3_1 tail_4
  have tail_1 : (statesR_0.drop 1).all (refuted 10) = true :=
    all_drop_take_merge statesR_0 (refuted 10) 1 2 sliceR_0_1_2 tail_3
  have tail_0 : (statesR_0.drop 0).all (refuted 10) = true :=
    all_drop_take_merge statesR_0 (refuted 10) 0 1 liftR_0_0 tail_1
  simpa only [List.drop_zero] using tail_0

end PEqualNP.Research.NI2007Case
