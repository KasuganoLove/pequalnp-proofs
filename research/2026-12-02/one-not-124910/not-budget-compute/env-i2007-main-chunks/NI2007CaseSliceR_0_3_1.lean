import NI2007CaseBase

namespace PEqualNP.Research.NI2007Case
open PEqualNP.Outside.V_meta_125422__k13_aux
open PEqualNP.Research.NotBudgetCompute
open PEqualNP.Research.NotBudgetSoundness

-- Native scheduling estimate: 522 calls, 15289 candidates.
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem sliceR_0_3_1 :
    ((statesR_0.drop 3).take 1).all (refuted 10) = true := by
  decide +kernel

end PEqualNP.Research.NI2007Case
