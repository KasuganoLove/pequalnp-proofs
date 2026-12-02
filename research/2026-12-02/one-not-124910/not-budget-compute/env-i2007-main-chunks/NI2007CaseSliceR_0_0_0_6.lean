import NI2007CaseBase

namespace PEqualNP.Research.NI2007Case
open PEqualNP.Outside.V_meta_125422__k13_aux
open PEqualNP.Research.NotBudgetCompute
open PEqualNP.Research.NotBudgetSoundness

-- Native scheduling estimate: 630 calls, 17325 candidates.
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem sliceR_0_0_0_6 :
    ((statesR_0_0.drop 0).take 6).all (refuted 9) = true := by
  decide +kernel

end PEqualNP.Research.NI2007Case
