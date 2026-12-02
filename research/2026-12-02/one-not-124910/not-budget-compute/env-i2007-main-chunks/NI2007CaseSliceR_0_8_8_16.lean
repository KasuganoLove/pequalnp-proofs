import NI2007CaseBase

namespace PEqualNP.Research.NI2007Case
open PEqualNP.Outside.V_meta_125422__k13_aux
open PEqualNP.Research.NotBudgetCompute
open PEqualNP.Research.NotBudgetSoundness

-- Native scheduling estimate: 247 calls, 7049 candidates.
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem sliceR_0_8_8_16 :
    ((statesR_0_8.drop 8).take 16).all (refuted 9) = true := by
  decide +kernel

end PEqualNP.Research.NI2007Case
