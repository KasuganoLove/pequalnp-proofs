import NI2007CaseBase

namespace PEqualNP.Research.NI2007Case
open PEqualNP.Outside.V_meta_125422__k13_aux
open PEqualNP.Research.NotBudgetCompute
open PEqualNP.Research.NotBudgetSoundness

-- Native scheduling estimate: 517 calls, 12241 candidates.
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem sliceR_0_16_11 :
    ((statesR_0.drop 16).take 11).all (refuted 10) = true := by
  decide +kernel

end PEqualNP.Research.NI2007Case
