import I2047DirectChunksBase

namespace PEqualNP.Research.I2047MiddleA
open PEqualNP.Outside.V_meta_125422__k13_aux
open PEqualNP.Research.I2047DirectChunks

set_option maxRecDepth 100000
set_option maxHeartbeats 0

-- The original, already checked 482-call slice, with only its namespace changed.
theorem refuted :
    ((statesR_1_29.drop 13).take 13).all (PEqualNP.Research.I2047DirectChunks.refuted 9) = true := by
  decide +kernel

end PEqualNP.Research.I2047MiddleA
