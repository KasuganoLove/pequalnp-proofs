import I2047CriticalProjectionBase

namespace PEqualNP.Research.CriticalI2047
open PEqualNP.Outside.V_meta_125422__k13_aux
open PEqualNP.Research.NotBudgetSoundness
open PEqualNP.Research.RootProjection
open PEqualNP.Research.InputPermutation

set_option maxRecDepth 100000
set_option maxHeartbeats 0

def rowSwap : List (Nat × Nat) :=
  [(18,30),(19,31),(20,32),(21,33),(22,34),(23,35)]

theorem critical_row5
    (hcore : SubRefuteNI inputs cell gateCount notBudget) :
    SubRefuteNI inputs 1073741823 12 1 :=
  prove_nodeNI true inputs (lanes := [(801045487,12)])
    (ball_cons hcore ball_nil) (by decide +kernel)

theorem critical_row3
    (hcore : SubRefuteNI inputs cell gateCount notBudget) :
    SubRefuteNI inputs 68702961663 12 1 :=
  transportNI rowSwap (I := inputs) (J := inputs)
    (M := 68702961663) (M' := 1073741823)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (critical_row5 hcore)

theorem inputs_eq_inputSet : inputs = inputSet 2047 := by rfl

end PEqualNP.Research.CriticalI2047
