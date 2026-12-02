import BudgetInputTransport

namespace PEqualNP.Research.ScopedI2007Old137

open PEqualNP.Outside.V_meta_125422__k13_aux

open PEqualNP.Research.NotBudgetSoundness

def ni_inputs : List Nat := [63, 4032, 258048, 1056964608, 1090785345, 2181570690, 4363141380, 8726282760, 17452565520]

def ni_main_lanes : List (Nat × Nat) := []
theorem ni_main_lanes_checked : ∀ p ∈ ni_main_lanes,
    SubRefuteNI ni_inputs p.1 (p.2 - 1) 1 :=
  ball_nil

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem ni_main : SubRefuteNI ni_inputs 50478379055 8 1 :=
  prove_nodeNI true ni_inputs ni_main_lanes_checked (by decide +kernel)

end PEqualNP.Research.ScopedI2007Old137
