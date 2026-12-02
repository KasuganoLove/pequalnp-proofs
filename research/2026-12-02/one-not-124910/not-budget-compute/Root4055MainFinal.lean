import Root4055ScopedSubs
import Root4055MainBundle
import MainRootLists

namespace PEqualNP.Research.RestrictedI2007Col5
open PEqualNP.Research.NotBudgetSoundness
open PEqualNP.Research.RootProjection

set_option maxRecDepth 100000
set_option maxHeartbeats 0

theorem ni_root_lanes_checked :
    ∀ p ∈ PEqualNP.Research.Root4055Main.lanes,
      SubRefuteNI PEqualNP.Research.Root4055Main.inputs p.1 (p.2 - 1)
        PEqualNP.Research.Root4055Main.notBudget := by
  simpa only [PEqualNP.Research.Root4055Main.lanes,
    PEqualNP.Research.Root4055Main.inputs,
    PEqualNP.Research.Root4055Main.notBudget, ni_inputs, ni_main_lanes] using
    ni_main_lanes_checked

theorem ni_main : SubRefuteNI (inputSet 2007) 33814345695 12 1 :=
  SubRefuteNI_of_avMI_subset
    (I := inputSet 2007) (J := PEqualNP.Research.Root4055Main.inputs)
    (by decide +kernel)
    (PEqualNP.Research.Root4055Main.lowerBound ni_root_lanes_checked)

end PEqualNP.Research.RestrictedI2007Col5
