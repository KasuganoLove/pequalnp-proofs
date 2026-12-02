import I2047TopProjection
import I2047CriticalSubs
import I2047SelectedBundle

namespace PEqualNP.Research.CriticalI2047
open PEqualNP.Research.NotBudgetSoundness
open PEqualNP.Research.RootProjection

set_option maxRecDepth 100000
set_option maxHeartbeats 0

theorem critical_lanes_checked : ∀ p ∈ lanes,
    SubRefuteNI inputs p.1 (p.2 - 1) notBudget := by
  simpa only [lanes, inputs, notBudget,
    PEqualNP.Research.RestrictedI2047.ni_main_lanes,
    PEqualNP.Research.RestrictedI2047.ni_inputs] using
    PEqualNP.Research.RestrictedI2047.ni_main_lanes_checked

theorem selectedStates_eq_chunks : selectedStates =
    PEqualNP.Research.I2047DirectChunks.selectedStates := by rfl

theorem taggedRefuted_eq_chunks : taggedRefuted =
    PEqualNP.Research.I2047DirectChunks.refuted
      PEqualNP.Research.I2047DirectChunks.gateCount := by
  funext s
  rfl

theorem critical_direct_checked : selectedStates.all taggedRefuted = true :=
  (congrArg₂ (fun xs f => List.all xs f)
    selectedStates_eq_chunks taggedRefuted_eq_chunks).trans
      PEqualNP.Research.I2047DirectChunks.selectedRootsRefuted

theorem core_refuted : SubRefuteNI inputs cell gateCount notBudget :=
  critical_refuted_of_direct critical_lanes_checked critical_direct_checked

theorem row5_refuted : SubRefuteNI (inputSet 2047) 1073741823 12 1 := by
  have h := critical_row5 core_refuted
  rw [inputs_eq_inputSet] at h
  exact h

theorem row3_refuted : SubRefuteNI (inputSet 2047) 68702961663 12 1 := by
  have h := critical_row3 core_refuted
  rw [inputs_eq_inputSet] at h
  exact h

end PEqualNP.Research.CriticalI2047
