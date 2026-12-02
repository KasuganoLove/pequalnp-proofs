import NI2007CaseBase
import NI2007CaseMergeR

namespace PEqualNP.Research.NI2007Case
open PEqualNP.Outside.V_meta_125422__k13_aux
open PEqualNP.Research.NotBudgetCompute
open PEqualNP.Research.NotBudgetSoundness

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem nodeParameters :
    checkNodeI inputs cell target ngoal m60 guard (packedBInit gateCount lanes)
      gateCount lanes (mkInpwI inputs cell target lanes) = true := by
  decide +kernel

set_option maxRecDepth 100000 in
theorem refutedNode : runNodeNI true inputs cell gateCount notBudget lanes = true := by
  have hr : statesR.all (refuted gateCount) = true := by
    simpa only [gateCount] using allR
  have hc := nodeParameters
  dsimp only [statesR, refuted, target, ngoal, m60, guard] at hr hc
  have hf : refuted gateCount = (fun s : Nat × St =>
      !noptN true cell (TARGET_FULL &&& cell) (cell ^^^ (TARGET_FULL &&& cell))
        (2 ^ (mkPairs cell (TARGET_FULL &&& cell) (List.range NM)).length - 1)
        (packedGuard lanes.length) gateCount s.1 s.2.ls s.2.pz s.2.ws) := by
    funext s
    simp only [refuted, target, ngoal, m60, guard]
  rw [hf] at hr
  rw [runNodeNI_eq_tagged]
  simp only [Bool.and_eq_true]
  exact ⟨hc, hr⟩

theorem lowerBound
    (hL : ∀ p ∈ lanes, SubRefuteNI inputs p.1 (p.2 - 1) notBudget) :
    SubRefuteNI inputs cell gateCount notBudget :=
  prove_nodeNI true inputs hL refutedNode

end PEqualNP.Research.NI2007Case
