import MainRootLists

namespace PEqualNP.Research.RootProjection
open PEqualNP.Outside.V_meta_125422__k13_aux
open PEqualNP.Research.NotBudgetSoundness

structure ProjectionCertificate where
  inputMask : Nat
  cell : Nat
  gates : Nat

def ProjectionValid (c : ProjectionCertificate) : Prop :=
  SubRefuteNI (inputSet c.inputMask) c.cell c.gates 1

def checkProjection (mask : Nat) (c : ProjectionCertificate) : Bool :=
  decide (c.cell &&& CELL_FULL = c.cell ∧
    TARGET_FULL &&& c.cell ≠ 0 ∧ TARGET_FULL &&& c.cell ≠ c.cell ∧
    avMI (inputSet mask) c.cell ⊆ avMI (inputSet c.inputMask) c.cell ∧
    13 ≤ c.gates + ((inputSet mask).toFinset.filter
      (fun w => isFlatOn c.cell w = true)).card)

theorem refute_input_of_certificate (mask : Nat) (c : ProjectionCertificate)
    (hcheck : checkProjection mask c = true) (hvalid : ProjectionValid c) :
    RefutesInputN (inputSet mask) CELL_FULL 13 1 := by
  obtain ⟨hsub, ht0, ht1, hcover, hcut⟩ := of_decide_eq_true hcheck
  exact input_refuted_of_projection hsub ht0 ht1
    (SubRefuteNI_of_avMI_subset hcover hvalid) hcut

theorem main_refuted_of_certificates (certificates : List ProjectionCertificate)
    (hvalid : ∀ c ∈ certificates, ProjectionValid c)
    (hcover : mainInputMasks.all
      (fun mask => certificates.any (checkProjection mask)) = true) :
    SubRefuteN CELL_FULL 13 1 := by
  apply main_refuted_of_inputs
  intro I hI
  change I ∈ mainInputMasks.map inputSet at hI
  obtain ⟨mask, hm, rfl⟩ := List.mem_map.mp hI
  have hsome := List.all_eq_true.mp hcover mask hm
  obtain ⟨c, hc, hcheck⟩ := List.any_eq_true.mp hsome
  exact refute_input_of_certificate mask c hcheck (hvalid c hc)

end PEqualNP.Research.RootProjection
