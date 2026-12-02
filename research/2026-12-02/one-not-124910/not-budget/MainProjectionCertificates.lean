import ProjectionCertificates

namespace PEqualNP.Research.RootProjection
open PEqualNP.Outside.V_meta_125422__k13_aux
open PEqualNP.Research.NotBudgetSoundness

def mainProjectionCertificates : List ProjectionCertificate := [
  ⟨4095, 16106189775, 9⟩,
  ⟨4095, 3994575, 9⟩,
  ⟨2007, 51266908207, 11⟩,
  ⟨4079, 16357847055, 9⟩,
  ⟨3071, 31138633565, 9⟩,
  ⟨2047, 1073741823, 12⟩,
  ⟨3063, 7604061, 8⟩,
  ⟨3055, 25081939415, 9⟩,
  ⟨2015, 51254587439, 10⟩,
  ⟨3991, 31146235741, 10⟩,
  ⟨3927, 16361780175, 11⟩,
  ⟨3799, 16110121935, 10⟩,
  ⟨3543, 33294251999, 11⟩,
  ⟨3031, 31146235741, 10⟩,
  ⟨2007, 33814345695, 12⟩]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 200000000 in
theorem mainProjectionCoverage : mainInputMasks.all
    (fun mask => mainProjectionCertificates.any (checkProjection mask)) = true := by
  decide +kernel

theorem main_refuted_of_projection_certificates
    (hvalid : ∀ c ∈ mainProjectionCertificates, ProjectionValid c) :
    SubRefuteN CELL_FULL 13 1 :=
  main_refuted_of_certificates mainProjectionCertificates hvalid mainProjectionCoverage

end PEqualNP.Research.RootProjection
