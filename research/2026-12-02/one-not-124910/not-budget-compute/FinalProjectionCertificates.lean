import TenProjectionCertificates
import I2047CriticalFinal
import EnvBudget95Bundle
import Root4055MainFinal

namespace PEqualNP.Research.RootProjection
open PEqualNP.Outside.V_meta_125422__k13_aux
open PEqualNP.Research.NotBudgetSoundness

theorem projection_certificates_checked :
    ∀ c ∈ mainProjectionCertificates, ProjectionValid c := by
  have hbudget : SubRefuteNI (inputSet 4095) 16106189775 9 1 := by
    rw [show inputSet 4095 = Budget95.b95_inputs by decide +kernel]
    exact Budget95.b95_main
  exact projection_certificates_of_remaining hbudget
    CriticalI2047.row5_refuted CriticalI2047.row3_refuted
    RestrictedI2007Col5.ni_main

theorem no_thirteen_with_one_not : SubRefuteN CELL_FULL 13 1 :=
  main_refuted_of_projection_certificates projection_certificates_checked

end PEqualNP.Research.RootProjection
