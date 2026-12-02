import MainProjectionCertificates
import BudgetInputPermutation
import EnvRestrictedI2007Case
import OfficialRestrictedI3927
import OfficialRestrictedI3543
import RootSmallCertificates

namespace PEqualNP.Research.RootProjection
open PEqualNP.Outside.V_meta_125422__k13_aux
open PEqualNP.Research.NotBudgetSoundness
open PEqualNP.Research.InputPermutation

theorem projectionValid_of_lower {I : List Nat} {inputMask M K : Nat}
    (hI : inputSet inputMask = I) (h : SubRefuteNI I M K 1) :
    ProjectionValid ⟨inputMask, M, K⟩ := by
  change SubRefuteNI (inputSet inputMask) M K 1
  rw [hI]
  exact h

theorem projected_2007 : ProjectionValid ⟨2007, 51266908207, 11⟩ :=
  projectionValid_of_lower (by decide +kernel) RestrictedI2007.ni_main

theorem projected_4079 : ProjectionValid ⟨4079, 16357847055, 9⟩ :=
  projectionValid_of_lower (by decide +kernel) RootSmallI4079.ni_main

theorem projected_3071 : ProjectionValid ⟨3071, 31138633565, 9⟩ :=
  projectionValid_of_lower (by decide +kernel) RootSmallI3071.ni_main

theorem projected_3063 : ProjectionValid ⟨3063, 7604061, 8⟩ :=
  projectionValid_of_lower (by decide +kernel) RootSmallI3063.ni_main

theorem projected_3055 : ProjectionValid ⟨3055, 25081939415, 9⟩ :=
  projectionValid_of_lower (by decide +kernel) RootSmallI3055.ni_main

theorem projected_3991 : ProjectionValid ⟨3991, 31146235741, 10⟩ :=
  projectionValid_of_lower (by decide +kernel) RootSmallI3991.ni_main

theorem projected_3927 : ProjectionValid ⟨3927, 16361780175, 11⟩ :=
  projectionValid_of_lower (by decide +kernel) RestrictedI3927.ni_main

theorem projected_3799 : ProjectionValid ⟨3799, 16110121935, 10⟩ :=
  projectionValid_of_lower (by decide +kernel) RootSmallI3799.ni_main

theorem projected_3543 : ProjectionValid ⟨3543, 33294251999, 11⟩ :=
  projectionValid_of_lower (by decide +kernel) RestrictedI3543.ni_main

theorem projected_3031 : ProjectionValid ⟨3031, 31146235741, 10⟩ :=
  projectionValid_of_lower (by decide +kernel) RootSmallI3031.ni_main

theorem budget95_mirror
    (h : SubRefuteNI (inputSet 4095) 16106189775 9 1) :
    SubRefuteNI (inputSet 4095) 3994575 9 1 :=
  transportNI [(18,30),(19,31),(20,32),(21,33),(22,34),(23,35)]
    (by decide +kernel) (by decide +kernel) (by decide +kernel) h

theorem projection_certificates_of_remaining
    (hbudget : SubRefuteNI (inputSet 4095) 16106189775 9 1)
    (hrow5 : SubRefuteNI (inputSet 2047) 1073741823 12 1)
    (hrow3 : SubRefuteNI (inputSet 2047) 68702961663 12 1)
    (hdeletez : SubRefuteNI (inputSet 2007) 33814345695 12 1) :
    ∀ c ∈ mainProjectionCertificates, ProjectionValid c :=
  ball_cons hbudget (ball_cons (budget95_mirror hbudget)
    (ball_cons projected_2007 (ball_cons projected_4079
      (ball_cons projected_3071 (ball_cons hrow5
        (ball_cons projected_3063 (ball_cons projected_3055
          (ball_cons hrow3 (ball_cons projected_3991
            (ball_cons projected_3927 (ball_cons projected_3799
              (ball_cons projected_3543 (ball_cons projected_3031
                (ball_cons hdeletez ball_nil))))))))))))))

end PEqualNP.Research.RootProjection
