import EnvRestrictedI2007Subs
import NI2007CaseAll

namespace PEqualNP.Research.RestrictedI2007

open PEqualNP.Research.NotBudgetSoundness

theorem ni_main : SubRefuteNI ni_inputs 51266908207 11 1 :=
  PEqualNP.Research.NI2007Case.lowerBound ni_main_lanes_checked

end PEqualNP.Research.RestrictedI2007
