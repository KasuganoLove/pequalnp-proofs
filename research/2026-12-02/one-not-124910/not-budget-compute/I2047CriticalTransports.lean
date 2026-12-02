import BudgetInputPermutation
import MainRootLists
import EnvRestrictedI2007Subs

namespace PEqualNP.Research.CriticalI2047
open PEqualNP.Outside.V_meta_125422__k13_aux
open PEqualNP.Research.NotBudgetSoundness
open PEqualNP.Research.RootProjection
open PEqualNP.Research.InputPermutation

set_option maxRecDepth 100000
set_option maxHeartbeats 0

def rootInputs975 : List Nat := [47, 3008, 192512, 12320768, 17043521, 34087042, 68174084, 136348168]

def rootInputs983 : List Nat := [47, 3008, 192512, 788529152, 17043521, 34087042, 68174084, 136348168]

def rootInputs987 : List Nat := [47, 3008, 12320768, 788529152, 17043521, 34087042, 68174084, 136348168]

def rootInputs989 : List Nat := [47, 192512, 12320768, 788529152, 17043521, 34087042, 68174084, 136348168]

def rootInputs990 : List Nat := [3008, 192512, 12320768, 788529152, 17043521, 34087042, 68174084, 136348168]

def rootInputs991 : List Nat := [47, 3008, 192512, 12320768, 788529152, 17043521, 34087042, 68174084, 136348168]

def trianglePerm0 : List (Nat × Nat) := [(11,29),(9,27),(7,24),(19,26),(11,23),(9,21),(8,18),(7,20),(0,2),(0,1)]
theorem triangle0 : SubRefuteNI (inputSet 2045) 12061614 8 1 :=
  transportNI trianglePerm0 (I := inputSet 2045)
    (J := PEqualNP.Research.RestrictedI2007.ni_inputs)
    (M := 12061614) (M' := 766771245)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    PEqualNP.Research.RestrictedI2007.ni_13

def trianglePerm1 : List (Nat × Nat) := [(23,29),(21,27),(20,24),(18,26),(0,2)]
theorem triangle1 : SubRefuteNI (inputSet 2031) 766771245 8 1 :=
  transportNI trianglePerm1 (I := inputSet 2031)
    (J := PEqualNP.Research.RestrictedI2007.ni_inputs)
    (M := 766771245) (M' := 766771245)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    PEqualNP.Research.RestrictedI2007.ni_13

def trianglePerm2 : List (Nat × Nat) := [(18,19),(11,29),(9,27),(8,26),(7,24),(0,1)]
theorem triangle2 : SubRefuteNI (inputSet 2039) 12061614 8 1 :=
  transportNI trianglePerm2 (I := inputSet 2039)
    (J := PEqualNP.Research.RestrictedI2007.ni_inputs)
    (M := 12061614) (M' := 766771245)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    PEqualNP.Research.RestrictedI2007.ni_13

def trianglePerm3 : List (Nat × Nat) := [(24,27),(5,23),(3,18),(2,20),(0,21)]
theorem triangle3 : SubRefuteNI (inputSet 2046) 766771245 8 1 :=
  transportNI trianglePerm3 (I := inputSet 2046)
    (J := PEqualNP.Research.RestrictedI2007.ni_inputs)
    (M := 766771245) (M' := 766771245)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    PEqualNP.Research.RestrictedI2007.ni_13

theorem root989_refuted : RefutesInputN rootInputs989 801045487 11 1 :=
  input_refuted_of_projection (M' := 12061614) (threshold := 8)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (SubRefuteNI_of_avMI_subset (by decide +kernel) triangle0)
    (by decide +kernel)

theorem root975_refuted : RefutesInputN rootInputs975 801045487 11 1 :=
  input_refuted_of_projection (M' := 766771245) (threshold := 8)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (SubRefuteNI_of_avMI_subset (by decide +kernel) triangle1)
    (by decide +kernel)

theorem root983_refuted : RefutesInputN rootInputs983 801045487 11 1 :=
  input_refuted_of_projection (M' := 12061614) (threshold := 8)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (SubRefuteNI_of_avMI_subset (by decide +kernel) triangle2)
    (by decide +kernel)

theorem root990_refuted : RefutesInputN rootInputs990 801045487 11 1 :=
  input_refuted_of_projection (M' := 766771245) (threshold := 8)
    (by decide +kernel) (by decide +kernel) (by decide +kernel)
    (SubRefuteNI_of_avMI_subset (by decide +kernel) triangle3)
    (by decide +kernel)

def projectedInputs : List (List Nat) :=
  [rootInputs975, rootInputs983, rootInputs989, rootInputs990]

theorem projectedInputs_refuted : ∀ I ∈ projectedInputs,
    RefutesInputN I 801045487 11 1 :=
  ball_cons root975_refuted (ball_cons root983_refuted
    (ball_cons root989_refuted (ball_cons root990_refuted ball_nil)))

end PEqualNP.Research.CriticalI2047
