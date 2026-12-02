import InputRootProjection

namespace PEqualNP.Research.RootProjection
open PEqualNP.Outside.V_meta_125422__k13_aux
open PEqualNP.Research.NotBudgetCompute
open PEqualNP.Research.NotBudgetSoundness

def inputSet (mask : Nat) : List Nat :=
  (INP_ALL.zipIdx.filter (fun p => mask.testBit p.2)).map Prod.fst

def mainInputMasks : List Nat := [2007, 2015, 2031, 2039, 2043, 2045, 2046, 2047, 3031, 3039, 3055, 3063, 3067, 3069, 3070, 3071, 3543, 3551, 3567, 3575, 3579, 3581, 3582, 3583, 3799, 3807, 3823, 3831, 3835, 3837, 3838, 3839, 3927, 3935, 3951, 3959, 3963, 3965, 3966, 3967, 3991, 3999, 4015, 4023, 4027, 4029, 4030, 4031, 4055, 4063, 4079, 4087, 4091, 4093, 4094, 4095]

def mainInputSets : List (List Nat) := mainInputMasks.map inputSet

set_option maxRecDepth 100000 in
set_option maxHeartbeats 200000000 in
theorem mainRoot_check : checkRootNode CELL_FULL 13 [] = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 200000000 in
theorem mainRoots_covered :
    (rootsN CELL_FULL (TARGET_FULL &&& CELL_FULL) 13 []).all
      (fun s => mainInputSets.contains (s.ws.map W.tt)) = true := by
  decide +kernel

theorem main_refuted_of_inputs
    (hI : ∀ I ∈ mainInputSets, RefutesInputN I CELL_FULL 13 1) :
    SubRefuteN CELL_FULL 13 1 :=
  buildN_refuted_of_input_obligations mainRoot_check
    (by intro p hp; simp at hp) mainRoots_covered hI

end PEqualNP.Research.RootProjection
