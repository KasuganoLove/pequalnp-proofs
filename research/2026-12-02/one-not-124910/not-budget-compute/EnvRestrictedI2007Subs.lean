import BudgetInputTransport
import I2007ScopedOld137

namespace PEqualNP.Research.RestrictedI2007
open PEqualNP.Outside.V_meta_125422__k13_aux
open PEqualNP.Research.NotBudgetSoundness

def ni_inputs : List Nat := [63, 4032, 258048, 1056964608, 1090785345, 2181570690, 4363141380, 8726282760, 17452565520]

theorem ni_inputs_sub : ni_inputs ⊆ INP_ALL := by decide +kernel

theorem ni_old137 : SubRefuteNI ni_inputs 50478379055 8 1 :=
  PEqualNP.Research.ScopedI2007Old137.ni_main

def ni_lanes_0 : List (Nat × Nat) := []
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem ni_0 : SubRefuteNI ni_inputs 1331200 3 1 :=
  prove_nodeNI true ni_inputs (lanes := ni_lanes_0)
    ball_nil (by decide +kernel)

def ni_lanes_1 : List (Nat × Nat) := []
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem ni_1 : SubRefuteNI ni_inputs 2359305 3 1 :=
  prove_nodeNI true ni_inputs (lanes := ni_lanes_1)
    ball_nil (by decide +kernel)

def ni_lanes_2 : List (Nat × Nat) := []
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem ni_2 : SubRefuteNI ni_inputs 2396160 3 1 :=
  prove_nodeNI true ni_inputs (lanes := ni_lanes_2)
    ball_nil (by decide +kernel)

def ni_lanes_3 : List (Nat × Nat) := []
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem ni_3 : SubRefuteNI ni_inputs 2621450 3 1 :=
  prove_nodeNI true ni_inputs (lanes := ni_lanes_3)
    ball_nil (by decide +kernel)

def ni_lanes_4 : List (Nat × Nat) := []
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem ni_4 : SubRefuteNI ni_inputs 85196800 3 1 :=
  prove_nodeNI true ni_inputs (lanes := ni_lanes_4)
    ball_nil (by decide +kernel)

def ni_lanes_5 : List (Nat × Nat) := []
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem ni_5 : SubRefuteNI ni_inputs 102236160 3 1 :=
  prove_nodeNI true ni_inputs (lanes := ni_lanes_5)
    ball_nil (by decide +kernel)

def ni_lanes_6 : List (Nat × Nat) := [(2359305,4),(2396160,4),(2621450,4)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem ni_6 : SubRefuteNI ni_inputs 2928651 6 1 :=
  prove_nodeNI true ni_inputs (lanes := ni_lanes_6)
    (ball_cons ni_1 (ball_cons ni_2 (ball_cons ni_3 ball_nil))) (by decide +kernel)

def ni_lanes_7 : List (Nat × Nat) := [(1331200,4),(85196800,4),(102236160,4)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem ni_7 : SubRefuteNI ni_inputs 119304192 6 1 :=
  prove_nodeNI true ni_inputs (lanes := ni_lanes_7)
    (ball_cons ni_0 (ball_cons ni_4 (ball_cons ni_5 ball_nil))) (by decide +kernel)

def ni_lanes_8 : List (Nat × Nat) := []
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem ni_8 : SubRefuteNI ni_inputs 749731884 5 1 :=
  prove_nodeNI true ni_inputs (lanes := ni_lanes_8)
    ball_nil (by decide +kernel)

def ni_lanes_9 : List (Nat × Nat) := []
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem ni_9 : SubRefuteNI ni_inputs 10383399 6 1 :=
  prove_nodeNI true ni_inputs (lanes := ni_lanes_9)
    ball_nil (by decide +kernel)

def ni_lanes_10 : List (Nat × Nat) := [(2928651,7)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem ni_10 : SubRefuteNI ni_inputs 11448363 6 1 :=
  prove_nodeNI true ni_inputs (lanes := ni_lanes_10)
    (ball_cons ni_6 ball_nil) (by decide +kernel)

def ni_lanes_11 : List (Nat × Nat) := [(119304192,7)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem ni_11 : SubRefuteNI ni_inputs 664694784 6 1 :=
  prove_nodeNI true ni_inputs (lanes := ni_lanes_11)
    (ball_cons ni_7 ball_nil) (by decide +kernel)

def ni_lanes_12 : List (Nat × Nat) := []
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem ni_12 : SubRefuteNI ni_inputs 732868608 6 1 :=
  prove_nodeNI true ni_inputs (lanes := ni_lanes_12)
    ball_nil (by decide +kernel)

def ni_lanes_13 : List (Nat × Nat) := [(749731884,6)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem ni_13 : SubRefuteNI ni_inputs 766771245 8 1 :=
  prove_nodeNI true ni_inputs (lanes := ni_lanes_13)
    (ball_cons ni_8 ball_nil) (by decide +kernel)

def ni_lanes_14 : List (Nat × Nat) := []
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem ni_14 : SubRefuteNI ni_inputs 766955520 7 1 :=
  prove_nodeNI true ni_inputs (lanes := ni_lanes_14)
    ball_nil (by decide +kernel)

def ni_lanes_15 : List (Nat × Nat) := [(749731884,6)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem ni_15 : SubRefuteNI ni_inputs 783810606 8 1 :=
  prove_nodeNI true ni_inputs (lanes := ni_lanes_15)
    (ball_cons ni_8 ball_nil) (by decide +kernel)

def ni_main_lanes : List (Nat × Nat) := [(766955520,8),(732868608,7),(11448363,7),(664694784,7),(10383399,7),(783810606,9),(766771245,9),(50478379055,9)]
theorem ni_main_lanes_checked : ∀ p ∈ ni_main_lanes,
    SubRefuteNI ni_inputs p.1 (p.2 - 1) 1 :=
  (ball_cons ni_14 (ball_cons ni_12 (ball_cons ni_10 (ball_cons ni_11 (ball_cons ni_9 (ball_cons ni_15 (ball_cons ni_13 (ball_cons ni_old137 ball_nil))))))))

end PEqualNP.Research.RestrictedI2007
