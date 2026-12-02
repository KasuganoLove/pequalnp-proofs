import BudgetInputTransport

namespace PEqualNP.Research.RestrictedI3543

open PEqualNP.Outside.V_meta_125422__k13_aux

open PEqualNP.Research.NotBudgetSoundness

def ni_inputs : List Nat := [63, 4032, 258048, 1056964608, 1090785345, 2181570690, 4363141380, 17452565520, 34905131040]

def ni_lanes_0 : List (Nat × Nat) := []
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem ni_0 : SubRefuteNI ni_inputs 2359305 3 1 :=
  prove_nodeNI true ni_inputs (lanes := ni_lanes_0)
    ball_nil (by decide +kernel)

def ni_lanes_1 : List (Nat × Nat) := []
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem ni_1 : SubRefuteNI ni_inputs 2396160 3 1 :=
  prove_nodeNI true ni_inputs (lanes := ni_lanes_1)
    ball_nil (by decide +kernel)

def ni_lanes_2 : List (Nat × Nat) := []
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem ni_2 : SubRefuteNI ni_inputs 2621450 3 1 :=
  prove_nodeNI true ni_inputs (lanes := ni_lanes_2)
    ball_nil (by decide +kernel)

def ni_lanes_3 : List (Nat × Nat) := []
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem ni_3 : SubRefuteNI ni_inputs 9663676425 3 1 :=
  prove_nodeNI true ni_inputs (lanes := ni_lanes_3)
    ball_nil (by decide +kernel)

def ni_lanes_4 : List (Nat × Nat) := []
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem ni_4 : SubRefuteNI ni_inputs 3146508 4 1 :=
  prove_nodeNI true ni_inputs (lanes := ni_lanes_4)
    ball_nil (by decide +kernel)

def ni_lanes_5 : List (Nat × Nat) := []
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem ni_5 : SubRefuteNI ni_inputs 3670912 4 1 :=
  prove_nodeNI true ni_inputs (lanes := ni_lanes_5)
    ball_nil (by decide +kernel)

def ni_lanes_6 : List (Nat × Nat) := []
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem ni_6 : SubRefuteNI ni_inputs 15032386432 4 1 :=
  prove_nodeNI true ni_inputs (lanes := ni_lanes_6)
    ball_nil (by decide +kernel)

def ni_lanes_7 : List (Nat × Nat) := []
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem ni_7 : SubRefuteNI ni_inputs 30064772864 4 1 :=
  prove_nodeNI true ni_inputs (lanes := ni_lanes_7)
    ball_nil (by decide +kernel)

def ni_lanes_8 : List (Nat × Nat) := [(15032386432,5)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem ni_8 : SubRefuteNI ni_inputs 16106128320 5 1 :=
  prove_nodeNI true ni_inputs (lanes := ni_lanes_8)
    (ball_cons ni_6 ball_nil) (by decide +kernel)

def ni_lanes_9 : List (Nat × Nat) := [(30064772864,5)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem ni_9 : SubRefuteNI ni_inputs 31138514752 5 1 :=
  prove_nodeNI true ni_inputs (lanes := ni_lanes_9)
    (ball_cons ni_7 ball_nil) (by decide +kernel)

def ni_lanes_10 : List (Nat × Nat) := [(2359305,4),(2396160,4),(2621450,4)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem ni_10 : SubRefuteNI ni_inputs 2928651 7 1 :=
  prove_nodeNI true ni_inputs (lanes := ni_lanes_10)
    (ball_cons ni_0 (ball_cons ni_1 (ball_cons ni_2 ball_nil))) (by decide +kernel)

def ni_lanes_11 : List (Nat × Nat) := [(2359305,4),(3146508,5)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem ni_11 : SubRefuteNI ni_inputs 3408717 6 1 :=
  prove_nodeNI true ni_inputs (lanes := ni_lanes_11)
    (ball_cons ni_0 (ball_cons ni_4 ball_nil)) (by decide +kernel)

def ni_lanes_12 : List (Nat × Nat) := [(2621450,4),(3146508,5),(3670912,5)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem ni_12 : SubRefuteNI ni_inputs 3670926 7 1 :=
  prove_nodeNI true ni_inputs (lanes := ni_lanes_12)
    (ball_cons ni_2 (ball_cons ni_4 (ball_cons ni_5 ball_nil))) (by decide +kernel)

def ni_lanes_13 : List (Nat × Nat) := []
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem ni_13 : SubRefuteNI ni_inputs 13958644557 5 1 :=
  prove_nodeNI true ni_inputs (lanes := ni_lanes_13)
    ball_nil (by decide +kernel)

def ni_lanes_14 : List (Nat × Nat) := []
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem ni_14 : SubRefuteNI ni_inputs 13958696973 5 1 :=
  prove_nodeNI true ni_inputs (lanes := ni_lanes_14)
    ball_nil (by decide +kernel)

def ni_lanes_15 : List (Nat × Nat) := []
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem ni_15 : SubRefuteNI ni_inputs 13958697792 5 1 :=
  prove_nodeNI true ni_inputs (lanes := ni_lanes_15)
    ball_nil (by decide +kernel)

def ni_lanes_16 : List (Nat × Nat) := []
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem ni_16 : SubRefuteNI ni_inputs 26843547225 5 1 :=
  prove_nodeNI true ni_inputs (lanes := ni_lanes_16)
    ball_nil (by decide +kernel)

def ni_lanes_17 : List (Nat × Nat) := []
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem ni_17 : SubRefuteNI ni_inputs 30064772892 5 1 :=
  prove_nodeNI true ni_inputs (lanes := ni_lanes_17)
    ball_nil (by decide +kernel)

def ni_lanes_18 : List (Nat × Nat) := [(13958644557,6),(13958696973,6),(13958697792,6)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem ni_18 : SubRefuteNI ni_inputs 13958697805 7 1 :=
  prove_nodeNI true ni_inputs (lanes := ni_lanes_18)
    (ball_cons ni_13 (ball_cons ni_14 (ball_cons ni_15 ball_nil))) (by decide +kernel)

def ni_lanes_19 : List (Nat × Nat) := []
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem ni_19 : SubRefuteNI ni_inputs 13962104845 6 1 :=
  prove_nodeNI true ni_inputs (lanes := ni_lanes_19)
    ball_nil (by decide +kernel)

def ni_lanes_20 : List (Nat × Nat) := [(30064772892,6)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem ni_20 : SubRefuteNI ni_inputs 30064887580 6 1 :=
  prove_nodeNI true ni_inputs (lanes := ni_lanes_20)
    (ball_cons ni_17 ball_nil) (by decide +kernel)

def ni_lanes_21 : List (Nat × Nat) := [(13958644557,6),(26843547225,6),(30064772892,6)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem ni_21 : SubRefuteNI ni_inputs 31138514781 7 1 :=
  prove_nodeNI true ni_inputs (lanes := ni_lanes_21)
    (ball_cons ni_13 (ball_cons ni_16 (ball_cons ni_17 ball_nil))) (by decide +kernel)

def ni_lanes_22 : List (Nat × Nat) := []
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem ni_22 : SubRefuteNI ni_inputs 31138633536 6 1 :=
  prove_nodeNI true ni_inputs (lanes := ni_lanes_22)
    ball_nil (by decide +kernel)

def ni_lanes_23 : List (Nat × Nat) := [(13958697805,8)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem ni_23 : SubRefuteNI ni_inputs 13962105677 7 1 :=
  prove_nodeNI true ni_inputs (lanes := ni_lanes_23)
    (ball_cons ni_18 ball_nil) (by decide +kernel)

def ni_lanes_24 : List (Nat × Nat) := [(30064887580,7)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem ni_24 : SubRefuteNI ni_inputs 30072227612 6 1 :=
  prove_nodeNI true ni_inputs (lanes := ni_lanes_24)
    (ball_cons ni_20 ball_nil) (by decide +kernel)

def ni_lanes_25 : List (Nat × Nat) := [(31138514781,8)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem ni_25 : SubRefuteNI ni_inputs 31146116957 7 1 :=
  prove_nodeNI true ni_inputs (lanes := ni_lanes_25)
    (ball_cons ni_21 ball_nil) (by decide +kernel)

def ni_lanes_26 : List (Nat × Nat) := [(13962104845,7)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem ni_26 : SubRefuteNI ni_inputs 31146233885 7 1 :=
  prove_nodeNI true ni_inputs (lanes := ni_lanes_26)
    (ball_cons ni_19 ball_nil) (by decide +kernel)

def ni_lanes_27 : List (Nat × Nat) := [(31138633536,7)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem ni_27 : SubRefuteNI ni_inputs 31146235712 6 1 :=
  prove_nodeNI true ni_inputs (lanes := ni_lanes_27)
    (ball_cons ni_22 ball_nil) (by decide +kernel)

def ni_lanes_28 : List (Nat × Nat) := [(30072227612,7),(31146235712,7),(13962105677,8),(31146116957,8),(31146233885,8)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem ni_28 : SubRefuteNI ni_inputs 31146235741 9 1 :=
  prove_nodeNI true ni_inputs (lanes := ni_lanes_28)
    (ball_cons ni_24 (ball_cons ni_27 (ball_cons ni_23 (ball_cons ni_25 (ball_cons ni_26 ball_nil))))) (by decide +kernel)

def ni_main_lanes : List (Nat × Nat) := [(2396160,4),(9663676425,4),(16106128320,6),(31138514752,6),(3408717,7),(2928651,8),(3670926,8),(31146235741,10)]
theorem ni_main_lanes_checked : ∀ p ∈ ni_main_lanes,
    SubRefuteNI ni_inputs p.1 (p.2 - 1) 1 :=
  (ball_cons ni_1 (ball_cons ni_3 (ball_cons ni_8 (ball_cons ni_9 (ball_cons ni_11 (ball_cons ni_10 (ball_cons ni_12 (ball_cons ni_28 ball_nil))))))))

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem ni_main : SubRefuteNI ni_inputs 33294251999 11 1 :=
  prove_nodeNI true ni_inputs ni_main_lanes_checked (by decide +kernel)

end PEqualNP.Research.RestrictedI3543
