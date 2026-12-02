import BudgetInputTransport

namespace PEqualNP.Research.CompactionCheck3543

open PEqualNP.Outside.V_meta_125422__k13_aux

open PEqualNP.Research.NotBudgetSoundness

def ni_inputs : List Nat := [63, 4032, 258048, 1056964608, 1090785345, 2181570690, 4363141380, 17452565520, 34905131040]

abbrev S := SubRefuteNI ni_inputs
theorem p {M K B : Nat} {lanes : List (Nat × Nat)}
    (hL : ∀ q ∈ lanes, S q.1 (q.2 - 1) B)
    (h : runNodeNI true ni_inputs M K B lanes = true) : S M K B :=
  prove_nodeNI true ni_inputs hL h


set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem ni_0 : S 2359305 3 1 :=
  p (lanes := [])
    ball_nil (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem ni_1 : S 2396160 3 1 :=
  p (lanes := [])
    ball_nil (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem ni_2 : S 2621450 3 1 :=
  p (lanes := [])
    ball_nil (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem ni_3 : S 9663676425 3 1 :=
  p (lanes := [])
    ball_nil (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem ni_4 : S 3146508 4 1 :=
  p (lanes := [])
    ball_nil (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem ni_5 : S 3670912 4 1 :=
  p (lanes := [])
    ball_nil (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem ni_6 : S 15032386432 4 1 :=
  p (lanes := [])
    ball_nil (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem ni_7 : S 30064772864 4 1 :=
  p (lanes := [])
    ball_nil (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem ni_8 : S 16106128320 5 1 :=
  p (lanes := [(15032386432,5)])
    (ball_cons ni_6 ball_nil) (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem ni_9 : S 31138514752 5 1 :=
  p (lanes := [(30064772864,5)])
    (ball_cons ni_7 ball_nil) (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem ni_10 : S 2928651 7 1 :=
  p (lanes := [(2359305,4),(2396160,4),(2621450,4)])
    (ball_cons ni_0 (ball_cons ni_1 (ball_cons ni_2 ball_nil))) (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem ni_11 : S 3408717 6 1 :=
  p (lanes := [(2359305,4),(3146508,5)])
    (ball_cons ni_0 (ball_cons ni_4 ball_nil)) (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem ni_12 : S 3670926 7 1 :=
  p (lanes := [(2621450,4),(3146508,5),(3670912,5)])
    (ball_cons ni_2 (ball_cons ni_4 (ball_cons ni_5 ball_nil))) (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem ni_13 : S 13958644557 5 1 :=
  p (lanes := [])
    ball_nil (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem ni_14 : S 13958696973 5 1 :=
  p (lanes := [])
    ball_nil (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem ni_15 : S 13958697792 5 1 :=
  p (lanes := [])
    ball_nil (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem ni_16 : S 26843547225 5 1 :=
  p (lanes := [])
    ball_nil (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem ni_17 : S 30064772892 5 1 :=
  p (lanes := [])
    ball_nil (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem ni_18 : S 13958697805 7 1 :=
  p (lanes := [(13958644557,6),(13958696973,6),(13958697792,6)])
    (ball_cons ni_13 (ball_cons ni_14 (ball_cons ni_15 ball_nil))) (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem ni_19 : S 13962104845 6 1 :=
  p (lanes := [])
    ball_nil (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem ni_20 : S 30064887580 6 1 :=
  p (lanes := [(30064772892,6)])
    (ball_cons ni_17 ball_nil) (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem ni_21 : S 31138514781 7 1 :=
  p (lanes := [(13958644557,6),(26843547225,6),(30064772892,6)])
    (ball_cons ni_13 (ball_cons ni_16 (ball_cons ni_17 ball_nil))) (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem ni_22 : S 31138633536 6 1 :=
  p (lanes := [])
    ball_nil (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem ni_23 : S 13962105677 7 1 :=
  p (lanes := [(13958697805,8)])
    (ball_cons ni_18 ball_nil) (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem ni_24 : S 30072227612 6 1 :=
  p (lanes := [(30064887580,7)])
    (ball_cons ni_20 ball_nil) (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem ni_25 : S 31146116957 7 1 :=
  p (lanes := [(31138514781,8)])
    (ball_cons ni_21 ball_nil) (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem ni_26 : S 31146233885 7 1 :=
  p (lanes := [(13962104845,7)])
    (ball_cons ni_19 ball_nil) (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem ni_27 : S 31146235712 6 1 :=
  p (lanes := [(31138633536,7)])
    (ball_cons ni_22 ball_nil) (by decide +kernel)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem ni_28 : S 31146235741 9 1 :=
  p (lanes := [(30072227612,7),(31146235712,7),(13962105677,8),(31146116957,8),(31146233885,8)])
    (ball_cons ni_24 (ball_cons ni_27 (ball_cons ni_23 (ball_cons ni_25 (ball_cons ni_26 ball_nil))))) (by decide +kernel)

def ni_main_lanes : List (Nat × Nat) := [(2396160,4),(9663676425,4),(16106128320,6),(31138514752,6),(3408717,7),(2928651,8),(3670926,8),(31146235741,10)]
theorem ni_main_lanes_checked : ∀ p ∈ ni_main_lanes,
    S p.1 (p.2 - 1) 1 :=
  (ball_cons ni_1 (ball_cons ni_3 (ball_cons ni_8 (ball_cons ni_9 (ball_cons ni_11 (ball_cons ni_10 (ball_cons ni_12 (ball_cons ni_28 ball_nil))))))))

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem ni_main : S 33294251999 11 1 :=
  p ni_main_lanes_checked (by decide +kernel)

end PEqualNP.Research.CompactionCheck3543
