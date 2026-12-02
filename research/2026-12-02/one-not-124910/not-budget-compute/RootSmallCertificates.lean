import BudgetInputTransport


namespace PEqualNP.Research.RootSmallI3031

open PEqualNP.Outside.V_meta_125422__k13_aux

open PEqualNP.Research.NotBudgetSoundness

def ni_inputs : List Nat := [63, 4032, 258048, 1056964608, 1090785345, 2181570690, 4363141380, 8726282760, 34905131040]

def ni_lanes_0 : List (Nat × Nat) := []
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem ni_0 : SubRefuteNI ni_inputs 7341852 5 1 :=
  prove_nodeNI true ni_inputs (lanes := ni_lanes_0)
    ball_nil (by decide +kernel)

def ni_lanes_1 : List (Nat × Nat) := []
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem ni_1 : SubRefuteNI ni_inputs 6555225 5 1 :=
  prove_nodeNI true ni_inputs (lanes := ni_lanes_1)
    ball_nil (by decide +kernel)

def ni_lanes_2 : List (Nat × Nat) := []
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem ni_2 : SubRefuteNI ni_inputs 5244160 3 1 :=
  prove_nodeNI true ni_inputs (lanes := ni_lanes_2)
    ball_nil (by decide +kernel)

def ni_lanes_3 : List (Nat × Nat) := [(5244160,4)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem ni_3 : SubRefuteNI ni_inputs 5326080 4 1 :=
  prove_nodeNI true ni_inputs (lanes := ni_lanes_3)
    (ball_cons ni_2 ball_nil) (by decide +kernel)

def ni_lanes_4 : List (Nat × Nat) := [(5244160,4)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem ni_4 : SubRefuteNI ni_inputs 5506389 6 1 :=
  prove_nodeNI true ni_inputs (lanes := ni_lanes_4)
    (ball_cons ni_2 ball_nil) (by decide +kernel)

def ni_lanes_5 : List (Nat × Nat) := [(5244160,4)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem ni_5 : SubRefuteNI ni_inputs 5592384 7 1 :=
  prove_nodeNI true ni_inputs (lanes := ni_lanes_5)
    (ball_cons ni_2 ball_nil) (by decide +kernel)

def ni_lanes_6 : List (Nat × Nat) := []
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem ni_6 : SubRefuteNI ni_inputs 6657600 5 1 :=
  prove_nodeNI true ni_inputs (lanes := ni_lanes_6)
    ball_nil (by decide +kernel)

def ni_lanes_7 : List (Nat × Nat) := [(5244160,4),(6555225,6),(5506389,7)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem ni_7 : SubRefuteNI ni_inputs 7604061 8 1 :=
  prove_nodeNI true ni_inputs (lanes := ni_lanes_7)
    (ball_cons ni_2 (ball_cons ni_1 (ball_cons ni_4 ball_nil))) (by decide +kernel)

def ni_lanes_8 : List (Nat × Nat) := []
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem ni_8 : SubRefuteNI ni_inputs 7720989 7 1 :=
  prove_nodeNI true ni_inputs (lanes := ni_lanes_8)
    ball_nil (by decide +kernel)

def ni_lanes_9 : List (Nat × Nat) := [(5326080,5),(6555225,6),(6657600,6),(7341852,6),(5592384,8),(7720989,8),(7604061,9)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem ni_9 : SubRefuteNI ni_inputs 7722845 10 1 :=
  prove_nodeNI true ni_inputs (lanes := ni_lanes_9)
    (ball_cons ni_3 (ball_cons ni_1 (ball_cons ni_6 (ball_cons ni_0 (ball_cons ni_5 (ball_cons ni_8 (ball_cons ni_7 ball_nil))))))) (by decide +kernel)

def ni_main_lanes : List (Nat × Nat) := [(7722845,11)]
theorem ni_main_lanes_checked : ∀ p ∈ ni_main_lanes,
    SubRefuteNI ni_inputs p.1 (p.2 - 1) 1 :=
  (ball_cons ni_9 ball_nil)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem ni_main : SubRefuteNI ni_inputs 31146235741 10 1 :=
  prove_nodeNI true ni_inputs ni_main_lanes_checked (by decide +kernel)

end PEqualNP.Research.RootSmallI3031

namespace PEqualNP.Research.RootSmallI3799

open PEqualNP.Outside.V_meta_125422__k13_aux

open PEqualNP.Research.NotBudgetSoundness

def ni_inputs : List Nat := [63, 4032, 258048, 1056964608, 1090785345, 2181570690, 8726282760, 17452565520, 34905131040]

def ni_lanes_0 : List (Nat × Nat) := []
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem ni_0 : SubRefuteNI ni_inputs 1573248 3 1 :=
  prove_nodeNI true ni_inputs (lanes := ni_lanes_0)
    ball_nil (by decide +kernel)

def ni_lanes_1 : List (Nat × Nat) := []
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem ni_1 : SubRefuteNI ni_inputs 3146508 4 1 :=
  prove_nodeNI true ni_inputs (lanes := ni_lanes_1)
    ball_nil (by decide +kernel)

def ni_lanes_2 : List (Nat × Nat) := []
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem ni_2 : SubRefuteNI ni_inputs 3407885 4 1 :=
  prove_nodeNI true ni_inputs (lanes := ni_lanes_2)
    ball_nil (by decide +kernel)

def ni_lanes_3 : List (Nat × Nat) := []
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem ni_3 : SubRefuteNI ni_inputs 3670030 4 1 :=
  prove_nodeNI true ni_inputs (lanes := ni_lanes_3)
    ball_nil (by decide +kernel)

def ni_lanes_4 : List (Nat × Nat) := [(3146508,5),(3407885,5)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem ni_4 : SubRefuteNI ni_inputs 3408717 6 1 :=
  prove_nodeNI true ni_inputs (lanes := ni_lanes_4)
    (ball_cons ni_1 (ball_cons ni_2 ball_nil)) (by decide +kernel)

def ni_lanes_5 : List (Nat × Nat) := [(1573248,4),(3146508,5),(3670030,5)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem ni_5 : SubRefuteNI ni_inputs 3670926 7 1 :=
  prove_nodeNI true ni_inputs (lanes := ni_lanes_5)
    (ball_cons ni_0 (ball_cons ni_1 (ball_cons ni_3 ball_nil))) (by decide +kernel)

def ni_lanes_6 : List (Nat × Nat) := [(1573248,4),(3146508,5),(3407885,5),(3670030,5),(3408717,7),(3670926,8)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem ni_6 : SubRefuteNI ni_inputs 3933135 9 1 :=
  prove_nodeNI true ni_inputs (lanes := ni_lanes_6)
    (ball_cons ni_0 (ball_cons ni_1 (ball_cons ni_2 (ball_cons ni_3 (ball_cons ni_4 (ball_cons ni_5 ball_nil)))))) (by decide +kernel)

def ni_main_lanes : List (Nat × Nat) := [(3933135,10)]
theorem ni_main_lanes_checked : ∀ p ∈ ni_main_lanes,
    SubRefuteNI ni_inputs p.1 (p.2 - 1) 1 :=
  (ball_cons ni_6 ball_nil)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem ni_main : SubRefuteNI ni_inputs 16110121935 10 1 :=
  prove_nodeNI true ni_inputs ni_main_lanes_checked (by decide +kernel)

end PEqualNP.Research.RootSmallI3799

namespace PEqualNP.Research.RootSmallI3991

open PEqualNP.Outside.V_meta_125422__k13_aux

open PEqualNP.Research.NotBudgetSoundness

def ni_inputs : List Nat := [63, 4032, 258048, 1056964608, 2181570690, 4363141380, 8726282760, 17452565520, 34905131040]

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
theorem ni_3 : SubRefuteNI ni_inputs 9663676425 3 1 :=
  prove_nodeNI true ni_inputs (lanes := ni_lanes_3)
    ball_nil (by decide +kernel)

def ni_lanes_4 : List (Nat × Nat) := []
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem ni_4 : SubRefuteNI ni_inputs 9663713280 3 1 :=
  prove_nodeNI true ni_inputs (lanes := ni_lanes_4)
    ball_nil (by decide +kernel)

def ni_lanes_5 : List (Nat × Nat) := [(1331200,4),(2359305,4),(2396160,4)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem ni_5 : SubRefuteNI ni_inputs 3461133 7 1 :=
  prove_nodeNI true ni_inputs (lanes := ni_lanes_5)
    (ball_cons ni_0 (ball_cons ni_1 (ball_cons ni_2 ball_nil))) (by decide +kernel)

def ni_lanes_6 : List (Nat × Nat) := [(1331200,4)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem ni_6 : SubRefuteNI ni_inputs 5592384 7 1 :=
  prove_nodeNI true ni_inputs (lanes := ni_lanes_6)
    (ball_cons ni_0 ball_nil) (by decide +kernel)

def ni_lanes_7 : List (Nat × Nat) := [(2359305,4)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem ni_7 : SubRefuteNI ni_inputs 6555225 6 1 :=
  prove_nodeNI true ni_inputs (lanes := ni_lanes_7)
    (ball_cons ni_1 ball_nil) (by decide +kernel)

def ni_lanes_8 : List (Nat × Nat) := [(2396160,4)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem ni_8 : SubRefuteNI ni_inputs 6657600 6 1 :=
  prove_nodeNI true ni_inputs (lanes := ni_lanes_8)
    (ball_cons ni_2 ball_nil) (by decide +kernel)

def ni_main_lanes : List (Nat × Nat) := [(9663676425,4),(9663713280,4),(6555225,7),(6657600,7),(3461133,8),(5592384,8)]
theorem ni_main_lanes_checked : ∀ p ∈ ni_main_lanes,
    SubRefuteNI ni_inputs p.1 (p.2 - 1) 1 :=
  (ball_cons ni_3 (ball_cons ni_4 (ball_cons ni_7 (ball_cons ni_8 (ball_cons ni_5 (ball_cons ni_6 ball_nil))))))

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem ni_main : SubRefuteNI ni_inputs 31146235741 10 1 :=
  prove_nodeNI true ni_inputs ni_main_lanes_checked (by decide +kernel)

end PEqualNP.Research.RootSmallI3991

namespace PEqualNP.Research.RootSmallI4079

open PEqualNP.Outside.V_meta_125422__k13_aux

open PEqualNP.Research.NotBudgetSoundness

def ni_inputs : List Nat := [63, 4032, 258048, 16515072, 67645734912, 1090785345, 2181570690, 4363141380, 8726282760, 17452565520, 34905131040]

def ni_lanes_0 : List (Nat × Nat) := []
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem ni_0 : SubRefuteNI ni_inputs 14176747533 5 1 :=
  prove_nodeNI true ni_inputs (lanes := ni_lanes_0)
    ball_nil (by decide +kernel)

def ni_lanes_1 : List (Nat × Nat) := []
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem ni_1 : SubRefuteNI ni_inputs 201326604 3 1 :=
  prove_nodeNI true ni_inputs (lanes := ni_lanes_1)
    ball_nil (by decide +kernel)

def ni_lanes_2 : List (Nat × Nat) := []
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem ni_2 : SubRefuteNI ni_inputs 5452595200 3 1 :=
  prove_nodeNI true ni_inputs (lanes := ni_lanes_2)
    ball_nil (by decide +kernel)

def ni_lanes_3 : List (Nat × Nat) := []
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem ni_3 : SubRefuteNI ni_inputs 6543114240 3 1 :=
  prove_nodeNI true ni_inputs (lanes := ni_lanes_3)
    ball_nil (by decide +kernel)

def ni_lanes_4 : List (Nat × Nat) := [(201326604,4)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem ni_4 : SubRefuteNI ni_inputs 218103821 4 1 :=
  prove_nodeNI true ni_inputs (lanes := ni_lanes_4)
    (ball_cons ni_1 ball_nil) (by decide +kernel)

def ni_lanes_5 : List (Nat × Nat) := [(201326604,4)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem ni_5 : SubRefuteNI ni_inputs 234881038 4 1 :=
  prove_nodeNI true ni_inputs (lanes := ni_lanes_5)
    (ball_cons ni_1 ball_nil) (by decide +kernel)

def ni_lanes_6 : List (Nat × Nat) := [(6543114240,4)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem ni_6 : SubRefuteNI ni_inputs 6543114246 4 1 :=
  prove_nodeNI true ni_inputs (lanes := ni_lanes_6)
    (ball_cons ni_3 ball_nil) (by decide +kernel)

def ni_lanes_7 : List (Nat × Nat) := [(201326604,4)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem ni_7 : SubRefuteNI ni_inputs 13086228492 4 1 :=
  prove_nodeNI true ni_inputs (lanes := ni_lanes_7)
    (ball_cons ni_1 ball_nil) (by decide +kernel)

def ni_lanes_8 : List (Nat × Nat) := [(5452595200,4)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem ni_8 : SubRefuteNI ni_inputs 14176747520 4 1 :=
  prove_nodeNI true ni_inputs (lanes := ni_lanes_8)
    (ball_cons ni_2 ball_nil) (by decide +kernel)

def ni_lanes_9 : List (Nat × Nat) := [(6543114240,4)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem ni_9 : SubRefuteNI ni_inputs 15267266560 4 1 :=
  prove_nodeNI true ni_inputs (lanes := ni_lanes_9)
    (ball_cons ni_3 ball_nil) (by decide +kernel)

def ni_lanes_10 : List (Nat × Nat) := []
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem ni_10 : SubRefuteNI ni_inputs 11995709451 4 1 :=
  prove_nodeNI true ni_inputs (lanes := ni_lanes_10)
    ball_nil (by decide +kernel)

def ni_lanes_11 : List (Nat × Nat) := []
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem ni_11 : SubRefuteNI ni_inputs 11995754496 5 1 :=
  prove_nodeNI true ni_inputs (lanes := ni_lanes_11)
    ball_nil (by decide +kernel)

def ni_lanes_12 : List (Nat × Nat) := [(11995709451,5),(11995754496,6)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem ni_12 : SubRefuteNI ni_inputs 11995754507 7 1 :=
  prove_nodeNI true ni_inputs (lanes := ni_lanes_12)
    (ball_cons ni_10 (ball_cons ni_11 ball_nil)) (by decide +kernel)

def ni_lanes_13 : List (Nat × Nat) := [(234881038,5),(6543114246,5),(15267266560,5),(11995709451,5),(14176747533,6)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem ni_13 : SubRefuteNI ni_inputs 16357785615 6 1 :=
  prove_nodeNI true ni_inputs (lanes := ni_lanes_13)
    (ball_cons ni_5 (ball_cons ni_6 (ball_cons ni_9 (ball_cons ni_10 (ball_cons ni_0 ball_nil))))) (by decide +kernel)

def ni_main_lanes : List (Nat × Nat) := [(5452595200,4),(6543114240,4),(218103821,5),(234881038,5),(13086228492,5),(14176747520,5),(15267266560,5),(11995709451,5),(11995754496,6),(16357785615,7),(11995754507,8)]
theorem ni_main_lanes_checked : ∀ p ∈ ni_main_lanes,
    SubRefuteNI ni_inputs p.1 (p.2 - 1) 1 :=
  (ball_cons ni_2 (ball_cons ni_3 (ball_cons ni_4 (ball_cons ni_5 (ball_cons ni_7 (ball_cons ni_8 (ball_cons ni_9 (ball_cons ni_10 (ball_cons ni_11 (ball_cons ni_13 (ball_cons ni_12 ball_nil)))))))))))

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem ni_main : SubRefuteNI ni_inputs 16357847055 9 1 :=
  prove_nodeNI true ni_inputs ni_main_lanes_checked (by decide +kernel)

end PEqualNP.Research.RootSmallI4079

namespace PEqualNP.Research.RootSmallI3071

open PEqualNP.Outside.V_meta_125422__k13_aux

open PEqualNP.Research.NotBudgetSoundness

def ni_inputs : List Nat := [63, 4032, 258048, 16515072, 1056964608, 67645734912, 1090785345, 2181570690, 4363141380, 8726282760, 34905131040]

def ni_lanes_0 : List (Nat × Nat) := []
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem ni_0 : SubRefuteNI ni_inputs 1105 3 1 :=
  prove_nodeNI true ni_inputs (lanes := ni_lanes_0)
    ball_nil (by decide +kernel)

def ni_lanes_1 : List (Nat × Nat) := []
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem ni_1 : SubRefuteNI ni_inputs 1300 3 1 :=
  prove_nodeNI true ni_inputs (lanes := ni_lanes_1)
    ball_nil (by decide +kernel)

def ni_lanes_2 : List (Nat × Nat) := []
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem ni_2 : SubRefuteNI ni_inputs 70720 3 1 :=
  prove_nodeNI true ni_inputs (lanes := ni_lanes_2)
    ball_nil (by decide +kernel)

def ni_lanes_3 : List (Nat × Nat) := []
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem ni_3 : SubRefuteNI ni_inputs 21474837760 3 1 :=
  prove_nodeNI true ni_inputs (lanes := ni_lanes_3)
    ball_nil (by decide +kernel)

def ni_lanes_4 : List (Nat × Nat) := [(1105,4),(1300,4),(70720,4)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem ni_4 : SubRefuteNI ni_inputs 87381 6 1 :=
  prove_nodeNI true ni_inputs (lanes := ni_lanes_4)
    (ball_cons ni_0 (ball_cons ni_1 (ball_cons ni_2 ball_nil))) (by decide +kernel)

def ni_lanes_5 : List (Nat × Nat) := [(1105,4),(1300,4),(21474837760,4)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem ni_5 : SubRefuteNI ni_inputs 22548579669 6 1 :=
  prove_nodeNI true ni_inputs (lanes := ni_lanes_5)
    (ball_cons ni_0 (ball_cons ni_1 (ball_cons ni_3 ball_nil))) (by decide +kernel)

def ni_lanes_6 : List (Nat × Nat) := [(1105,4),(1300,4),(70720,4),(21474837760,4),(87381,7),(22548579669,7)]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem ni_6 : SubRefuteNI ni_inputs 22548665685 8 1 :=
  prove_nodeNI true ni_inputs (lanes := ni_lanes_6)
    (ball_cons ni_0 (ball_cons ni_1 (ball_cons ni_2 (ball_cons ni_3 (ball_cons ni_4 (ball_cons ni_5 ball_nil)))))) (by decide +kernel)

def ni_main_lanes : List (Nat × Nat) := [(22548665685,9)]
theorem ni_main_lanes_checked : ∀ p ∈ ni_main_lanes,
    SubRefuteNI ni_inputs p.1 (p.2 - 1) 1 :=
  (ball_cons ni_6 ball_nil)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem ni_main : SubRefuteNI ni_inputs 31138633565 9 1 :=
  prove_nodeNI true ni_inputs ni_main_lanes_checked (by decide +kernel)

end PEqualNP.Research.RootSmallI3071

namespace PEqualNP.Research.RootSmallI3063

open PEqualNP.Outside.V_meta_125422__k13_aux

open PEqualNP.Research.NotBudgetSoundness

def ni_inputs : List Nat := [63, 4032, 258048, 1056964608, 67645734912, 1090785345, 2181570690, 4363141380, 8726282760, 34905131040]

def ni_lanes_0 : List (Nat × Nat) := []
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem ni_0 : SubRefuteNI ni_inputs 5506389 5 1 :=
  prove_nodeNI true ni_inputs (lanes := ni_lanes_0)
    ball_nil (by decide +kernel)

def ni_lanes_1 : List (Nat × Nat) := []
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem ni_1 : SubRefuteNI ni_inputs 3408717 5 1 :=
  prove_nodeNI true ni_inputs (lanes := ni_lanes_1)
    ball_nil (by decide +kernel)

def ni_lanes_2 : List (Nat × Nat) := []
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem ni_2 : SubRefuteNI ni_inputs 7341852 5 1 :=
  prove_nodeNI true ni_inputs (lanes := ni_lanes_2)
    ball_nil (by decide +kernel)

def ni_lanes_3 : List (Nat × Nat) := []
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem ni_3 : SubRefuteNI ni_inputs 6555225 5 1 :=
  prove_nodeNI true ni_inputs (lanes := ni_lanes_3)
    ball_nil (by decide +kernel)

def ni_lanes_4 : List (Nat × Nat) := []
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem ni_4 : SubRefuteNI ni_inputs 7604061 7 1 :=
  prove_nodeNI true ni_inputs (lanes := ni_lanes_4)
    ball_nil (by decide +kernel)

def ni_main_lanes : List (Nat × Nat) := [(5506389,6),(3408717,6),(7341852,6),(6555225,6),(7604061,8)]
theorem ni_main_lanes_checked : ∀ p ∈ ni_main_lanes,
    SubRefuteNI ni_inputs p.1 (p.2 - 1) 1 :=
  (ball_cons ni_0 (ball_cons ni_1 (ball_cons ni_2 (ball_cons ni_3 (ball_cons ni_4 ball_nil)))))

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem ni_main : SubRefuteNI ni_inputs 7604061 8 1 :=
  prove_nodeNI true ni_inputs ni_main_lanes_checked (by decide +kernel)

end PEqualNP.Research.RootSmallI3063

namespace PEqualNP.Research.RootSmallI3055

open PEqualNP.Outside.V_meta_125422__k13_aux

open PEqualNP.Research.NotBudgetSoundness

def ni_inputs : List Nat := [63, 4032, 258048, 16515072, 67645734912, 1090785345, 2181570690, 4363141380, 8726282760, 34905131040]

def ni_lanes_0 : List (Nat × Nat) := []
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem ni_0 : SubRefuteNI ni_inputs 22900901184 5 1 :=
  prove_nodeNI true ni_inputs (lanes := ni_lanes_0)
    ball_nil (by decide +kernel)

def ni_lanes_1 : List (Nat × Nat) := []
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem ni_1 : SubRefuteNI ni_inputs 22900899861 5 1 :=
  prove_nodeNI true ni_inputs (lanes := ni_lanes_1)
    ball_nil (by decide +kernel)

def ni_lanes_2 : List (Nat × Nat) := []
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem ni_2 : SubRefuteNI ni_inputs 22548579669 5 1 :=
  prove_nodeNI true ni_inputs (lanes := ni_lanes_2)
    ball_nil (by decide +kernel)

def ni_lanes_3 : List (Nat × Nat) := []
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem ni_3 : SubRefuteNI ni_inputs 352322901 5 1 :=
  prove_nodeNI true ni_inputs (lanes := ni_lanes_3)
    ball_nil (by decide +kernel)

def ni_lanes_4 : List (Nat × Nat) := []
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem ni_4 : SubRefuteNI ni_inputs 22900901205 7 1 :=
  prove_nodeNI true ni_inputs (lanes := ni_lanes_4)
    ball_nil (by decide +kernel)

def ni_lanes_5 : List (Nat × Nat) := []
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem ni_5 : SubRefuteNI ni_inputs 24696063447 6 1 :=
  prove_nodeNI true ni_inputs (lanes := ni_lanes_5)
    ball_nil (by decide +kernel)

def ni_lanes_6 : List (Nat × Nat) := []
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem ni_6 : SubRefuteNI ni_inputs 23991418902 5 1 :=
  prove_nodeNI true ni_inputs (lanes := ni_lanes_6)
    ball_nil (by decide +kernel)

def ni_lanes_7 : List (Nat × Nat) := []
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem ni_7 : SubRefuteNI ni_inputs 23991420310 6 1 :=
  prove_nodeNI true ni_inputs (lanes := ni_lanes_7)
    ball_nil (by decide +kernel)

def ni_lanes_8 : List (Nat × Nat) := []
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem ni_8 : SubRefuteNI ni_inputs 385877463 6 1 :=
  prove_nodeNI true ni_inputs (lanes := ni_lanes_8)
    ball_nil (by decide +kernel)

def ni_lanes_9 : List (Nat × Nat) := []
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem ni_9 : SubRefuteNI ni_inputs 7633633728 5 1 :=
  prove_nodeNI true ni_inputs (lanes := ni_lanes_9)
    ball_nil (by decide +kernel)

def ni_lanes_10 : List (Nat × Nat) := []
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem ni_10 : SubRefuteNI ni_inputs 25081939415 8 1 :=
  prove_nodeNI true ni_inputs (lanes := ni_lanes_10)
    ball_nil (by decide +kernel)

def ni_lanes_11 : List (Nat × Nat) := []
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem ni_11 : SubRefuteNI ni_inputs 23622321558 5 1 :=
  prove_nodeNI true ni_inputs (lanes := ni_lanes_11)
    ball_nil (by decide +kernel)

def ni_lanes_12 : List (Nat × Nat) := []
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem ni_12 : SubRefuteNI ni_inputs 7633633735 6 1 :=
  prove_nodeNI true ni_inputs (lanes := ni_lanes_12)
    ball_nil (by decide +kernel)

def ni_main_lanes : List (Nat × Nat) := [(22900901184,6),(22900899861,6),(22548579669,6),(352322901,6),(22900901205,8),(24696063447,7),(23991418902,6),(23991420310,7),(385877463,7),(7633633728,6),(25081939415,9),(23622321558,6),(7633633735,7)]
theorem ni_main_lanes_checked : ∀ p ∈ ni_main_lanes,
    SubRefuteNI ni_inputs p.1 (p.2 - 1) 1 :=
  (ball_cons ni_0 (ball_cons ni_1 (ball_cons ni_2 (ball_cons ni_3 (ball_cons ni_4 (ball_cons ni_5 (ball_cons ni_6 (ball_cons ni_7 (ball_cons ni_8 (ball_cons ni_9 (ball_cons ni_10 (ball_cons ni_11 (ball_cons ni_12 ball_nil)))))))))))))

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem ni_main : SubRefuteNI ni_inputs 25081939415 9 1 :=
  prove_nodeNI true ni_inputs ni_main_lanes_checked (by decide +kernel)

end PEqualNP.Research.RootSmallI3055
