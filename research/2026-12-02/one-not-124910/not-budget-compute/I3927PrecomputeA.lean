import BudgetInputNode

namespace PEqualNP.Research.I3927PrecomputeA
open PEqualNP.Outside.V_meta_125422__k13_aux
open PEqualNP.Research.NotBudgetCompute
open PEqualNP.Research.NotBudgetSoundness
set_option maxRecDepth 100000
set_option maxHeartbeats 0

def inputs : List Nat := [63, 4032, 258048, 1056964608, 1090785345, 4363141380, 8726282760, 17452565520, 34905131040]
def cell : Nat := 16361780175
def gateCount : Nat := 11
def notBudget : Nat := 1
def lanes : List (Nat × Nat) := [(6442451334,5),(6543114246,5),(10905190410,5),(15036055566,5),(15036056448,5),(15270936576,5),(11811160779,6),(11811205824,6),(119275968,7),(119304192,7),(16110120975,8),(1864135,9),(2929355,9),(3994560,9)]

theorem refuted : runNodeNI true inputs cell gateCount notBudget lanes = true := by
  decide +kernel

end PEqualNP.Research.I3927PrecomputeA
