import EnvBudget95Subs
import Budget95ChunksAll
import BudgetInputPermutation

namespace PEqualNP.Research.Budget95
open PEqualNP.Outside.V_meta_125422__k13_aux
open PEqualNP.Research.NotBudgetSoundness
open PEqualNP.Research.InputPermutation

theorem b95_main : SubRefuteNI b95_inputs 16106189775 9 1 :=
  PEqualNP.Research.Budget95Chunks.lowerBound b95_main_lanes_checked

def b95_rowSwap : List (Nat × Nat) :=
  [(18,30),(19,31),(20,32),(21,33),(22,34),(23,35)]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem b95_mirror : SubRefuteNI b95_inputs 3994575 9 1 :=
  transportNI b95_rowSwap (I := b95_inputs) (J := b95_inputs)
    (M := 3994575) (M' := 16106189775)
    (by decide +kernel) (by decide +kernel) (by decide +kernel) b95_main

end PEqualNP.Research.Budget95
