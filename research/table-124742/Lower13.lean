import Refund
import V_meta_123972__k12

open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity PEqualNP.Represents

namespace Table124742

theorem lower (C : Circuit) (fan : FanInTwo C)
    (rep : Represents (fun (i j : Fin 6) => Nat.testBit 4106408566 (6 * i.val + j.val)) C) :
    13 ≤ C.size := lower_from_minor PEqualNP.Outside.V_meta_123972__k12_aux.lower C fan rep

end Table124742
