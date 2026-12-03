import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_132397

open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity

-- Circuit supplied with the desk instance. Input 0 is the least significant bit.
def witness : Circuit :=
  ⟨[⟨.or, [0, 3]⟩,
    ⟨.and, [2, 4]⟩,
    ⟨.and, [1, 5]⟩,
    ⟨.or, [1, 3]⟩,
    ⟨.not, [7]⟩,
    ⟨.and, [5, 6]⟩,
    ⟨.and, [2, 8]⟩,
    ⟨.not, [9]⟩,
    ⟨.or, [10, 11]⟩,
    ⟨.and, [0, 4]⟩,
    ⟨.or, [12, 15]⟩,
    ⟨.or, [13, 16]⟩,
    ⟨.and, [14, 17]⟩], 18⟩

theorem fan : FanInTwo witness := by
  intro g hg
  simp only [witness, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp

end PEqualNP.Outside.L_meta_132397

set_option maxRecDepth 100000 in
theorem PEqualNP.Outside.L_meta_132397 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (16909821375970738227 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 13 :=
  ⟨PEqualNP.Outside.L_meta_132397.witness, PEqualNP.Outside.L_meta_132397.fan, by decide, by decide +kernel⟩
