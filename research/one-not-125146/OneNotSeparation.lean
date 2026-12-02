/- The 16-gate monotone lower bound is b-chase’s V_meta_124325__k16 (PR 137418).
The one-NOT extension starts from NlkIas9’s five-by-five V_meta_123689__k11 (PR 135558). -/
import PEqualNP.Outside.V_meta_124325__k16
import PEqualNP.Defs.NestedCoverCircuit
import PEqualNP.Defs.NotBracket
import PEqualNP.Defs.Represents

namespace Table125146.OneNot

open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity PEqualNP.Represents

/-- The underlying five-by-five witness is
    PEqualNP.Outside.V_meta_123689__k11.Wit.wit. In the extension, gate 14
    shares the new row 0 and column 3. Gate 15 shares column 1 and row 5.
    Their conjunction restores exactly (row 0, column 1) and (row 5, column 3).
    The extra input to gate 16 blocks (row 0, column 4) and (row 2, column 3). -/
def witness : Circuit :=
  ⟨[⟨.or,[8,1]⟩, ⟨.or,[2,10]⟩, ⟨.or,[0,9]⟩, ⟨.or,[7,5]⟩,
    ⟨.or,[12,14]⟩, ⟨.and,[16,13]⟩, ⟨.or,[12,13]⟩, ⟨.or,[4,18]⟩,
    ⟨.or,[15,4]⟩, ⟨.or,[20,17]⟩, ⟨.and,[18,21]⟩, ⟨.not,[22]⟩,
    ⟨.and,[19,23]⟩, ⟨.and,[14,15]⟩, ⟨.or,[24,25]⟩],26⟩

theorem fan : FanInTwo witness := by
  intro g hg
  simp only [witness, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
    rfl | rfl | rfl | rfl | rfl | rfl <;> simp

theorem back : NestedCover.ReadsBack 12 witness := by
  unfold NestedCover.ReadsBack NestedCover.gateAt
  decide +kernel

theorem count : PEqualNP.NotBracket.notCount witness = 1 := by decide +kernel

set_option maxRecDepth 100000 in
theorem table : Represents (fun i j : Fin 6 => Nat.testBit 9316801350 (6*i.val+j.val)) witness := by
  unfold Represents
  decide +kernel

theorem upper : ∃ C : Circuit, FanInTwo C ∧ NestedCover.ReadsBack 12 C ∧
    PEqualNP.NotBracket.notCount C ≤ 1 ∧ C.size ≤ 15 ∧
    Represents (fun i j : Fin 6 => Nat.testBit 9316801350 (6*i.val+j.val)) C :=
  ⟨witness,fan,back,count ▸ le_rfl,by decide,table⟩

end Table125146.OneNot

namespace Table125146.OneNot

open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity PEqualNP.Represents

/-- On all 36 one-hot samples, the 15-gate circuit with one NOT is smaller
than every ordered monotone fan-in-two circuit representing the same table. -/
theorem strictSaving :
    ∃ C : Circuit, FanInTwo C ∧ NestedCover.ReadsBack 12 C ∧
      PEqualNP.NotBracket.notCount C = 1 ∧ C.size = 15 ∧
      Represents (fun i j : Fin 6 => Nat.testBit 9316801350 (6*i.val+j.val)) C ∧
      ∀ D : Circuit, Monotone2 D → NestedCover.ReadsBack 12 D →
        Represents (fun i j : Fin 6 => Nat.testBit 9316801350 (6*i.val+j.val)) D →
        C.size < D.size := by
  refine ⟨witness, fan, back, count, by decide, table, ?_⟩
  intro D mono ordered correct
  have lower := PEqualNP.Outside.V_meta_124325__k16.2 D mono ordered correct
  have size : witness.size = 15 := by decide
  omega

end Table125146.OneNot
