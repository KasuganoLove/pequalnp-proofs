import SevenInput349

namespace Table125349.Support

open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity PEqualNP.Represents
open PEqualNP.Outside.V_meta_124932__k14_aux.Restriction

def sevenWitness : Circuit := ⟨[
  ⟨.or,[1,5]⟩, ⟨.or,[2,6]⟩, ⟨.or,[7,8]⟩, ⟨.and,[7,8]⟩,
  ⟨.or,[0,4]⟩, ⟨.and,[11,9]⟩, ⟨.or,[10,12]⟩, ⟨.not,[9]⟩,
  ⟨.and,[3,14]⟩, ⟨.or,[13,15]⟩],16⟩

set_option maxRecDepth 10000 in
theorem seven_upper : ∃ D : Circuit, FanInTwo D ∧ NestedCover.ReadsBack 7 D ∧
    D.size ≤ 10 ∧ Computes sevenRoots target D := by
  refine ⟨sevenWitness,?_,?_,by decide,?_⟩
  · intro g hg
    simp only [sevenWitness, List.mem_cons, List.not_mem_nil, or_false] at hg
    rcases hg with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> simp
  · unfold NestedCover.ReadsBack NestedCover.gateAt
    decide +kernel
  · change ∀ p : Cell, sevenWitness.eval (atRow sevenRoots p) = target p
    decide +kernel

/-- Adding the fourth row indicator for free restores the registered four-by-four problem. -/
theorem seven_lower (C : Circuit) (fan : FanInTwo C) (rep : Computes sevenRoots target C) :
    10 ≤ C.size := by
  classical
  have nc : ¬ Fixed target := by
    rintro ⟨v,h⟩
    exact (by decide : target (0,0) ≠ target (0,1)) ((h (0,0)).trans (h (0,1)).symm)
  have each : ∀ i : Fin 7, ∃ j : Fin 8, ∀ p, sevenRoot i.val p = root j.val p := by decide +kernel
  have pool : ∀ x ∈ sevenRoots, Supplied roots.toFinset x := by
    intro x hx
    obtain ⟨i,hi,rfl⟩ := List.mem_map.mp hx
    obtain ⟨j,hj⟩ := each ⟨i,List.mem_range.mp hi⟩
    right
    rw [show sevenRoot i = root j.val from funext hj]
    exact List.mem_toFinset.mpr (List.mem_map.mpr ⟨j.val,List.mem_range.mpr j.isLt,rfl⟩)
  obtain ⟨D,ok,_,binary,nots,drep⟩ := contract_output roots sevenRoots C target fan rep nc pool
  have mapped : ∀ p : Cell, atRow roots p = oneEach p.1 p.2 := by decide +kernel
  have right : Represents (fun i j : Fin 4 => (5805 : ℕ).testBit (4*i.val+j.val)) D :=
    fun i j => by simpa only [mapped,target] using drep (i,j)
  have lo : 10 ≤ D.size := by
    by_contra! small
    exact PEqualNP.Outside.V_meta_123678__k11.MinorCert.limited ⟨D,ok,by omega,right⟩
  have := fee_tally C
  have := fee_tally D
  omega

end Table125349.Support
