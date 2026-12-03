import ClauseCircuit

namespace Boundary18862

theorem missed_symm {s : Finset V} (i : V) :
    i ∈ missed s ↔ i ∈ avoidP (s : Set V) := by
  rw [mem_missed]
  simp only [avoidL,avoidP,Set.mem_ofPred_eq]
  constructor <;> intro h j hj <;> simpa [Inc,Nat.add_comm] using h j hj

theorem coe_double (s : Finset V) :
    (↑(missed (missed s)) : Set V) = closeP (s : Set V) := by
  ext p
  rw [SetLike.mem_coe,missed_symm]
  change (∀ l ∈ missed s, ¬ Inc p l) ↔ (∀ l ∈ avoidL (s : Set V), ¬ Inc p l)
  simp_rw [mem_missed]

def smalls : Finset (Finset V) := (Finset.range 4).biUnion
  (fun k => (Finset.univ : Finset V).powersetCard k)

theorem in_smalls (s : Finset V) : s ∈ smalls ↔ s.card ≤ 3 := by simp [smalls]; omega

theorem smalls_count : smalls.card = 378 := by
  rw [smalls,Finset.card_biUnion]
  · simp [Finset.card_powersetCard,Finset.sum_range_succ]
    decide
  · intro i hi j hj hij
    apply Finset.disjoint_left.mpr
    intro x hxi hxj
    exact hij ((Finset.mem_powersetCard.mp hxi).2.symm.trans (Finset.mem_powersetCard.mp hxj).2)

def largeSidePartners := smalls.filter (fun t => 3 < (missed t).card)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem partners_count : largeSidePartners.card = 326 := by decide +kernel

def representatives := smalls ∪ (largeSidePartners.image missed)

theorem reps_count : representatives.card = 704 := by
  classical
  unfold representatives
  have inv : ∀ t ∈ smalls, missed (missed t) = t := by
    intro t ht
    apply Finset.coe_injective
    rw [coe_double,points_closed t ((in_smalls t).mp ht)]
  have inj : Set.InjOn missed (↑largeSidePartners : Set (Finset V)) := by
    intro x hx y hy hxy
    have hh := congrArg missed hxy
    rwa [inv x (Finset.mem_filter.mp hx).1,inv y (Finset.mem_filter.mp hy).1] at hh
  have hd : Disjoint smalls (largeSidePartners.image missed) := by
    apply Finset.disjoint_left.mpr
    intro s hs ht
    obtain ⟨t,htt,rfl⟩ := Finset.mem_image.mp ht
    exact (Nat.not_lt_of_ge ((in_smalls _).mp hs)) (Finset.mem_filter.mp htt).2
  rw [Finset.card_union_of_disjoint hd,Finset.card_image_of_injOn inj,partners_count,smalls_count]

theorem repr_iff (s : Finset V) : s ∈ representatives ↔ closeP (s : Set V) = s := by
  classical
  constructor
  · intro h
    rcases Finset.mem_union.mp h with hs|ht
    · exact points_closed _ ((in_smalls _).mp hs)
    · obtain ⟨t,htt,rfl⟩ := Finset.mem_image.mp ht
      rw [← coe_double]
      have hteq : missed (missed t) = t := by
        apply Finset.coe_injective
        rw [coe_double]
        apply points_closed
        exact (in_smalls t).mp (Finset.mem_filter.mp htt).1
      rw [hteq]
  · intro h
    by_cases hs : s.card ≤ 3
    · exact Finset.mem_union_left _ ((in_smalls s).mpr hs)
    · have ht := (small_side s (missed s) (fun i hi j hj => (mem_missed s j).mp hj i hi)).resolve_left hs
      have inv : missed (missed s) = s := Finset.coe_injective ((coe_double s).trans h)
      apply Finset.mem_union_right
      apply Finset.mem_image.mpr
      refine ⟨missed s,Finset.mem_filter.mpr ⟨(in_smalls _).mpr ht,?_⟩,inv⟩
      simpa [inv] using (Nat.lt_of_not_ge hs)

end Boundary18862
