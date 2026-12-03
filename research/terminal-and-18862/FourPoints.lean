import Boundary

namespace Boundary18862

def hits (i j : V) : Bool := [0,1,3,9].contains ((i.val+j.val)%13)
def missed (s : Finset V) : Finset V := Finset.univ.filter (fun j => (∀ i ∈ s, hits i j = false))

theorem mem_missed (s : Finset V) (j : V) : j ∈ missed s ↔ j ∈ avoidL (s : Set V) := by
  simp [missed,avoidL,hits,Inc]

def star (i : V) : Finset V := Finset.univ.filter (fun j => hits i j)

theorem degree_four : ∀ i, (star i).card = 4 := by decide +kernel

set_option maxRecDepth 100000 in
theorem pair_overlap : ∀ i j, i ≠ j → ((star i) ∩ (star j)).card ≤ 1 := by decide +kernel

private theorem overlap_union (a b c : Finset V) :
    ((a ∪ b) ∩ c).card ≤ (a ∩ c).card + (b ∩ c).card := by
  rw [Finset.union_inter_distrib_right]
  exact Finset.card_union_le _ _

theorem four_miss_at_most_three (s : Finset V) (hs : s.card = 4) :
    (missed s).card ≤ 3 := by
  obtain ⟨a,b,c,d,hab,hac,had,hbc,hbd,hcd,rfl⟩ := Finset.card_eq_four.mp hs
  let u := star a ∪ star b ∪ star c ∪ star d
  have hsize : 10 ≤ u.card := by
    dsimp [u]
    have e1 := Finset.card_union_add_card_inter (star a) (star b)
    have e2 := Finset.card_union_add_card_inter (star a ∪ star b) (star c)
    have e3 := Finset.card_union_add_card_inter (star a ∪ star b ∪ star c) (star d)
    have o1 := overlap_union (star a) (star b) (star c)
    have o2 := overlap_union (star a) (star b) (star d)
    have o3 := overlap_union (star a ∪ star b) (star c) (star d)
    have ab := pair_overlap _ _ hab
    have ac := pair_overlap _ _ hac
    have ad := pair_overlap _ _ had
    have bc := pair_overlap _ _ hbc
    have bd := pair_overlap _ _ hbd
    have cd := pair_overlap _ _ hcd
    simp only [degree_four] at e1 e2 e3
    omega
  have hcompl : missed {a,b,c,d} = Finset.univ \ u := by
    ext j
    simp [missed,u,star]
  rw [hcompl,Finset.card_sdiff_of_subset (Finset.subset_univ u)]
  simpa using (show 13 - u.card ≤ 3 by omega)

theorem small_side (s t : Finset V) (h : ∀ i ∈ s, ∀ j ∈ t, ¬ Inc i j) :
    s.card ≤ 3 ∨ t.card ≤ 3 := by
  by_cases hs : s.card ≤ 3
  · exact Or.inl hs
  · right
    obtain ⟨a,has,hcard⟩ := Finset.exists_subset_card_eq (s := s) (show 4 ≤ s.card by omega)
    apply le_trans (Finset.card_le_card (show t ⊆ missed a from ?_))
      (four_miss_at_most_three a hcard)
    intro j hj
    exact (mem_missed ..).mpr (fun i hi => h i (has hi) j hj)

end Boundary18862
