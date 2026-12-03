import ParityRank

namespace Plane10008

private def neighbors (A : Matrix V V K) (i : V) : Finset V :=
  Finset.univ.filter fun j => A i j ≠ 0

private theorem rank_neighborhood (A : Matrix V V K) (S : Finset V) :
    A.rank ≤ Sᶜ.card + (S.biUnion (neighbors A)).card := by
  classical
  let outside : Matrix V V K := fun i j => if i ∈ S then 0 else A i j
  let inside : Matrix V V K := fun i j => if i ∈ S then A i j else 0
  have eqn : A = outside + inside := by
    ext i j
    change A i j = (if i ∈ S then 0 else A i j) + (if i ∈ S then A i j else 0)
    by_cases h : i ∈ S <;> simp [h]
  have boundOut : outside.rank ≤ Sᶜ.card := by
    apply Matrix.rank_le_card_of_support_subset
    rw [Function.support_subset_iff']
    intro i hi
    have mem : i ∈ S := by simpa using hi
    funext j
    simp [Matrix.row, outside, mem]
  have boundIn : inside.rank ≤ (S.biUnion (neighbors A)).card := by
    rw [← Matrix.rank_transpose]
    apply Matrix.rank_le_card_of_support_subset
    rw [Function.support_subset_iff']
    intro j hj
    funext i
    change (if i ∈ S then A i j else 0) = 0
    by_cases h : i ∈ S
    · have z : A i j = 0 := by
        by_contra hn
        exact hj (Finset.mem_biUnion.mpr ⟨i,h,by simpa [neighbors] using hn⟩)
      simp [h,z]
    · simp [h]
  calc A.rank = (outside + inside).rank := congrArg _ eqn
       _ ≤ _ := (rank_add_le outside inside).trans (Nat.add_le_add boundOut boundIn)

/-- Rank many distinct rows can be paired to distinct columns on the nonzero support. -/
theorem support_matching (A : Matrix V V K) :
    ∃ S : Finset V, A.rank ≤ S.card ∧ ∃ f : S ↪ V, ∀ i : S, A i (f i) ≠ 0 := by
  classical
  let d := 31 - A.rank
  let aug : V → Finset (V ⊕ Fin d) := fun i => (neighbors A i).disjSum Finset.univ
  have hall : ∀ S : Finset V, S.card ≤ (S.biUnion aug).card := by
    intro S
    rcases S.eq_empty_or_nonempty with rfl | nonempty
    · simp
    have unionEq : S.biUnion aug = (S.biUnion (neighbors A)).disjSum Finset.univ := by
      ext j
      cases j with
      | inl j => simp [aug, Finset.mem_biUnion]
      | inr j => simpa [aug, Finset.mem_biUnion] using (show ∃ a, a ∈ S from nonempty)
    rw [unionEq, Finset.card_disjSum, Finset.card_univ, Fintype.card_fin]
    have h := rank_neighborhood A S
    rw [Finset.card_compl, Fintype.card_fin] at h
    have sc : S.card ≤ 31 := S.card_le_univ.trans_eq (Fintype.card_fin _)
    dsimp [d]
    omega
  obtain ⟨g, inj, hg⟩ := (Finset.all_card_le_biUnion_card_iff_existsInjective' aug).mp hall
  let S := Finset.univ.filter fun i => ∃ j : V, g i = Sum.inl j
  have real : ∀ i : S, ∃ j : V, g i = Sum.inl j := fun i => (Finset.mem_filter.mp i.property).2
  choose pick hp using real
  have fake : ∀ i : ↥(Sᶜ), ∃ j : Fin d, g i = Sum.inr j := by
    intro i
    cases hj : g i with
    | inl j =>
      exfalso
      exact (Finset.mem_compl.mp i.property) (Finset.mem_filter.mpr ⟨Finset.mem_univ _,j,hj⟩)
    | inr j => exact ⟨j,rfl⟩
  choose skip hs using fake
  have si : Function.Injective skip := by
    intro i j eqn
    exact Subtype.ext (inj ((hs i).trans ((congrArg Sum.inr eqn).trans (hs j).symm)))
  have few := Fintype.card_le_of_injective skip si
  rw [Fintype.card_coe, Finset.card_compl, Fintype.card_fin, Fintype.card_fin] at few
  have rle : A.rank ≤ 31 := A.rank_le_card_width.trans_eq (Fintype.card_fin _)
  dsimp [d] at few
  refine ⟨S,by omega,⟨pick,?_⟩,?_⟩
  · intro i j eqn
    exact Subtype.ext (inj ((hp i).trans ((congrArg Sum.inl eqn).trans (hp j).symm)))
  · intro i
    have member := hg i
    rw [hp i] at member
    change A i (pick i) ≠ 0
    simpa [aug, neighbors] using member

theorem cover_matching (L : List Box) (bound : L.length ≤ 17)
    (good : ∀ r ∈ L, ∀ i ∈ r.1, ∀ j ∈ r.2, incidence i j = false)
    (cover : ∀ i j, incidence i j = false → ∃ r ∈ L, i ∈ r.1 ∧ j ∈ r.2) :
    ∃ S : Finset V, 14 ≤ S.card ∧ ∃ f : S ↪ V, ∀ i : S, incidence i (f i) = false ∧
      0 < multiplicity L.get i (f i) ∧ Even (multiplicity L.get i (f i)) := by
  obtain ⟨S, hs, f, hf⟩ := support_matching (overlapMatrix L.get)
  exact ⟨S, (at_most_seventeen L bound).trans hs, f,
    fun i => ((cover_obstruction L good cover).2 i (f i)).mp (hf i)⟩

end Plane10008
