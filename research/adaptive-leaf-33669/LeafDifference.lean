import Mathlib

namespace AdaptiveLeaf33669

open Finset

variable {α : Type*} [DecidableEq α]

def difference (f : Finset α → ℤ) (T : Finset α) : ℤ :=
  ∑ U ∈ T.powerset, (-1 : ℤ) ^ (T.card - U.card) * f U

theorem difference_insert (f : Finset α → ℤ) (a : α) (T : Finset α) (ha : a ∉ T) :
    difference f (insert a T) = difference (fun U => f (insert a U) - f U) T := by
  unfold difference
  rw [sum_powerset_insert ha, ← sum_add_distrib]
  apply sum_congr rfl
  intro U hU
  have sub := mem_powerset.mp hU
  have hc := card_le_card sub
  have hu : a ∉ U := fun h => ha (sub h)
  rw [card_insert_of_notMem ha, card_insert_of_notMem hu]
  have h₁ : T.card+1-U.card = (T.card-U.card)+1 := by omega
  have h₂ : T.card+1-(U.card+1) = T.card-U.card := by omega
  rw [h₁,h₂,pow_succ]
  ring

theorem constant_difference (b : ℤ) (T : Finset α) (ht : T.Nonempty) :
    difference (fun _ => b) T = 0 := by
  obtain ⟨a,ha⟩ := ht
  rw [← insert_erase ha, difference_insert _ _ _ (notMem_erase _ _)]
  simp [difference]

theorem affine_difference (b : ℤ) (w : α → ℤ) (T : Finset α) (ht : 2 ≤ T.card) :
    difference (fun U => b + U.sum w) T = 0 := by
  obtain ⟨a,ha⟩ := card_pos.mp (by omega : 0 < T.card)
  have rem : (T.erase a).Nonempty := card_pos.mp (by rw [card_erase_of_mem ha]; omega)
  rw [← insert_erase ha, difference_insert _ _ _ (notMem_erase _ _)]
  rw [← constant_difference (w a) _ rem]
  unfold difference
  apply sum_congr rfl
  intro U hU
  have hu : a ∉ U := fun h => notMem_erase a T (mem_powerset.mp hU h)
  dsimp only
  rw [sum_insert hu]
  ring

/-- On a downward-closed family, failure of an affine score is witnessed
    on a single feasible cube by a nonzero alternating difference. -/
theorem nonaffine_witness (D : Finset (Finset α)) (f : Finset α → ℤ)
    (down : ∀ T ∈ D, ∀ U ⊆ T, U ∈ D)
    (bad : ¬ ∃ (b : ℤ) (w : α → ℤ), ∀ U ∈ D, f U = b + U.sum w) :
    ∃ T ∈ D, 2 ≤ T.card ∧ (∀ U ⊆ T, U ∈ D) ∧ difference f T ≠ 0 := by
  classical
  let w (a : α) := f {a} - f ∅
  let affine (U : Finset α) := f ∅ + U.sum w
  let failures := D.filter (fun U => f U ≠ affine U)
  have nonempty : failures.Nonempty := by
    by_contra! none
    apply bad
    refine ⟨f ∅, w, ?_⟩
    intro U hU
    by_contra h
    have : U ∈ failures := mem_filter.mpr ⟨hU, h⟩
    simp [none] at this
  obtain ⟨T, hT, least⟩ := failures.exists_min_image Finset.card nonempty
  obtain ⟨feasible,wrong⟩ := mem_filter.mp hT
  have big : 2 ≤ T.card := by
    by_contra! small
    have cases' : T = ∅ ∨ T.card = 1 := by
      by_cases e : T.card=0
      · exact Or.inl (card_eq_zero.mp e)
      · exact Or.inr (by omega)
    rcases cases' with rfl | one
    · exact wrong (by simp [affine])
    · obtain ⟨a,rfl⟩ := card_eq_one.mp one
      exact wrong (by simp [affine,w])
  refine ⟨T,feasible,big,down T feasible,?_⟩
  have smallFit (U : Finset α) (hU : U ∈ T.powerset) (ne : U ≠ T) : f U = affine U := by
    by_contra h
    have sub := mem_powerset.mp hU
    have mem : U ∈ failures := mem_filter.mpr ⟨down T feasible U sub,h⟩
    have lt := card_lt_card (Finset.ssubset_iff_subset_ne.mpr ⟨sub,ne⟩)
    have ge := least U mem
    omega
  have isolate : difference f T - difference affine T = f T - affine T := by
    unfold difference
    rw [← sum_sub_distrib, sum_eq_single T]
    · simp
    · intro U hU n
      rw [smallFit U hU n, sub_self]
    · simp
  have vanishes : difference affine T = 0 := affine_difference _ _ T big
  rw [vanishes,sub_zero] at isolate
  exact fun h => wrong (sub_eq_zero.mp (isolate.symm.trans h))

end AdaptiveLeaf33669
