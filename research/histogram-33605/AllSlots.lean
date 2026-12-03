import RandomTape

namespace Histogram33605

open Finset

/-- A numerical backend for all slots of the supplied histogram. The bounds
    on individual calls are expressed on the shared tape, so the calls may
    overlap arbitrarily in their use of random bits. -/
theorem all_slots {n ell : ℕ} (X : Finset (Fin n)) (a b g : ℕ)
    (P : Fin (n/2+1) → Finset (Fin n) → ℕ)
    (Z : Tape ell → Fin (n/2+1) → Finset (Fin n) → ℕ)
    (hist : Fin (n/2+1) → ℕ)
    (count : ∀ s : Fin (n/2+1), X.powerset.sum (P s) =
      (2^X.card * ((n-s.val).factorial)^2) * hist s)
    (support : ∀ t s Y, Y ∈ X.powerset → (Z t s Y = 0 ↔ P s Y = 0))
    (capacity : (n/2+1)*2^X.card ≤ 2^g)
    (confidence : ∀ s Y, Y ∈ X.powerset →
      2^(a+g) * Nat.card {t : Tape ell //
        ¬ ((4*b-4)*P s Y ≤ Z t s Y ∧ Z t s Y ≤ (4*b+4)*P s Y)} ≤ 2^ell) :
    ∃ z : Tape ell → Fin (n/2+1) → ℕ,
      (∀ t s, z t s = normalize (X.powerset.sum (Z t s)) (2^X.card * ((n-s.val).factorial)^2)) ∧
      (∀ t s, z t s = 0 ↔ hist s = 0) ∧
      (2^a-1)*2^ell ≤ 2^a * Nat.card {t : Tape ell // ∀ s : Fin (n/2+1),
        (4*b-4)*hist s ≤ z t s ∧ z t s ≤ (4*b+4)*hist s} := by
  classical
  let D (s : Fin (n/2+1)) := 2^X.card * ((n-s.val).factorial)^2
  have hD (s) : 0 < D s := by unfold D; positivity
  let z (t : Tape ell) (s : Fin (n/2+1)) := normalize (X.powerset.sum (Z t s)) (D s)
  refine ⟨z, fun _ _ => rfl, fun t s => aggregate_zero _ (P s) (Z t s) _ _ (hD s) (count s) (support t s), ?_⟩
  let calls := (Finset.univ : Finset (Fin (n/2+1))) ×ˢ X.powerset
  let bad (i : Fin (n/2+1) × Finset (Fin n)) : Finset (Tape ell) :=
    Finset.univ.filter (fun t => ¬ ((4*b-4)*P i.1 i.2 ≤ Z t i.1 i.2 ∧
      Z t i.1 i.2 ≤ (4*b+4)*P i.1 i.2))
  let good (t : Tape ell) := ∀ s, (4*b-4)*hist s ≤ z t s ∧ z t s ≤ (4*b+4)*hist s
  apply success_of_bad_bound ell a good
  have covered : (Finset.univ.filter (fun t => ¬good t)) ⊆ calls.biUnion bad := by
    intro t ht
    by_contra absent
    apply (Finset.mem_filter.mp ht).2
    intro s
    apply aggregate _ (P s) (Z t s) _ _ _ _ (hD s) (count s)
    intro Y hY
    by_contra failed
    exact absent (Finset.mem_biUnion.mpr ⟨(s,Y),
      Finset.mem_product.mpr ⟨Finset.mem_univ _,hY⟩,Finset.mem_filter.mpr ⟨Finset.mem_univ _,failed⟩⟩)
  have branchCount : calls.card ≤ 2^g := by simpa [calls] using capacity
  have each (i) (hi : i ∈ calls) :
      (2^a*2^g)*(bad i).card ≤ Fintype.card (Tape ell) := by
    have c := confidence i.1 i.2 (Finset.mem_product.mp hi).2
    simpa [bad,Tape,Nat.card_eq_fintype_card,Fintype.card_subtype,pow_add] using c
  have union := failure_union calls bad (2^a) (2^g) (pow_pos (by decide) g) branchCount each
  have claim := (Nat.mul_le_mul_left (2^a) (Finset.card_le_card covered)).trans union
  simpa [Nat.card_eq_fintype_card,Fintype.card_subtype,Tape] using claim

end Histogram33605
