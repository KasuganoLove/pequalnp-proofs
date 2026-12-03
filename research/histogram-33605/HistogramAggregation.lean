import Mathlib

namespace Histogram33605

open Finset

/-- Divide the sum of estimates once. Reserve zero for the zero-support case,
    including on tapes where the approximation itself fails. -/
def normalize (total divisor : ℕ) : ℕ :=
  if total = 0 then 0 else max 1 (total / divisor)

@[simp] theorem normalize_eq_zero (total divisor : ℕ) : normalize total divisor = 0 ↔ total = 0 := by
  by_cases h : total=0 <;> simp [normalize,h]

theorem normalize_bounds {T D h lo hi : ℕ} (hD : 0 < D)
    (lower : lo * (D*h) ≤ T) (upper : T ≤ hi * (D*h)) :
    lo*h ≤ normalize T D ∧ normalize T D ≤ hi*h := by
  have divLower : lo*h ≤ T/D := (Nat.le_div_iff_mul_le hD).mpr (by simpa [Nat.mul_assoc,Nat.mul_left_comm,Nat.mul_comm] using lower)
  have divUpper : T/D ≤ hi*h := Nat.div_le_of_le_mul (by simpa [Nat.mul_assoc,Nat.mul_left_comm,Nat.mul_comm] using upper)
  by_cases hT : T = 0
  · subst T
    simpa [normalize] using divLower
  · have hp : 0 < hi*h := by
      by_contra! hn
      have : hi*h = 0 := by omega
      have eqn : hi*(D*h) = D*(hi*h) := by ring
      rw [eqn,this,Nat.mul_zero] at upper
      omega
    simp only [normalize,ite_eq_right hT]
    exact ⟨divLower.trans (Nat.le_max_right ..), max_le (by omega) divUpper⟩

/-- Relative integer bounds survive the exact common-divisor identity. -/
theorem aggregate {ι : Type*} (I : Finset ι) (P Z : ι → ℕ)
    (D h lo hi : ℕ) (hd : 0<D)
    (identity : ∑ i ∈ I, P i = D*h)
    (bounds : ∀ i ∈ I, lo * P i ≤ Z i ∧ Z i ≤ hi * P i) :
    lo*h ≤ normalize (∑ i ∈ I, Z i) D ∧ normalize (∑ i ∈ I, Z i) D ≤ hi*h := by
  apply normalize_bounds hd
  · rw [←identity,Finset.mul_sum]
    exact sum_le_sum (fun i hi => (bounds i hi).1)
  · rw [←identity,Finset.mul_sum]
    exact sum_le_sum (fun i hi => (bounds i hi).2)

theorem aggregate_zero {ι : Type*} (I : Finset ι) (P Z : ι → ℕ)
    (D h : ℕ) (hd : 0<D) (identity : ∑ i ∈ I, P i = D*h)
    (support : ∀ i ∈ I, Z i = 0 ↔ P i = 0) :
    normalize (∑ i ∈ I, Z i) D = 0 ↔ h = 0 := by
  have eqn : (∑ i ∈ I, Z i) = 0 ↔ (∑ i ∈ I, P i) = 0 := by
    simp only [Finset.sum_eq_zero_iff_of_nonneg (fun _ _ => Nat.zero_le _)]
    exact forall_congr' fun i => forall_congr' fun hi => support i hi
  rw [normalize_eq_zero,eqn,identity,Nat.mul_eq_zero]
  simp [Nat.ne_of_gt hd]

/-- A common random tape can serve every branch. Only the individual
    failure-count bounds enter the union estimate. -/
theorem failure_union {ι Ω : Type*} [DecidableEq Ω] [Fintype Ω]
    (I : Finset ι) (bad : ι → Finset Ω) (p K : ℕ)
    (hK : 0<K) (branches : I.card ≤ K)
    (each : ∀ i ∈ I, (p*K)*(bad i).card ≤ Fintype.card Ω) :
    p*(I.biUnion bad).card ≤ Fintype.card Ω := by
  apply Nat.le_of_mul_le_mul_right (c := K) _ hK
  calc
    p*(I.biUnion bad).card*K ≤ p*(∑ i ∈ I, (bad i).card)*K :=
      Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ Finset.card_biUnion_le)
    _ = (p*K)*(∑ i ∈ I, (bad i).card) := by ring
    _ = ∑ i ∈ I, (p*K)*(bad i).card := Finset.mul_sum ..
    _ ≤ ∑ _i ∈ I, Fintype.card Ω := sum_le_sum each
    _ = I.card * Fintype.card Ω := by simp
    _ ≤ Fintype.card Ω * K := by simpa [Nat.mul_comm] using Nat.mul_le_mul_right (Fintype.card Ω) branches

end Histogram33605
