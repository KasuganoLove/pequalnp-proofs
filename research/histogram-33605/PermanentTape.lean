import AllSlots

namespace Histogram33605

def readPrefix {m ell : ℕ} (h : m ≤ ell) (t : Tape ell) : Tape m :=
  fun i => t (i.castLE h)

theorem bad_on_prefix {ell m : ℕ} (h : m ≤ ell) (p : ℕ) (event : Tape m → Prop)
    (hb : p * Nat.card {v : Tape m // event v} ≤ 2^m) :
    p * Nat.card {t : Tape ell // event (readPrefix h t)} ≤ 2^ell := by
  obtain ⟨d,rfl⟩ := Nat.exists_eq_add_of_le h
  exact prefix_bad_bound m d p event hb

def extraConfidence {n : ℕ} (X : Finset (Fin n)) := Nat.clog 2 (n/2+1) + X.card

/-- Use the actual matrix orders and factorial normalization in L-meta-33604.
    Each estimator may read a different prefix of the very same tape. -/
theorem permanent_histogram {n ell : ℕ} (X : Finset (Fin n)) (a b : ℕ)
    (A : (s : Fin (n/2+1)) → Finset (Fin n) →
      Matrix (Fin (2*n-s.val)) (Fin (2*n-s.val)) ℕ)
    (hist : Fin (n/2+1) → ℕ)
    (identity : ∀ s : Fin (n/2+1),
      X.powerset.sum (fun Y => (A s Y).permanent) = 2^X.card * ((n-s.val).factorial)^2 * hist s)
    (len : Fin (n/2+1) → Finset (Fin n) → ℕ) (within : ∀ s Y, len s Y ≤ ell)
    (estimate : ∀ s Y, Tape (len s Y) → ℕ)
    (support : ∀ s Y, Y ∈ X.powerset → ∀ tape, estimate s Y tape = 0 ↔ (A s Y).permanent = 0)
    (confidence : ∀ s Y, Y ∈ X.powerset →
      2^(a+extraConfidence X) * Nat.card {v : Tape (len s Y) //
        ¬ ((4*b-4)*(A s Y).permanent ≤ estimate s Y v ∧
           estimate s Y v ≤ (4*b+4)*(A s Y).permanent)} ≤ 2^(len s Y)) :
    ∃ z : Tape ell → Fin (n/2+1) → ℕ,
      (∀ t s, z t s = normalize
        (X.powerset.sum (fun Y => estimate s Y (readPrefix (within s Y) t)))
        (2^X.card * ((n-s.val).factorial)^2)) ∧
      (∀ t s, z t s = 0 ↔ hist s = 0) ∧
      (2^a-1)*2^ell ≤ 2^a * Nat.card {t : Tape ell // ∀ s : Fin (n/2+1),
        (4*b-4)*hist s ≤ z t s ∧ z t s ≤ (4*b+4)*hist s} := by
  refine all_slots X a b (extraConfidence X) (fun s Y => (A s Y).permanent)
    (fun t s Y => estimate s Y (readPrefix (within s Y) t)) hist identity
    (fun t s Y h => support s Y h _) ?_ ?_
  · rw [extraConfidence,pow_add]
    exact Nat.mul_le_mul_right _ (Nat.le_pow_clog (by decide : 1 < 2) _)
  · intro s Y h
    exact bad_on_prefix (within s Y) _ _ (confidence s Y h)

end Histogram33605
