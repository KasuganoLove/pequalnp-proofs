import HistogramAggregation

namespace Histogram33605

abbrev Tape (m : ℕ) := Fin m → Bool

def takeTape (t : ℕ) {m : ℕ} (v : Tape (m+t)) : Tape m := fun i => v (Fin.castAdd t i)

private def splitEvent (m t : ℕ) (event : Tape m → Prop) :
    {v : Tape (m+t) // event (takeTape t v)} ≃ ({v : Tape m // event v} × Tape t) where
  toFun v := (⟨takeTape t v.1,v.2⟩,fun i => v.1 (Fin.natAdd m i))
  invFun p := ⟨Fin.addCases p.1.1 p.2, by
    have h : takeTape t (Fin.addCases (motive := fun _ => Bool) p.1.1 p.2) = p.1.1 := by
      funext i; exact Fin.addCases_left i
    rw [h]; exact p.1.2⟩
  left_inv v := by
    apply Subtype.ext
    funext i
    refine Fin.addCases ?_ ?_ i <;> intro j <;> simp [takeTape,Fin.addCases_left,Fin.addCases_right]
  right_inv p := by
    apply Prod.ext
    · apply Subtype.ext
      funext i
      simp [takeTape,Fin.addCases_left]
    · funext i
      simp [Fin.addCases_right]

theorem count_prefix_event (m t : ℕ) (event : Tape m → Prop) :
    Nat.card {v : Tape (m+t) // event (takeTape t v)} =
      Nat.card {v : Tape m // event v} * 2^t := by
  rw [Nat.card_congr (splitEvent m t event),Nat.card_prod]
  congr 1
  simp [Tape,Nat.card_eq_fintype_card]

theorem prefix_bad_bound (m t p : ℕ) (event : Tape m → Prop)
    (h : p * Nat.card {v : Tape m // event v} ≤ 2^m) :
    p * Nat.card {v : Tape (m+t) // event (takeTape t v)} ≤ 2^(m+t) := by
  rw [count_prefix_event,← Nat.mul_assoc,pow_add]
  exact Nat.mul_le_mul_right _ h

/-- Failure and success cardinalities are complementary for a deterministic
    predicate on every finite tape, including when the predicate is false everywhere. -/
theorem success_of_bad_bound (ell a : ℕ) (good : Tape ell → Prop)
    (hb : 2^a * Nat.card {v : Tape ell // ¬good v} ≤ 2^ell) :
    (2^a-1)*2^ell ≤ 2^a * Nat.card {v : Tape ell // good v} := by
  classical
  have split := Fintype.card_subtype_compl good
  have total : Fintype.card (Tape ell) = 2^ell := by simp [Tape]
  simp only [Nat.card_eq_fintype_card] at hb ⊢
  rw [split,total] at hb
  have enough : Fintype.card {v : Tape ell // good v} ≤ 2^ell :=
    (Fintype.card_subtype_le _).trans_eq total
  have eqn := Nat.sub_add_cancel enough
  have pos : 0 < 2^a := pow_pos (by decide) _
  rw [Nat.sub_mul,Nat.one_mul]
  have calcSum := congrArg (fun x => 2^a*x) eqn
  simp only [Nat.mul_add] at calcSum
  omega

end Histogram33605
