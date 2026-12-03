import CircuitPadding

namespace Padding8577

open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity PEqualNP.TopForm

noncomputable def Posted : Prop := by
  classical exact ∀ (x1 : ℕ) (x2 : Finset (Fin x1 × Fin x1)) (x3 : Equiv.Perm (Fin x1)) (x4 : PEqualNP.CircuitLowerBounds.Circuit), x1 + (1 : ℕ) < x2.card → x1 + x1 ≤ x4.size → (∀ (x7 x8 x9 x10 : Fin x1), x7 ≠ x8 → x9 ≠ x10 → ¬((x7, x9) ∈ x2 ∧ (x7, x10) ∈ x2 ∧ (x8, x9) ∈ x2 ∧ (x8, x10) ∈ x2)) → (∀ (x8 : Fin x1), (x8, x3 x8) ∈ x2) → PEqualNP.TopForm.IsAO2 (x1 + x1) x4 → (∀ (x10 : Fin (x1 + x1) → Bool), PEqualNP.MetaComplexity.circuitFun (x1 + x1) x4 x10 = Decidable.decide (∃ (x11 : Fin x1) (x12 : Fin x1), (x11, x12) ∈ x2 ∧ x10 (Fin.castAdd x1 x11) = Bool.true ∧ x10 (Fin.natAdd x1 x12) = Bool.true)) → ((∃ (x11 : Fin x1), ∀ (x12 : Fin x1), (x11, x12) ∈ x2 → x12 = x3 x11) ∨ ∃ (x11 : Fin x1), ∀ (x12 : Fin x1), (x12, x11) ∈ x2 → x3 x12 = x11) → x2.card + x1 ≤ x4.size + (1 : ℕ)

/-- The same scope and numerical preconditions as 8577, with the leaf disjunction removed. -/
def Unrestricted : Prop :=
  ∀ (n : ℕ) (E : Finset (Edge n)) (π : Equiv.Perm (Fin n)) (C : Circuit),
    n+1<E.card → n+n ≤ C.size → SquareFree E → (∀ i, (i,π i)∈E) →
    IsAO2 (n+n) C →
    (∀ x : Fin (n+n) → Bool, C.eval (List.ofFn x)=true ↔ flag E x) →
    E.card+n ≤ C.size+1

theorem posted_iff_unrestricted : Posted ↔ Unrestricted := by
  classical
  constructor
  · intro bound n E π C many floor rect matching ao correct
    obtain ⟨⟨p,l⟩,e⟩ := Finset.card_pos.mp (show 0<E.card by omega)
    let ones : Fin (n+n) → Bool := fun _ => true
    have active : C.eval (List.ofFn ones)=true := (correct ones).mpr ⟨p,l,e,rfl,rfl⟩
    have valid := output_valid_if_true C ones active
    have paddedCorrect (x : Fin ((n+1)+(n+1)) → Bool) :
        circuitFun _ (paddedC n C) x =
          decide (∃ p l, (p,l)∈padded E ∧ x (Fin.castAdd _ p)=true ∧ x (Fin.natAdd _ l)=true) := by
      apply Bool.eq_iff_iff.mpr
      change (paddedC n C).eval (List.ofFn x)=true ↔ decide _=true
      rw [paddedC_eval n C x valid, decide_eq_true_eq]
      change _ ↔ flag (padded E) x
      rw [padded_flag, Bool.or_eq_true, Bool.and_eq_true, correct]
    have size := bound (n+1) (padded E) (paddedPerm π) (paddedC n C)
        (by rw [padded_card]; omega) (by rw [size_paddedC];omega)
        (padded_squareFree rect) (padded_match matching) (ao_paddedC n C ao valid)
        paddedCorrect (Or.inl ⟨0,padded_leaf E⟩)
    rw [padded_card,size_paddedC] at size
    omega
  · intro unrestricted n E π C many floor rect matching ao correct _
    apply unrestricted n E π C many floor rect matching ao
    intro x
    change circuitFun _ C x=true ↔ _
    rw [correct,decide_eq_true_eq]
    rfl

end Padding8577
