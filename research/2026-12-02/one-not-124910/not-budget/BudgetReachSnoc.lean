import NotBudget

namespace PEqualNP.Outside.NotBudgetResearch

variable {α : Type} [DecidableEq α]
  {bop : α → α → Finset α} {uop : α → Finset α}

theorem reachAvN_budget_mono {u b c : Nat} {av0 av : Finset α}
    (hr : reachAvN bop uop u b av0 av) (hle : b ≤ c) :
    reachAvN bop uop u c av0 av := by
  induction u generalizing b c av0 with
  | zero => exact hr
  | succ u ih =>
    rcases hr with skip | ⟨a, ha, d, hd, had, z, hz, tail⟩ |
      ⟨a, ha, z, hz, remaining, rfl, tail⟩
    · exact Or.inl (ih skip hle)
    · exact Or.inr (Or.inl ⟨a, ha, d, hd, had, z, hz, ih tail hle⟩)
    · exact Or.inr (Or.inr ⟨a, ha, z, hz, c - 1, by omega, ih tail (by omega)⟩)

theorem reachAvN_snoc_noop {u budget : Nat} {av0 av : Finset α}
    (hr : reachAvN bop uop u budget av0 av) :
    reachAvN bop uop (u + 1) budget av0 av := by
  exact Or.inl hr

theorem reachAvN_snoc_bop {u budget : Nat} {av0 av : Finset α} {a b z : α}
    (hr : reachAvN bop uop u budget av0 av)
    (ha : a ∈ av) (hb : b ∈ av) (hab : a ≠ b) (hz : z ∈ bop a b) :
    reachAvN bop uop (u + 1) budget av0 (insert z av) := by
  have hs : reachAvN bop uop 1 0 av (insert z av) :=
    Or.inr (Or.inl ⟨a, ha, b, hb, hab, z, hz, fun _ h => h⟩)
  simpa only [Nat.add_zero] using reachAvN_append hr hs

theorem reachAvN_snoc_uop {u budget : Nat} {av0 av : Finset α} {a z : α}
    (hr : reachAvN bop uop u budget av0 av)
    (ha : a ∈ av) (hz : z ∈ uop a) :
    reachAvN bop uop (u + 1) (budget + 1) av0 (insert z av) := by
  have hs : reachAvN bop uop 1 1 av (insert z av) :=
    Or.inr (Or.inr ⟨a, ha, z, hz, 0, rfl, fun _ h => h⟩)
  exact reachAvN_append hr hs

end PEqualNP.Outside.NotBudgetResearch
