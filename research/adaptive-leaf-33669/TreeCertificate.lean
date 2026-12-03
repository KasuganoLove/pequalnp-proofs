import LeafCertificate
import LeafConstraints
import HardRestriction

namespace AdaptiveLeaf33669

/-- The two properties supplied by the physical classification are downward
    closure of realizable probes and dependence of the score on the probe.
    With these properties the posted tree has the required bad-leaf cube. -/
theorem tree_cube {α F : Type*} [Fintype α] [DecidableEq α] [Inhabited F]
    (tree : List (List Bool × α)) (unique : (tree.map Prod.fst).Nodup)
    (steps : List ℕ) (fits : F → Prop) (probe : F → Finset α) (score : F → ℤ)
    (down : ∀ s t : Finset α, s ⊆ t → (∃ f, fits f ∧ probe f = t) →
      ∃ f, fits f ∧ probe f = s)
    (scores : ∀ f g, fits f → fits g → probe f = probe g → score f = score g)
    (bad : ¬ ∀ a, ∃ (b : ℤ) (w : α → ℤ), ∀ f, fits f →
      walk tree (probe f) [] steps = a → score f = b + (probe f).sum w) :
    ∃ (a : List Bool) (P T : Finset α) (cube : Finset α → F),
      P = forced tree a true ∧ Disjoint P T ∧ 2 ≤ T.card ∧
      (∀ U ⊆ T, fits (cube U) ∧ walk tree (probe (cube U)) [] steps = a ∧
        probe (cube U) = P ∪ U) ∧
      T.powerset.sum (fun U => (-1 : ℤ) ^ (T.card-U.card) * score (cube U)) ≠ 0 := by
  let route (f : F) := walk tree (probe f) [] steps
  have positive (f : F) (_ : fits f) : forced tree (route f) true ⊆ probe f :=
    (constraints_of_walk tree unique (probe f) steps (route f) rfl).1
  have sub (f : F) (hf : fits f) (U : Finset α)
      (hU : U ⊆ probe f \ forced tree (route f) true) :
      ∃ g, fits g ∧ route g = route f ∧ probe g = forced tree (route f) true ∪ U := by
    obtain ⟨pos, neg⟩ := constraints_of_walk tree unique (probe f) steps (route f) rfl
    obtain ⟨g,fit,mask,yes,no⟩ := HardRestriction.realized_subcube fits probe down hf
      (forced tree (route f) true) (forced tree (route f) false) pos neg.symm U hU
    have eq := walk_of_constraints tree (probe f) (probe g) [] steps (route f) rfl yes no.symm
    exact ⟨g,fit,eq,mask⟩
  obtain ⟨a,T,cube,disj,big,allSub,diff⟩ := witness_from_downward_probes fits route probe score
    (fun a => forced tree a true) positive sub scores bad
  exact ⟨a,forced tree a true,T,cube,rfl,disj,big,allSub,diff⟩

end AdaptiveLeaf33669
