import LeafDifference

namespace AdaptiveLeaf33669

open Finset

/-- When each leaf's physical scores are exactly represented on a downward-closed
    family of residual masks, failure of affine fitting supplies the physical
    Boolean cube and alternating sum used in the negative certificate. -/
theorem physical_cube {α F A : Type*} [DecidableEq α]
    (fits : F → Prop) (route : F → A) (probe : F → Finset α) (score : F → ℤ)
    (P : A → Finset α) (D : A → Finset (Finset α))
    (witness : A → Finset α → F)
    (down : ∀ a T, T ∈ D a → ∀ U ⊆ T, U ∈ D a)
    (separate : ∀ a U, U ∈ D a → Disjoint (P a) U)
    (realize : ∀ a U, U ∈ D a →
      fits (witness a U) ∧ route (witness a U) = a ∧
        probe (witness a U) = P a ∪ U)
    (recover : ∀ a f, fits f → route f = a →
      ∃ U ∈ D a, probe f = P a ∪ U ∧ score f = score (witness a U))
    (bad : ¬ ∀ a, ∃ (b : ℤ) (w : α → ℤ),
      ∀ f, fits f → route f = a → score f = b + (probe f).sum w) :
    ∃ a T, Disjoint (P a) T ∧ 2 ≤ T.card ∧
      (∀ U ⊆ T, fits (witness a U) ∧ route (witness a U) = a ∧
        probe (witness a U) = P a ∪ U) ∧
      difference (fun U => score (witness a U)) T ≠ 0 := by
  classical
  obtain ⟨a, hbad⟩ := not_forall.mp bad
  have fail : ¬ ∃ (b : ℤ) (w : α → ℤ), ∀ U ∈ D a, score (witness a U) = b + U.sum w := by
    rintro ⟨b,w,fit⟩
    apply hbad
    refine ⟨b - (P a).sum w,w,?_⟩
    intro f hf hr
    obtain ⟨U,hU,mask,value⟩ := recover a f hf hr
    rw [value,fit U hU,mask,sum_union (separate a U hU)]
    ring
  obtain ⟨T,hT,big,allSub,alt⟩ := nonaffine_witness (D a) _ (down a) fail
  exact ⟨a,T,separate a T hT,big,
    fun U hU => realize a U (allSub U hU),alt⟩

/-- This form only needs pointwise facts about physical realizations.
    No choice of a canonical representative is part of its assumptions. -/
theorem witness_from_downward_probes {α F A : Type*} [Fintype α] [DecidableEq α] [Inhabited F]
    (fits : F → Prop) (route : F → A) (probe : F → Finset α) (score : F → ℤ)
    (P : A → Finset α)
    (positive : ∀ f, fits f → P (route f) ⊆ probe f)
    (downward : ∀ f, fits f → ∀ U ⊆ probe f \ P (route f),
      ∃ g, fits g ∧ route g = route f ∧ probe g = P (route f) ∪ U)
    (scores : ∀ f g, fits f → fits g → probe f = probe g → score f = score g)
    (bad : ¬ ∀ a, ∃ (b : ℤ) (w : α → ℤ),
      ∀ f, fits f → route f = a → score f = b + (probe f).sum w) :
    ∃ (a : A) (T : Finset α) (cube : Finset α → F), Disjoint (P a) T ∧ 2 ≤ T.card ∧
      (∀ U ⊆ T, fits (cube U) ∧ route (cube U) = a ∧ probe (cube U) = P a ∪ U) ∧
      difference (fun U => score (cube U)) T ≠ 0 := by
  classical
  let actual (a : A) (U : Finset α) (f : F) :=
    fits f ∧ route f = a ∧ probe f = P a ∪ U
  let D (a : A) : Finset (Finset α) :=
    Finset.univ.filter (fun U => Disjoint (P a) U ∧ ∃ f, actual a U f)
  let representative (a : A) (U : Finset α) : F :=
    if h : ∃ f, actual a U f then h.choose else default
  have spec (a : A) (U : Finset α) (hU : U ∈ D a) :
      Disjoint (P a) U ∧ actual a U (representative a U) := by
    obtain ⟨sep,ex⟩ := (Finset.mem_filter.mp hU).2
    exact ⟨sep, by simpa [representative,ex] using ex.choose_spec⟩
  obtain ⟨a,T,disj,sz,sub,diff⟩ := physical_cube fits route probe score P D representative
    (by
      intro a T hT U sub
      obtain ⟨sep,fit,path,mask⟩ := spec a T hT
      have rem : probe (representative a T) \ P a = T := by
        ext e
        simp only [mask, Finset.mem_sdiff, Finset.mem_union]
        constructor
        · rintro ⟨h,hn⟩
          exact h.resolve_left hn
        · intro h
          exact ⟨Or.inr h, fun hp => Finset.disjoint_left.mp sep hp h⟩
      obtain ⟨g,hg,rg,mg⟩ := downward _ fit U (by rwa [path,rem])
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,
        sep.mono_right sub, g,hg,rg.trans path, by rwa [path] at mg⟩)
    (fun a U hU => (spec a U hU).1)
    (fun a U hU => (spec a U hU).2)
    (by
      intro a f fit path
      have sub : P a ⊆ probe f := path ▸ positive f fit
      let U := probe f \ P a
      have sep : Disjoint (P a) U := Finset.disjoint_sdiff
      have m : probe f = P a ∪ U := (Finset.union_sdiff_of_subset sub).symm
      have hf : U ∈ D a := Finset.mem_filter.mpr ⟨Finset.mem_univ _,sep,f,fit,path,m⟩
      have hrep := (spec a U hf).2
      exact ⟨U,hf,m,scores f _ fit hrep.1 (m.trans hrep.2.2.symm)⟩)
    bad
  exact ⟨a,T,representative a,disj,sz,sub,diff⟩

end AdaptiveLeaf33669
