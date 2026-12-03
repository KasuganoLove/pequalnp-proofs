import TwoBranchRows

namespace Sparse8577
open Plane2872.Restriction PEqualNP.CircuitLowerBounds PEqualNP.TopForm PEqualNP.MetaComplexity

def transv {n} (σ : Equiv.Perm (Fin n)) : Edges n := Finset.univ.image (fun i => (i,σ i))

@[simp] theorem mem_transv {n} (σ : Equiv.Perm (Fin n)) (p l : Fin n) :
    (p,l) ∈ transv σ ↔ l = σ p := by simp [transv,eq_comm]

theorem transv_card {n} (σ : Equiv.Perm (Fin n)) : (transv σ).card = n := by
  rw [transv,Finset.card_image_of_injective _ (fun i j h => congrArg Prod.fst h)]
  simp

theorem transv_matching {n} (σ : Equiv.Perm (Fin n)) : matching (transv σ) := by
  constructor
  · rintro ⟨p,l⟩ hp ⟨p',l'⟩ hq he
    have hl := (mem_transv ..).mp hp
    have hl' := (mem_transv ..).mp hq
    exact Prod.ext he (hl.trans ((congrArg σ he).trans hl'.symm))
  · rintro ⟨p,l⟩ hp ⟨p',l'⟩ hq he
    have hl := (mem_transv ..).mp hp
    have hl' := (mem_transv ..).mp hq
    exact Prod.ext (σ.injective (hl.symm.trans (he.trans hl'))) he

theorem transv_sub {n} {E : Edges n} {σ : Equiv.Perm (Fin n)}
    (h : ∀ p, (p,σ p) ∈ E) : transv σ ⊆ E := by
  rintro ⟨p,l⟩ hl
  obtain rfl := (mem_transv ..).mp hl
  exact h p

theorem branching_budget {n} (E : Edges n) (σ : Equiv.Perm (Fin n)) :
    (branching E).card ≤ (E \ transv σ).card := by
  classical
  apply le_trans _ (Finset.card_image_le (s := E \ transv σ) (f := Prod.fst))
  apply Finset.card_le_card (show branching E ⊆ (E \ transv σ).image Prod.fst from ?_)
  intro p hp
  obtain ⟨l,m,ne,hl,hm⟩ := (Finset.mem_filter.mp hp).2
  have pick {j : Fin n} (hj : (p,j) ∈ E) (off : j ≠ σ p) : p ∈ (E \ transv σ).image Prod.fst :=
    Finset.mem_image.mpr ⟨(p,j),Finset.mem_sdiff.mpr ⟨hj,fun ht => off ((mem_transv ..).mp ht)⟩,rfl⟩
  by_cases eqn : l = σ p
  · exact pick hm (fun h => ne (eqn.trans h.symm))
  · exact pick hl eqn

/-- The full posted numerical inequality when the graph has at most two branching rows.
    It holds even for a full-basis implementation of the same edge function. -/
theorem bounded_shore {n} {E : Edges n} (σ : Equiv.Perm (Fin n)) (D : Circuit)
    (live : E.Nonempty) (sq : noSquare E) (spans : ∀ p, (p,σ p)∈E)
    (fan : FanInTwo D) (eq : ∀ x, circuitFun (n+n) D x = inc E x)
    (few : (branching E).card ≤ 2 ∨ (branching (transpose E)).card ≤ 2) : E.card + n ≤ D.size + 1 := by
  let M := transv σ
  have sub := transv_sub spans
  have mate := transv_matching σ
  obtain ⟨G,rep,_,_⟩ := PEqualNP.Outside.L_meta_3523 n n E M sub mate.1 mate.2
  have acyclic : G.IsAcyclic := by
    by_contra no
    have := cycle_forces_three rep sq no
    omega
  simpa [M,transv_card] using forestBound fan eq sub mate live G rep acyclic

theorem first_two_extra {n} {E : Edges n} (σ : Equiv.Perm (Fin n)) (D : Circuit)
    (live : E.Nonempty) (sq : noSquare E) (spans : ∀ p, (p,σ p)∈E)
    (fan : FanInTwo D) (eq : ∀ x, circuitFun (n+n) D x = inc E x)
    (few : E.card ≤ n+2) : E.card + n ≤ D.size+1 := by
  apply bounded_shore σ D live sq spans fan eq
  left
  have h := branching_budget E σ
  rw [Finset.card_sdiff_of_subset (transv_sub spans),transv_card] at h
  omega

def leaf {n} (E : Edges n) (σ : Equiv.Perm (Fin n)) :=
  (∃ p, ∀ j, (p,j) ∈ E → j=σ p) ∨ (∃ j, ∀ p, (p,j) ∈ E → σ p=j)

private theorem misses_one {n} {S : Finset (Fin n)} {p : Fin n} (miss : p ∉ S) : S.card < n := by
  calc
    S.card < (Finset.univ : Finset (Fin n)).card := Finset.card_lt_card (Finset.ssubset_iff_subset_ne.mpr
      ⟨Finset.subset_univ _,fun e => miss (e ▸ Finset.mem_univ p)⟩)
    _ = n := by simp

theorem small_leaf {n} {E : Edges n} (σ : Equiv.Perm (Fin n)) (D : Circuit)
    (live : E.Nonempty) (sq : noSquare E) (spans : ∀ p, (p,σ p)∈E)
    (fan : FanInTwo D) (eq : ∀ x, circuitFun (n+n) D x = inc E x)
    (degreeOne : leaf E σ) (side : n ≤ 3) : E.card + n ≤ D.size + 1 := by
  apply bounded_shore σ D live sq spans fan eq
  rcases degreeOne with ⟨p,hp⟩|⟨l,hl⟩
  · left
    have miss : p ∉ branching E := by
      intro h
      obtain ⟨a,b,ne,ha,hb⟩ := (Finset.mem_filter.mp h).2
      exact ne ((hp a ha).trans (hp b hb).symm)
    have := misses_one miss
    omega
  · right
    have miss : l ∉ branching (transpose E) := by
      intro h
      obtain ⟨a,b,ne,ha,hb⟩ := (Finset.mem_filter.mp h).2
      exact ne (σ.injective ((hl a ((mem_transpose ..).mp ha)).trans (hl b ((mem_transpose ..).mp hb)).symm))
    have := misses_one miss
    omega

theorem posted_sparse {n} (E : Edges n) (σ : Equiv.Perm (Fin n)) (C : Circuit)
    (excess : n+1 < E.card) (sq : noSquare E) (spans : ∀ p, (p,σ p)∈E)
    (ao : IsAO2 (n+n) C) (eq : ∀ x, circuitFun (n+n) C x = inc E x) (degreeOne : leaf E σ)
    (sparse : E.card = n+2 ∨ n ≤ 3 ∨ (branching E).card ≤ 2 ∨ (branching (transpose E)).card ≤ 2) :
    E.card+n ≤ C.size+1 := by
  have live : E.Nonempty := Finset.card_pos.mp (by omega)
  have fan : FanInTwo C := by
    intro g hg
    rcases ao.1 g hg with ha|ho
    · exact ⟨Or.inl ha,(ao.2.2 g hg).le⟩
    · exact ⟨Or.inr (Or.inl ho),(ao.2.2 g hg).le⟩
  rcases sparse with bound|small|branches
  · exact first_two_extra σ C live sq spans fan eq bound.le
  · exact small_leaf σ C live sq spans fan eq degreeOne small
  · exact bounded_shore σ C live sq spans fan eq branches

end Sparse8577
