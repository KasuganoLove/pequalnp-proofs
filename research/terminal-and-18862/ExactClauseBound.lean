import NegativeCount

namespace Boundary18862

private theorem unequal_join_aux (s t : Finset V) (hs : closeP (s : Set V) = s)
    (hn : ¬ t ⊆ s) : join (negative (s : Set V)) (negative (t : Set V)) ∈ target := by
  obtain ⟨p,hpt,hps⟩ := Finset.not_subset.mp hn
  have hm : p ∉ closeP (s : Set V) := by simpa [hs] using hps
  change ¬ (∀ l ∈ avoidL (s : Set V), ¬ Inc p l) at hm
  push Not at hm
  obtain ⟨l,hl,hpl⟩ := hm
  refine ⟨p,l,hpl,?_,?_⟩
  · have q := (layout_pt (closeP (t : Set V)) (avoidL (t : Set V)) p).mpr (sub_close _ hpt)
    simp [join,negative,q]
  · have q := (layout_ln (closeP (s : Set V)) (avoidL (s : Set V)) l).mpr hl
    simp [join,negative,q]

theorem unequal_join (s t : representatives) (hne : s ≠ t) :
    join (negative (s.val : Set V)) (negative (t.val : Set V)) ∈ target := by
  by_cases h : t.val ⊆ s.val
  · have hn : ¬ s.val ⊆ t.val := fun g => hne (Subtype.ext (Finset.Subset.antisymm g h))
    have ht := unequal_join_aux t s ((repr_iff _).mp t.property) hn
    have eqn : ∀ x y, join x y = join y x := fun x y => funext (fun k => Bool.or_comm (x k) (y k))
    rwa [eqn] at ht
  · exact unequal_join_aux _ _ ((repr_iff _).mp s.property) h

private theorem no_input {c : Set A} {x : A} (hin : c ∈ inputs) (ct : target ⊆ c) (hx : x ∉ c) : False := by
  have he : edgeTest 0 0 ∈ target := edge_in (by unfold Inc; decide)
  have hf : edgeTest 1 2 ∈ target := edge_in (by unfold Inc; decide)
  rcases hin with ((h|h)|⟨k,rfl⟩)
  · subst c; exact ct he
  · have : c = Set.univ := h
    subst c; exact hx (Set.mem_univ _)
  · have p : edgeTest 0 0 k = true := ct he
    have q : edgeTest 1 2 k = true := ct hf
    change Fin (13+13) at k
    cases k using Fin.addCases with
    | left u =>
      have h0 : u = 0 := (layout_pt ..).mp p
      have h1 : u = 1 := (layout_pt ..).mp q
      exact (by decide : (0 : V) ≠ 1) (h0.symm.trans h1)
    | right v =>
      have h0 : v = 0 := (layout_ln ..).mp p
      have h2 : v = 2 := (layout_ln ..).mp q
      exact (by decide : (0 : V) ≠ 2) (h0.symm.trans h2)

/-- Distinct maximal negatives require distinct noninput clause wires, even with sharing. -/
theorem shared_clause_floor (xs : List (Set A)) (h : layered xs) {a b}
    (ha : a ∈ inputs ∪ (↑xs.toFinset : Set (Set A)))
    (hb : b ∈ inputs ∪ (↑xs.toFinset : Set (Set A))) (out : a ∩ b = target) :
    704 ≤ xs.length := by
  classical
  have expose (s : representatives) : ∃ c ∈ xs.toFinset, primeTest c ∧ target ⊆ c ∧ negative (s.val : Set V) ∉ c := by
    let x := negative (s.val : Set V)
    have no : x ∉ target := negative_out _
    rw [← out] at no
    obtain ⟨w,hw,wt,wx⟩ : ∃ w ∈ inputs ∪ (↑xs.toFinset : Set (Set A)), target ⊆ w ∧ x ∉ w := by
      rcases not_and_or.mp no with na|nb
      · exact ⟨a,ha,out ▸ Set.inter_subset_left,na⟩
      · exact ⟨b,hb,out ▸ Set.inter_subset_right,nb⟩
    rcases hw with hi|hw
    · exact (no_input hi wt wx).elim
    · obtain ⟨i,hi⟩ := List.mem_iff_getElem?.mp (List.mem_toFinset.mp hw)
      obtain ⟨c,hc,cp,ct,cx⟩ := descend xs h x i w hi wt wx
      have hc' : c ∈ inputs ∪ (↑xs.toFinset : Set (Set A)) := by
        simpa [bank,inputs,or_assoc] using hc
      exact ⟨c,hc'.resolve_left (fun hbase => no_input hbase ct cx),cp,ct,cx⟩
  choose c hc hp ht hr using expose
  let f : representatives → xs.toFinset := fun s => ⟨c s,hc s⟩
  have inj : Function.Injective f := by
    intro s t he
    by_contra hne
    have q := hp s _ _ (ht s (unequal_join s t hne))
    have he' : c s = c t := congrArg Subtype.val he
    exact q.elim (hr s) (fun h => hr t (he' ▸ h))
  have bound := Fintype.card_le_of_injective f inj
  simp only [Fintype.card_coe,reps_count] at bound
  exact bound.trans (List.toFinset_card_le xs)

end Boundary18862
