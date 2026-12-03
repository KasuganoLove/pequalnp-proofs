import FourPoints

namespace Boundary18862

theorem points_closed (s : Finset V) (hs : s.card ≤ 3) : closeP (s : Set V) = s := by
  classical
  apply Set.Subset.antisymm _ (sub_close _)
  intro p hp
  by_contra hn
  let covered := s.biUnion (fun i => star i ∩ star p)
  have hcount : covered.card ≤ 3 := calc
    covered.card ≤ ∑ i ∈ s, (star i ∩ star p).card := Finset.card_biUnion_le
    _ ≤ ∑ _i ∈ s, 1 := Finset.sum_le_sum (fun i hi => pair_overlap i p (by rintro rfl; exact hn hi))
    _ ≤ 3 := by simpa using hs
  obtain ⟨l,hl⟩ := Finset.sdiff_nonempty_of_card_lt_card
    (show covered.card < (star p).card by rw [degree_four]; omega)
  obtain ⟨hlp,hnc⟩ := Finset.mem_sdiff.mp hl
  have incP : Inc p l := by simpa [Inc,star,hits] using hlp
  apply hp l _ incP
  intro i hi hil
  apply hnc
  exact Finset.mem_biUnion.mpr ⟨i,hi,Finset.mem_inter.mpr ⟨by simpa [star,hits,Inc] using hil,hlp⟩⟩

def join (x y : A) : A := fun k => x k || y k
def primeTest (g : Set A) : Prop := ∀ x y, join x y ∈ g → x ∈ g ∨ y ∈ g

theorem different_triples {s t : Finset V} (hs : s.card = 3) (ht : t.card = 3)
    (hst : s ≠ t) : join (negative (s : Set V)) (negative (t : Set V)) ∈ target := by
  classical
  have hc := points_closed s (by omega)
  have hns : ¬ t ⊆ s := fun h => hst (Finset.eq_of_subset_of_card_le h (by omega)).symm
  obtain ⟨p,hpt,hps⟩ := Finset.not_subset.mp hns
  have hm : p ∉ closeP (s : Set V) := by simpa [hc] using hps
  change ¬ (∀ l ∈ avoidL (s : Set V), ¬ Inc p l) at hm
  push Not at hm
  obtain ⟨l,hl,hpl⟩ := hm
  refine ⟨p,l,hpl,?_,?_⟩
  · have q := (layout_pt (closeP (t : Set V)) (avoidL (t : Set V)) p).mpr (sub_close _ hpt)
    simp [join,negative,q]
  · have q := (layout_ln (closeP (s : Set V)) (avoidL (s : Set V)) l).mpr hl
    simp [join,negative,q]

noncomputable def bank (xs : List (Set A)) : Finset (Set A) := by
  classical exact {∅, Set.univ} ∪ (Finset.univ.image (fun k => {x : A | x k = true})) ∪ xs.toFinset

theorem in_bank (xs : List (Set A)) {g} (hg : g ∈ inputs ∪ (↑xs.toFinset : Set (Set A))) :
    g ∈ bank xs := by
  classical
  simpa [inputs,bank,or_assoc] using hg

theorem bank_card (xs : List (Set A)) : (bank xs).card ≤ 28 + xs.length := by
  classical
  let bases : Finset (Set A) := {∅, Set.univ}
  let vars : Finset (Set A) := Finset.univ.image (fun k => {x : A | x k = true})
  have hb : bases.card ≤ 2 := Finset.card_le_two
  have hv : vars.card ≤ 26 := (Finset.card_image_le.trans (by simp))
  have h1 := Finset.card_union_le bases vars
  have h2 := Finset.card_union_le (bases ∪ vars) xs.toFinset
  have h3 := List.toFinset_card_le xs
  change (bases ∪ vars ∪ xs.toFinset).card ≤ _
  omega

theorem base_prime {g} (hg : g ∈ inputs) : primeTest g := by
  rcases hg with ((h|h)|⟨k,rfl⟩)
  · subst g; exact fun _ _ h => h.elim
  · have : g = Set.univ := h
    subst g; exact fun _ _ _ => Or.inl (Set.mem_univ _)
  · intro x y h
    exact Bool.or_eq_true_iff.mp h

/-- Every join-producing step is semantically a clause. Meets may be shared arbitrarily. -/
def layered (xs : List (Set A)) : Prop := by
  classical exact ∀ (k : Nat) (g : Set A), xs[k]? = some g →
    primeTest g ∨ ∃ a ∈ inputs ∪ ↑(xs.take k).toFinset,
      ∃ b ∈ inputs ∪ ↑(xs.take k).toFinset, g = a ∩ b

theorem descend (xs : List (Set A)) (h : layered xs) (x : A) :
    ∀ (i : Nat) (g : Set A), xs[i]? = some g → target ⊆ g → x ∉ g →
    ∃ c ∈ bank xs, primeTest c ∧ target ⊆ c ∧ x ∉ c := by
  classical
  intro i
  induction i using Nat.strong_induction_on with
  | ind i ih =>
    intro g hg htg hno
    rcases h i g hg with hp|⟨a,ha,b,hb,rfl⟩
    · exact ⟨g,in_bank xs (Or.inr (List.mem_toFinset.mpr (List.mem_iff_getElem?.mpr ⟨i,hg⟩))),hp,htg,hno⟩
    · have go : ∀ c ∈ inputs ∪ (↑(xs.take i).toFinset : Set (Set A)), target ⊆ c → x ∉ c →
          ∃ d ∈ bank xs, primeTest d ∧ target ⊆ d ∧ x ∉ d := by
        intro c hc hcT hcx
        rcases hc with hi|ht
        · exact ⟨c,in_bank xs (Or.inl hi),base_prime hi,hcT,hcx⟩
        · obtain ⟨j,hj⟩ := List.mem_iff_getElem?.mp (List.mem_toFinset.mp ht)
          have hjlt : j < i := lt_of_lt_of_le (List.getElem?_eq_some_iff.mp hj).choose (by simp)
          rw [List.getElem?_take_of_lt hjlt] at hj
          exact ih j hjlt c hj hcT hcx
      rcases not_and_or.mp hno with hna|hnb
      · exact go a ha (fun _ ht => (htg ht).1) hna
      · exact go b hb (fun _ ht => (htg ht).2) hnb

theorem few_banked_clauses_impossible (xs : List (Set A)) (small : xs.length ≤ 62)
    (h : layered xs) {a b}
    (ha : a ∈ inputs ∪ (↑xs.toFinset : Set (Set A)))
    (hb : b ∈ inputs ∪ (↑xs.toFinset : Set (Set A))) : a ∩ b ≠ target := by
  classical
  intro out
  let triples := (Finset.univ : Finset V).powersetCard 3
  have card : triples.card = 286 := by simp [triples,Finset.card_powersetCard]; decide
  have point (s : triples) : ∃ c ∈ bank xs, primeTest c ∧ target ⊆ c ∧ negative (s.val : Set V) ∉ c := by
    have no := negative_out (s.val : Set V)
    rw [← out] at no
    have one : ∀ w ∈ inputs ∪ (↑xs.toFinset : Set (Set A)),
        target ⊆ w → negative (s.val : Set V) ∉ w →
        ∃ c ∈ bank xs, primeTest c ∧ target ⊆ c ∧ negative (s.val : Set V) ∉ c := by
      intro w hw wt wx
      rcases hw with hw|hw
      · exact ⟨w,in_bank xs (Or.inl hw),base_prime hw,wt,wx⟩
      · obtain ⟨i,hi⟩ := List.mem_iff_getElem?.mp (List.mem_toFinset.mp hw)
        exact descend xs h _ i w hi wt wx
    rcases not_and_or.mp no with na|nb
    · exact one a ha (out ▸ Set.inter_subset_left) na
    · exact one b hb (out ▸ Set.inter_subset_right) nb
  choose c hc hprime htarget hreject using point
  let f : triples → bank xs := fun s => ⟨c s,hc s⟩
  have inj : Function.Injective f := by
    intro s t hst
    by_contra hne
    have diff := different_triples (Finset.mem_powersetCard.mp s.property).2
      (Finset.mem_powersetCard.mp t.property).2 (fun eq => hne (Subtype.ext eq))
    have ceq : c s = c t := congrArg Subtype.val hst
    rcases hprime s _ _ (htarget s diff) with x|y
    · exact hreject s x
    · exact hreject t (ceq ▸ y)
  have lim := Fintype.card_le_of_injective f inj
  simp only [Fintype.card_coe] at lim
  have hbank := bank_card xs
  omega

end Boundary18862
