import FullSupport

namespace Terminal18862

abbrev Label := Fin 13

/-- Index lines by the point paired to them in the offset-zero perfect matching. -/
def rev (i : Label) : Label := -i

private theorem rev_injective : Function.Injective rev := fun _ _ h => neg_injective h
private theorem paired : ∀ i : Label, inc i (rev i) = true := by decide
private theorem next_paired : ∀ i : Label, inc (i+1) (rev i) = true := by decide

def Supported (B : Set Input) (P L : Finset Label) : Prop :=
  ∀ x y : Input, (∀ i ∈ P, x (pin (.inl i)) = y (pin (.inl i))) →
    (∀ j ∈ L, x (pin (.inr (rev j))) = y (pin (.inr (rev j)))) → (x ∈ B ↔ y ∈ B)

def pointOr : Set Input := {x | ∃ p : Label, x (pin (.inl p)) = true}
def lineOr : Set Input := {x | ∃ j : Label, x (pin (.inr (rev j))) = true}

theorem support_cover {B : Set Input} {P L : Finset Label} (supp : Supported B P L)
    (positive : target ⊆ B) (nozero : (fun _ => false) ∉ B) {p j : Label}
    (hinc : inc p (rev j) = true) : p ∈ P ∨ j ∈ L := by
  by_contra! neither
  let x := base (.inl p) (.inr (rev j))
  have hx : x ∈ target := by
    refine ⟨p,rev j,of_decide_eq_true hinc,?_,?_⟩
    · change base (.inl p) (.inr (rev j)) (pin (.inl p)) = true
      simp [base]
    · change base (.inl p) (.inr (rev j)) (pin (.inr (rev j))) = true
      simp [base]
  apply nozero
  apply (supp x _ ?_ ?_).mp (positive hx)
  · intro i hi
    have he : i ≠ p := fun h => neither.1 (h ▸ hi)
    simp [x,base,he]
  · intro k hk
    have he : rev k ≠ rev j := fun h => neither.2 (rev_injective h ▸ hk)
    simp [x,base,he]

private theorem halves {P L : Finset Label}
    (paired_cover : ∀ i, i ∈ P ∨ i ∈ L)
    (cycle_cover : ∀ i, i+1 ∈ P ∨ i ∈ L)
    (budget : P.card+L.card ≤ 13) :
    (P=Finset.univ ∧ L=∅) ∨ (P=∅ ∧ L=Finset.univ) := by
  have allNames : P ∪ L = Finset.univ := by
    ext i
    simpa using paired_cover i
  have hi := Finset.card_union_add_card_inter P L
  rw [allNames] at hi
  have h13 : (Finset.univ : Finset Label).card=13 := by decide
  rw [h13] at hi
  have hempty : P ∩ L = ∅ := Finset.card_eq_zero.mp (by omega)
  have exclusive (i : Label) (hp : i ∈ P) : i ∉ L := by
    intro hl
    have := Finset.mem_inter.mpr ⟨hp,hl⟩
    rw [hempty] at this
    exact Finset.notMem_empty _ this
  by_cases h : P=∅
  · exact Or.inr ⟨h,by simpa [h] using allNames⟩
  · obtain ⟨p,hp⟩ := Finset.nonempty_iff_ne_empty.mpr h
    have succ (i) (hi : i ∈ P) : i+1 ∈ P := (cycle_cover i).resolve_right (exclusive i hi)
    let next : Label → Label := fun i => i+1
    have cycle : ∀ a b : Label, ∃ k : Fin 13, next^[k.val] a = b := by decide
    have walk (t : ℕ) : next^[t] p ∈ P := by
      induction t with
      | zero => simpa using hp
      | succ t ih => rw [Function.iterate_succ_apply']; exact succ _ ih
    have full : P = Finset.univ := by
      apply Finset.eq_univ_of_forall
      intro i
      obtain ⟨k, hk⟩ := cycle p i
      exact hk ▸ walk k.val
    exact Or.inl ⟨full,by simpa [full] using hempty⟩

/-- A terminal factor which rejects the zero input needs at least 13 raw
coordinates. At a budget of 13 it equals precisely one shore's OR. -/
theorem minimum_factor {B : Set Input} {P L : Finset Label} (supp : Supported B P L)
    (positive : target ⊆ B) (nozero : (fun _ => false) ∉ B) :
    13 ≤ P.card+L.card ∧ (P.card+L.card ≤ 13 → B=pointOr ∨ B=lineOr) := by
  have c0 := fun i => support_cover supp positive nozero (paired i)
  have c1 := fun i => support_cover supp positive nozero (next_paired i)
  have cover : P ∪ L = Finset.univ := by ext i; simpa using c0 i
  have card := Finset.card_union_le P L
  rw [cover] at card
  have h13 : (Finset.univ : Finset Label).card=13 := by decide
  rw [h13] at card
  refine ⟨card,fun budget => ?_⟩
  rcases halves c0 c1 budget with ⟨rfl,rfl⟩|⟨rfl,rfl⟩
  · left
    ext x
    constructor
    · intro hx
      by_contra h
      change ¬(∃ p : Label, x (pin (.inl p)) = true) at h
      push Not at h
      apply nozero
      exact (supp x _ (fun i _ => by simpa using h i) (by simp)).mp hx
    · rintro ⟨p,hp⟩
      let y := enable x (pin (.inr (rev p)))
      have hy : y ∈ target := by
        refine ⟨p,rev p,of_decide_eq_true (paired p),?_,?_⟩
        · change y (pin (.inl p)) = true
          simpa [y,enable] using hp
        · change y (pin (.inr (rev p))) = true
          simp [y,enable]
      exact (supp y x (fun i _ => by simp [y,enable]) (by simp)).mp (positive hy)
  · right
    ext x
    constructor
    · intro hx
      by_contra h
      change ¬(∃ j : Label, x (pin (.inr (rev j))) = true) at h
      push Not at h
      apply nozero
      exact (supp x _ (by simp) (fun j _ => by simpa using h j)).mp hx
    · rintro ⟨j,hj⟩
      let y := enable x (pin (.inl j))
      have hy : y ∈ target := by
        refine ⟨j,rev j,of_decide_eq_true (paired j),?_,?_⟩
        · change y (pin (.inl j)) = true
          simp [y,enable]
        · change y (pin (.inr (rev j))) = true
          simpa [y,enable] using hj
      exact (supp y x (by simp) (fun k _ => by simp [y,enable])).mp (positive hy)

end Terminal18862
