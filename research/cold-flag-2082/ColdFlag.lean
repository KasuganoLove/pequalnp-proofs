import Mathlib

namespace ColdFlag2082

abbrev V := Fin 13
abbrev Mask := Fin 26 → Bool
def P (i : V) : Fin 26 := Fin.castAdd 13 i
def L (i : V) : Fin 26 := Fin.natAdd 13 i
def incidence (p l : V) := p = l ∨ p = l + 1 ∨ p = l + 3 ∨ p = l + 9
def target : Set Mask := {x | ∃ p l, incidence p l ∧ x (P p) = true ∧ x (L l) = true}
def single (i : Fin 26) : Mask := fun k => decide (k = i)
def pair (i j : Fin 26) : Mask := fun k => decide (k = i ∨ k = j)
def factors (a b : Set Mask) : Prop := a ∩ b = target
def up (a : Set Mask) : Prop := ∀ x y : Mask, (∀ k, x k = true → y k = true) → x ∈ a → y ∈ a

private theorem whole (a b : Set Mask) (ha : up a) (hb : up b) (eqn : factors a b)
    {i j : Fin 26} (hi : single i ∈ a) (hj : single j ∈ b) : pair i j ∈ target := by
  rw [← eqn]
  exact ⟨ha _ _ (fun k hk => by simp only [single,decide_eq_true_eq] at hk; simp [pair,hk]) hi,
    hb _ _ (fun k hk => by simp only [single,decide_eq_true_eq] at hk; simp [pair,hk]) hj⟩

def color (a b : Set Mask) (t : V) : Prop :=
  (single (P t) ∈ a ∧ single (L t) ∈ b) ∨ (single (P t) ∈ b ∧ single (L t) ∈ a)

private theorem single_bad (i : Fin 26) : single i ∉ target := by
  rintro ⟨p,l,_,hp,hl⟩
  have h1 : P p = i := decide_eq_true_eq.mp hp
  have h2 : L l = i := decide_eq_true_eq.mp hl
  have h := congrArg Fin.val (h1.trans h2.symm)
  simp [P,L] at h
  omega

private theorem bichrome {a b} (eqn : factors a b) (t : V)
    (h : ¬ ((single (P t) ∉ a ∧ single (L t) ∉ a) ∨ (single (P t) ∉ b ∧ single (L t) ∉ b))) :
    color a b t := by
  classical
  have dis (k : Fin 26) (hk : single k ∈ a) (hk' : single k ∈ b) := single_bad k (eqn ▸ (show single k ∈ a ∩ b from ⟨hk,hk'⟩))
  unfold color
  by_cases ha : single (P t) ∈ a
  · left
    refine ⟨ha,?_⟩
    by_contra hnb
    exact h (Or.inr ⟨fun u => dis _ ha u,hnb⟩)
  · right
    have hl : single (L t) ∈ a := by by_contra n; exact h (Or.inl ⟨ha,n⟩)
    refine ⟨?_,hl⟩
    by_contra hn
    exact h (Or.inr ⟨hn,fun u => dis _ hl u⟩)

private theorem nonedge : pair (P 0) (L 1) ∉ target := by
  unfold target; change ¬ ∃ p l : V, incidence p l ∧ _ ∧ _
  unfold incidence pair P L
  decide +kernel

private theorem same_points : pair (P 0) (P 1) ∉ target := by
  unfold target; change ¬ ∃ p l : V, incidence p l ∧ _ ∧ _
  unfold incidence pair P L
  decide +kernel

/-- For any monotone factorization, some operand rejects both singleton endpoints of one
    of two fixed diagonal flags. Only the missing cross incidence and same-shore pairs are used. -/
theorem two_diagonal_flags (a b : Set Mask) (ha : up a) (hb : up b) (eqn : factors a b) :
    ∃ t : V, (t = 0 ∨ t = 1) ∧
      ((single (P t) ∉ a ∧ single (L t) ∉ a) ∨ (single (P t) ∉ b ∧ single (L t) ∉ b)) := by
  classical
  by_contra no
  have col (t : V) (h : t = 0 ∨ t = 1) : color a b t :=
    bichrome eqn t (fun cold => no ⟨t,h,cold⟩)
  have rev : factors b a := by simpa [factors,Set.inter_comm] using eqn
  rcases col 0 (Or.inl rfl) with h0|h0 <;> rcases col 1 (Or.inr rfl) with h1|h1
  · exact nonedge (whole a b ha hb eqn h0.1 h1.2)
  · exact same_points (whole a b ha hb eqn h0.1 h1.1)
  · exact same_points (whole b a hb ha rev h0.1 h1.1)
  · exact nonedge (whole b a hb ha rev h0.1 h1.2)

end ColdFlag2082
