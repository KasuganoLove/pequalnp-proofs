import Mathlib

namespace Terminal18862

abbrev Name := Fin 13 ⊕ Fin 13
abbrev Input := Fin 26 → Bool
abbrev pin : Name ≃ Fin 26 := finSumFinEquiv

def inc (p l : Fin 13) : Bool := decide ((p.val+l.val)%13 ∈ [0,1,3,9])
def linked : Name → Name → Bool
  | .inl p, .inr l | .inr l, .inl p => inc p l
  | _, _ => false

theorem linked_self (i : Name) : linked i i = false := by cases i <;> rfl
theorem linked_comm (i j : Name) : linked i j = linked j i := by
  cases i <;> cases j <;> rfl

def target : Set Input := {x | ∃ p l : Fin 13,
  (p.val+l.val)%13 ∈ [0,1,3,9] ∧ x (Fin.castAdd 13 p) = true ∧ x (Fin.natAdd 13 l) = true}

private theorem hits (x : Input) (a b : Name) (h : linked a b = true)
    (xa : x (pin a) = true) (xb : x (pin b) = true) : x ∈ target := by
  cases a with
  | inl p =>
    cases b with
    | inl p' => contradiction
    | inr l => exact ⟨p,l,of_decide_eq_true h,xa,xb⟩
  | inr l =>
    cases b with
    | inl p => exact ⟨p,l,of_decide_eq_true h,xb,xa⟩
    | inr l' => contradiction

/-- Two private base pins may coincide. Each of u,v touches one of them,
but they do not touch one another. -/
theorem pair_witness (u v : Name) :
    ∃ a b : Name, linked u a = true ∧ linked v b = true ∧ linked a b = false := by
  have common : ∀ p q : Fin 13, ∃ l : Fin 13, inc p l = true ∧ inc q l = true := by decide
  have across : ∀ p l : Fin 13, ∃ k t : Fin 13, inc p k = true ∧ inc t l = true ∧
      inc t k = false := by decide
  have symm (p l : Fin 13) : inc p l = inc l p := by simp [inc,Nat.add_comm]
  cases u with
  | inl p =>
    cases v with
    | inl q =>
      obtain ⟨l, hp, hq⟩ := common p q
      exact ⟨.inr l,.inr l,hp,hq,rfl⟩
    | inr l =>
      obtain ⟨k,t,hp,hl,hkt⟩ := across p l
      exact ⟨.inr k,.inl t,hp,hl,hkt⟩
  | inr l =>
    cases v with
    | inl p =>
      obtain ⟨k,t,hp,hl,hkt⟩ := across p l
      exact ⟨.inl t,.inr k,hl,hp,hkt⟩
    | inr k =>
      obtain ⟨p,hl,hk⟩ := common l k
      exact ⟨.inl p,.inl p,(symm _ _).trans hl,(symm _ _).trans hk,rfl⟩

def base (a b : Name) : Input := fun j => decide (j=pin a ∨ j=pin b)
def enable (x : Input) (i : Fin 26) : Input := fun j => if j=i then true else x j

private theorem base_rejected (a b : Name) (h : linked a b = false) :
    base a b ∉ target := by
  rintro ⟨p,l,incidence,hp,hl⟩
  have hp' : Sum.inl p = a ∨ Sum.inl p = b := by
    change base a b (pin (.inl p)) = true at hp
    simpa [base] using hp
  have hl' : Sum.inr l = a ∨ Sum.inr l = b := by
    change base a b (pin (.inr l)) = true at hl
    simpa [base] using hl
  have e : linked (Sum.inl p) (.inr l) = true := decide_eq_true incidence
  rcases hp' with hp | hp <;> rcases hl' with hl | hl <;> rw [hp,hl] at e
  · simp [linked_self] at e
  · simp [h] at e
  · rw [linked_comm, h] at e
    contradiction
  · simp [linked_self] at e

/-- Ignoring one variable preserves membership whenever only that bit changes. -/
def Misses (S : Set Input) (i : Fin 26) : Prop :=
  ∀ x y : Input, (∀ j, j ≠ i → x j = y j) → (x ∈ S ↔ y ∈ S)

private theorem flip_member {u a b : Name} (h : linked u a = true) :
    enable (base a b) (pin u) ∈ target := by
  apply hits _ u a h <;> simp [enable,base]

/-- Every ordered pair of pins has a base at which each pin, on its own,
flips the output from false to true. -/
theorem two_flips (i j : Fin 26) : ∃ x : Input,
    x ∉ target ∧ enable x i ∈ target ∧ enable x j ∈ target := by
  obtain ⟨u, rfl⟩ := pin.surjective i
  obtain ⟨v, rfl⟩ := pin.surjective j
  obtain ⟨a,b,hu,hv,h⟩ := pair_witness u v
  refine ⟨base a b,base_rejected a b h,flip_member hu,?_⟩
  apply hits _ v b hv <;> simp [enable,base]

/-- This obstruction applies to arbitrary terminal factors, without a
monotonicity assumption on those factors. -/
theorem full_operand (A B : Set Input) (out : A ∩ B = target) :
    (∀ i, ¬Misses A i) ∨ (∀ j, ¬Misses B j) := by
  classical
  by_contra! h
  obtain ⟨⟨i,hi⟩,⟨j,hj⟩⟩ := h
  obtain ⟨x,hno,hleft,hright⟩ := two_flips i j
  rw [←out] at hno hleft hright
  have ha : x ∈ A := (hi x (enable x i) (fun k hk => by simp [enable,hk])).mpr hleft.1
  have hb : x ∈ B := (hj x (enable x j) (fun k hk => by simp [enable,hk])).mpr hright.2
  exact hno ⟨ha,hb⟩

end Terminal18862
