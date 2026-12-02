import Baseline125422
import NotBudget
import BudgetCompute

namespace PEqualNP.Outside.NotBudgetResearch

open PEqualNP.Outside.V_meta_125422__k13_aux
open PEqualNP.Research.NotBudgetCompute

theorem baseCases_traceN_legacy {α : Type} [DecidableEq α]
    {bop : α → α → Finset α} {uop : α → Finset α} {goal : α}
    {zs : List α} {budget : Nat} {s : Finset α}
    (h : liveTraceN bop uop goal zs budget s) :
    PEqualNP.Outside.V_meta_125422__k13_aux.liveTrace bop uop goal zs s := by
  induction zs generalizing budget s with
  | nil => exact h
  | cons z zs ih =>
    rcases h with ⟨cost, _, s', ⟨A, rest, hok, hz, hs, hs'⟩, htail⟩
    have hok' : PEqualNP.Outside.V_meta_125422__k13_aux.stepOk bop uop A z := by
      rcases hok with ⟨_, hb⟩ | ⟨_, hu⟩
      · exact Or.inl hb
      · exact Or.inr hu
    exact ⟨s', ⟨A, rest, hok', hz, hs, hs'⟩, ih htail⟩

-- With no unary budget, any set closed under the binary operations remains invariant.
theorem liveTraceN_zero_mem_closed {α : Type} [DecidableEq α]
    {bop : α → α → Finset α} {uop : α → Finset α} {goal : α}
    {zs : List α} {s closed : Finset α}
    (hclosed : ∀ a ∈ closed, ∀ b ∈ closed, ∀ z ∈ bop a b, z ∈ closed)
    (h : liveTraceN bop uop goal zs 0 s) (hs : s ⊆ closed) : goal ∈ closed := by
  induction zs generalizing s with
  | nil =>
    change s = {goal} at h
    rw [h] at hs
    exact hs (Finset.mem_singleton_self _)
  | cons z zs ih =>
    rcases h with ⟨cost, hcost, s', ⟨A, rest, hok, _, hs0, hs'⟩, htail⟩
    have hc : cost = 0 := by omega
    subst cost
    rcases hok with ⟨_, a, b, _, rfl, hz⟩ | ⟨hbad, _⟩
    · have ha : a ∈ closed := by
        apply hs; rw [hs0]; exact Finset.mem_union_left _ (by simp)
      have hb : b ∈ closed := by
        apply hs; rw [hs0]; exact Finset.mem_union_left _ (by simp)
      have hr : rest ⊆ closed := by
        intro x hx; apply hs; rw [hs0]; exact Finset.mem_union_right _ hx
      apply ih htail
      rw [hs']
      exact Finset.insert_subset_iff.mpr ⟨hclosed a ha b hb z hz, hr⟩
    · omega

def baseCases_four (a b : Nat) : Finset Nat := {a, b, a &&& b, a ||| b}

lemma baseCases_four_closed (a b : Nat) {x y : Nat}
    (hx : x ∈ baseCases_four a b) (hy : y ∈ baseCases_four a b) :
    x &&& y ∈ baseCases_four a b ∧ x ||| y ∈ baseCases_four a b := by
  simp only [baseCases_four, Finset.mem_insert, Finset.mem_singleton] at hx hy ⊢
  rcases hx with hx | hx | hx | hx <;>
    rcases hy with hy | hy | hy | hy <;> rw [hx, hy] <;> constructor
  all_goals first
    | (left; apply Nat.eq_of_testBit_eq; intro r
       simp only [Nat.testBit_land, Nat.testBit_lor]
       cases a.testBit r <;> cases b.testBit r <;> rfl)
    | (right; left; apply Nat.eq_of_testBit_eq; intro r
       simp only [Nat.testBit_land, Nat.testBit_lor]
       cases a.testBit r <;> cases b.testBit r <;> rfl)
    | (right; right; left
       first
       | rfl
       | (apply Nat.eq_of_testBit_eq; intro r
          simp only [Nat.testBit_land, Nat.testBit_lor]
          cases a.testBit r <;> cases b.testBit r <;> rfl))
    | (right; right; right
       first
       | rfl
       | (apply Nat.eq_of_testBit_eq; intro r
          simp only [Nat.testBit_land, Nat.testBit_lor]
          cases a.testBit r <;> cases b.testBit r <;> rfl))

lemma baseCases_zero_four {M target a b : Nat} {zs : List Nat} {s : Finset Nat}
    (h : liveTraceN (bopM M) (uopM M) target zs 0 s)
    (hs : s ⊆ baseCases_four a b) : target ∈ baseCases_four a b := by
  apply liveTraceN_zero_mem_closed (h := h) (hs := hs)
  intro x hx y hy z hz
  have hz' := (Finset.mem_filter.mp hz).1
  simp only [Finset.mem_insert, Finset.mem_singleton] at hz'
  rcases hz' with rfl | rfl
  · exact (baseCases_four_closed a b hx hy).1
  · exact (baseCases_four_closed a b hx hy).2

lemma reach1N_complete {M target budget : Nat} {zs : List Nat} {ws : List W}
    (hnd : (ws.map W.tt).Nodup)
    (h : liveTraceN (bopM M) (uopM M) target zs budget (ws.map W.tt).toFinset)
    (hle : zs.length ≤ 1) :
    reach1N target (M ^^^ target) budget ws = true := by
  have hold := reach1W_complete hnd (baseCases_traceN_legacy h) hle
  cases ws with
  | nil => simp [reach1W] at hold
  | cons a rest =>
    cases rest with
    | nil =>
      by_cases hb : budget = 0
      · subst budget
        have hm := baseCases_zero_four (a := a.tt) (b := a.tt) h (by simp [baseCases_four])
        have ht : target = a.tt := by simpa [baseCases_four] using hm
        simp [reach1N, ht]
      · have hp : 0 < budget := Nat.pos_of_ne_zero hb
        simpa [reach1N, reach1W, orB_eq, hp] using hold
    | cons b rest =>
      cases rest with
      | nil => simpa [reach1N, reach1W, orB_eq, land_eq, lor_eq] using hold
      | cons c rest => simp [reach1W] at hold

lemma reach2N_complete {M target budget : Nat} {zs : List Nat} {ws : List W}
    (hnd : (ws.map W.tt).Nodup)
    (hsub : ∀ w ∈ ws, w.tt &&& M = w.tt) (ht0 : target ≠ 0) (ht1 : target ≠ M)
    (h : liveTraceN (bopM M) (uopM M) target zs budget (ws.map W.tt).toFinset)
    (hle : zs.length ≤ 2) :
    reach2N M target (M ^^^ target) budget ws = true := by
  have hold := reach2W_complete hnd hsub ht0 ht1 (baseCases_traceN_legacy h) hle
  cases ws with
  | nil => simp [reach2W] at hold
  | cons a rest =>
    cases rest with
    | nil =>
      by_cases hb : budget = 0
      · subst budget
        have hm := baseCases_zero_four (a := a.tt) (b := a.tt) h (by simp [baseCases_four])
        have ht : target = a.tt := by simpa [baseCases_four] using hm
        simp [reach2N, ht]
      · have hp : 0 < budget := Nat.pos_of_ne_zero hb
        simpa [reach2N, reach2W, orB_eq, hp] using hold
    | cons b rest =>
      cases rest with
      | nil =>
        by_cases hb : budget = 0
        · subst budget
          have hm := baseCases_zero_four (a := a.tt) (b := b.tt) h (by simp [baseCases_four])
          simp only [baseCases_four, Finset.mem_insert, Finset.mem_singleton] at hm
          rcases hm with ht | ht | ht | ht <;> simp [reach2N, ht]
        · have hp : 0 < budget := Nat.pos_of_ne_zero hb
          simpa [reach2N, reach2W, st_eq, orB_eq, hp, land_eq, lor_eq, xor_eq,
            Bool.or_assoc] using hold
      | cons c rest =>
        cases rest with
        | nil =>
          simpa [reach2N, reach2W, st_eq, orB_eq, land_eq, lor_eq, Bool.or_assoc] using hold
        | cons d rest => simp [reach2W] at hold

end PEqualNP.Outside.NotBudgetResearch
