import PEqualNP.Defs

namespace PEqualNP.Outside.NotBudgetResearch

variable {α : Type} [DecidableEq α] (bop : α → α → Finset α) (uop : α → Finset α) (goal : α)

def build : ℕ → Finset α → Prop
  | 0, av => goal ∈ av
  | k + 1, av => build k av ∨
      (∃ a ∈ av, ∃ b ∈ av, a ≠ b ∧ ∃ z ∈ bop a b, build k (insert z av)) ∨
      (∃ a ∈ av, ∃ z ∈ uop a, build k (insert z av))

def reachAv : ℕ → Finset α → Finset α → Prop
  | 0, av0, av => av ⊆ av0
  | u + 1, av0, av => reachAv u av0 av ∨
      (∃ a ∈ av0, ∃ b ∈ av0, a ≠ b ∧ ∃ z ∈ bop a b, reachAv u (insert z av0) av) ∨
      (∃ a ∈ av0, ∃ z ∈ uop a, reachAv u (insert z av0) av)

def stepOk (A : Finset α) (z : α) : Prop :=
  (∃ a b, a ≠ b ∧ A = {a, b} ∧ z ∈ bop a b) ∨ (∃ a, A = {a} ∧ z ∈ uop a)

def liveStep (s : Finset α) (z : α) (s' : Finset α) : Prop :=
  ∃ A rest : Finset α, stepOk bop uop A z ∧ z ∉ s ∧ s = A ∪ rest ∧ s' = insert z rest

def liveTrace : List α → Finset α → Prop
  | [], s => s = {goal}
  | z :: zs, s => ∃ s', liveStep bop uop s z s' ∧ liveTrace zs s'


-- Budget means at most this many unary operations.
def buildN : ℕ → ℕ → Finset α → Prop
  | 0, _, av => goal ∈ av
  | k + 1, budget, av => buildN k budget av ∨
      (∃ a ∈ av, ∃ b ∈ av, a ≠ b ∧ ∃ z ∈ bop a b,
        buildN k budget (insert z av)) ∨
      (∃ a ∈ av, ∃ z ∈ uop a, ∃ remaining,
        budget = remaining + 1 ∧ buildN k remaining (insert z av))

def stepOkN (cost : ℕ) (A : Finset α) (z : α) : Prop :=
  (cost = 0 ∧ ∃ a b, a ≠ b ∧ A = {a, b} ∧ z ∈ bop a b) ∨
  (cost = 1 ∧ ∃ a, A = {a} ∧ z ∈ uop a)

def liveStepN (cost : ℕ) (s : Finset α) (z : α) (s' : Finset α) : Prop :=
  ∃ A rest : Finset α, stepOkN bop uop cost A z ∧
    z ∉ s ∧ s = A ∪ rest ∧ s' = insert z rest

def liveTraceN : List α → ℕ → Finset α → Prop
  | [], _, s => s = {goal}
  | z :: zs, budget, s => ∃ cost, cost ≤ budget ∧ ∃ s',
      liveStepN bop uop cost s z s' ∧ liveTraceN zs (budget - cost) s'

variable {bop uop goal}

theorem buildN_forget {k budget : ℕ} {av : Finset α}
    (h : buildN bop uop goal k budget av) : build bop uop goal k av := by
  induction k generalizing budget av with
  | zero => exact h
  | succ k ih =>
    rcases h with skip | ⟨a, ha, b, hb, hab, z, hz, tail⟩ |
      ⟨a, ha, z, hz, remaining, _, tail⟩
    · exact Or.inl (ih skip)
    · exact Or.inr (Or.inl ⟨a, ha, b, hb, hab, z, hz, ih tail⟩)
    · exact Or.inr (Or.inr ⟨a, ha, z, hz, ih tail⟩)

theorem liveTraceN_mono {zs : List α} {b c : ℕ} {s : Finset α}
    (h : liveTraceN bop uop goal zs b s) (hbc : b ≤ c) :
    liveTraceN bop uop goal zs c s := by
  induction zs generalizing b c s with
  | nil => exact h
  | cons z zs ih =>
    rcases h with ⟨cost, hcost, s', hstep, htail⟩
    exact ⟨cost, le_trans hcost hbc, s', hstep,
      ih htail (Nat.sub_le_sub_right hbc cost)⟩

theorem liveTraceN_forget {zs : List α} {budget : ℕ} {s : Finset α}
    (h : liveTraceN bop uop goal zs budget s) : liveTrace bop uop goal zs s := by
  induction zs generalizing budget s with
  | nil => exact h
  | cons z zs ih =>
    rcases h with ⟨cost, _, s', ⟨A, rest, hok, hz, hs, hs'⟩, htail⟩
    have hok' : stepOk bop uop A z := by
      rcases hok with ⟨_, hb⟩ | ⟨_, hu⟩
      · exact Or.inl hb
      · exact Or.inr hu
    exact ⟨s', ⟨A, rest, hok', hz, hs, hs'⟩, ih htail⟩

-- Removing unused gates never increases the number of unary operations.
theorem compress_traceN {k budget : ℕ} {av : Finset α}
    (h : buildN bop uop goal k budget av) :
    ∃ zs : List α, zs.length ≤ k ∧ ∃ s ⊆ av,
      liveTraceN bop uop goal zs budget s := by
  induction k generalizing budget av with
  | zero => exact ⟨[], Nat.le_refl 0, {goal}, Finset.singleton_subset_iff.mpr h, rfl⟩
  | succ k ih =>
    rcases h with skip | ⟨a, ha, b, hb, hab, z, hz, tail⟩ |
      ⟨a, ha, z, hz, remaining, rfl, tail⟩
    · obtain ⟨zs, hlen, s, hs, htr⟩ := ih skip
      exact ⟨zs, Nat.le_succ_of_le hlen, s, hs, htr⟩
    · obtain ⟨zs, hlen, t, ht, htr⟩ := ih tail
      by_cases sub : t ⊆ av
      · exact ⟨zs, Nat.le_succ_of_le hlen, t, sub, htr⟩
      · have hzmem : z ∈ t := by
          by_contra hn; apply sub; intro u hu
          rcases Finset.mem_insert.mp (ht hu) with rfl | ok
          · exact False.elim (hn hu)
          · exact ok
        have hzout : z ∉ av := fun hh => sub ((Finset.insert_eq_of_mem hh) ▸ ht)
        let rest := t.erase z
        have hrest : rest ⊆ av := by
          intro u hu; have hu' := Finset.mem_erase.mp hu
          exact (Finset.mem_insert.mp (ht hu'.2)).resolve_left hu'.1
        let s : Finset α := ({a, b} : Finset α) ∪ rest
        have hs : s ⊆ av := Finset.union_subset (Finset.insert_subset ha (Finset.singleton_subset_iff.mpr hb)) hrest
        refine ⟨z :: zs, Nat.succ_le_succ hlen, s, hs, 0, Nat.zero_le _, insert z rest,
          ⟨{a, b}, rest, Or.inl ⟨rfl, a, b, hab, rfl, hz⟩,
            fun hm => hzout (hs hm), rfl, rfl⟩, ?_⟩
        simpa [rest, Finset.insert_erase hzmem] using htr
    · obtain ⟨zs, hlen, t, ht, htr⟩ := ih tail
      by_cases sub : t ⊆ av
      · exact ⟨zs, Nat.le_succ_of_le hlen, t, sub,
          liveTraceN_mono htr (Nat.le_succ _)⟩
      · have hzmem : z ∈ t := by
          by_contra hn; apply sub; intro u hu
          rcases Finset.mem_insert.mp (ht hu) with rfl | ok
          · exact False.elim (hn hu)
          · exact ok
        have hzout : z ∉ av := fun hh => sub ((Finset.insert_eq_of_mem hh) ▸ ht)
        let rest := t.erase z
        have hrest : rest ⊆ av := by
          intro u hu; have hu' := Finset.mem_erase.mp hu
          exact (Finset.mem_insert.mp (ht hu'.2)).resolve_left hu'.1
        let s : Finset α := {a} ∪ rest
        have hs : s ⊆ av := Finset.union_subset (Finset.singleton_subset_iff.mpr ha) hrest
        refine ⟨z :: zs, Nat.succ_le_succ hlen, s, hs, 1, by omega, insert z rest,
          ⟨{a}, rest, Or.inr ⟨rfl, a, rfl, hz⟩,
            fun hm => hzout (hs hm), rfl, rfl⟩, ?_⟩
        simpa [rest, Finset.insert_erase hzmem] using htr

-- Existing unrestricted lower bounds remain valid pruning facts.
theorem unrestricted_refutes_budget {k budget : ℕ} {av : Finset α}
    (h : ¬ build bop uop goal k av) : ¬ buildN bop uop goal k budget av :=
  fun hb => h (buildN_forget hb)

-- Reachability remembers a separate global unary-operation allowance.
def reachAvN (bop : α → α → Finset α) (uop : α → Finset α) : ℕ → ℕ → Finset α → Finset α → Prop
  | 0, _, av0, av => av ⊆ av0
  | u + 1, budget, av0, av => reachAvN bop uop u budget av0 av ∨
      (∃ a ∈ av0, ∃ b ∈ av0, a ≠ b ∧ ∃ z ∈ bop a b,
        reachAvN bop uop u budget (insert z av0) av) ∨
      (∃ a ∈ av0, ∃ z ∈ uop a, ∃ remaining,
        budget = remaining + 1 ∧ reachAvN bop uop u remaining (insert z av0) av)

theorem buildN_mono {k n budget : ℕ} {av : Finset α}
    (h : buildN bop uop goal k budget av) (hle : k ≤ n) :
    buildN bop uop goal n budget av := by
  induction hle with
  | refl => exact h
  | step _ ih => exact Or.inl ih

theorem buildN_budget_mono {k b c : ℕ} {av : Finset α}
    (h : buildN bop uop goal k b av) (hle : b ≤ c) :
    buildN bop uop goal k c av := by
  induction k generalizing b c av with
  | zero => exact h
  | succ k ih =>
    rcases h with skip | ⟨a, ha, d, hd, had, z, hz, tail⟩ |
      ⟨a, ha, z, hz, remaining, rfl, tail⟩
    · exact Or.inl (ih skip hle)
    · exact Or.inr (Or.inl ⟨a, ha, d, hd, had, z, hz, ih tail hle⟩)
    · exact Or.inr (Or.inr ⟨a, ha, z, hz, c - 1, by omega,
        ih tail (by omega)⟩)

theorem buildN_subset {k budget : ℕ} {av1 av2 : Finset α}
    (h : buildN bop uop goal k budget av1) (hsub : av1 ⊆ av2) :
    buildN bop uop goal k budget av2 := by
  induction k generalizing budget av1 av2 with
  | zero => exact hsub h
  | succ k ih =>
    rcases h with skip | ⟨a, ha, b, hb, hab, z, hz, tail⟩ |
      ⟨a, ha, z, hz, remaining, hbudget, tail⟩
    · exact Or.inl (ih skip hsub)
    · exact Or.inr (Or.inl ⟨a, hsub ha, b, hsub hb, hab, z, hz,
        ih tail (Finset.insert_subset_insert z hsub)⟩)
    · exact Or.inr (Or.inr ⟨a, hsub ha, z, hz, remaining, hbudget,
        ih tail (Finset.insert_subset_insert z hsub)⟩)

theorem reachAvN_subset_right {u budget : ℕ} {av0 av1 av2 : Finset α}
    (h : reachAvN bop uop u budget av0 av1) (hsub : av2 ⊆ av1) :
    reachAvN bop uop u budget av0 av2 := by
  induction u generalizing budget av0 with
  | zero => exact hsub.trans h
  | succ u ih =>
    rcases h with skip | ⟨a, ha, b, hb, hab, z, hz, tail⟩ |
      ⟨a, ha, z, hz, remaining, hbudget, tail⟩
    · exact Or.inl (ih skip)
    · exact Or.inr (Or.inl ⟨a, ha, b, hb, hab, z, hz, ih tail⟩)
    · exact Or.inr (Or.inr ⟨a, ha, z, hz, remaining, hbudget, ih tail⟩)

theorem reachAvN_build {u m b c : ℕ} {av0 av : Finset α}
    (hr : reachAvN bop uop u b av0 av)
    (hb : buildN bop uop goal m c av) :
    buildN bop uop goal (u + m) (b + c) av0 := by
  induction u generalizing b av0 with
  | zero => simpa using buildN_budget_mono (buildN_subset hb hr) (show c ≤ b + c by omega)
  | succ u ih =>
    rw [Nat.succ_add]
    rcases hr with skip | ⟨a, ha, d, hd, had, z, hz, tail⟩ |
      ⟨a, ha, z, hz, remaining, rfl, tail⟩
    · exact Or.inl (ih skip)
    · exact Or.inr (Or.inl ⟨a, ha, d, hd, had, z, hz, ih tail⟩)
    · exact Or.inr (Or.inr ⟨a, ha, z, hz, remaining + c, by omega, ih tail⟩)

theorem reachAvN_append {u m b c : ℕ} {av0 av1 av2 : Finset α}
    (hr : reachAvN bop uop u b av0 av1)
    (hs : reachAvN bop uop m c av1 av2) :
    reachAvN bop uop (u + m) (b + c) av0 av2 := by
  have subset_left : ∀ {m c : ℕ} {av1 av0 av2 : Finset α}, av1 ⊆ av0 →
      reachAvN bop uop m c av1 av2 → reachAvN bop uop m c av0 av2 := by
    intro m; induction m with
    | zero => intro c av1 av0 av2 hsub h; exact h.trans hsub
    | succ m ih =>
      intro c av1 av0 av2 hsub h
      rcases h with skip | ⟨a, ha, d, hd, had, z, hz, tail⟩ |
        ⟨a, ha, z, hz, remaining, hc, tail⟩
      · exact Or.inl (ih hsub skip)
      · exact Or.inr (Or.inl ⟨a, hsub ha, d, hsub hd, had, z, hz,
          ih (Finset.insert_subset_insert z hsub) tail⟩)
      · exact Or.inr (Or.inr ⟨a, hsub ha, z, hz, remaining, hc,
          ih (Finset.insert_subset_insert z hsub) tail⟩)
  have budget_mono : ∀ {m b c : ℕ} {av0 av2 : Finset α},
      reachAvN bop uop m b av0 av2 → b ≤ c → reachAvN bop uop m c av0 av2 := by
    intro m; induction m with
    | zero => intro b c av0 av2 h _; exact h
    | succ m ih =>
      intro b c av0 av2 h hle
      rcases h with skip | ⟨a, ha, d, hd, had, z, hz, tail⟩ |
        ⟨a, ha, z, hz, remaining, rfl, tail⟩
      · exact Or.inl (ih skip hle)
      · exact Or.inr (Or.inl ⟨a, ha, d, hd, had, z, hz, ih tail hle⟩)
      · exact Or.inr (Or.inr ⟨a, ha, z, hz, c - 1, by omega, ih tail (by omega)⟩)
  induction u generalizing b av0 with
  | zero => simpa using budget_mono (subset_left hr hs) (show c ≤ b + c by omega)
  | succ u ih =>
    rw [Nat.succ_add]
    rcases hr with skip | ⟨a, ha, d, hd, had, z, hz, tail⟩ |
      ⟨a, ha, z, hz, remaining, rfl, tail⟩
    · exact Or.inl (ih skip)
    · exact Or.inr (Or.inl ⟨a, ha, d, hd, had, z, hz, ih tail⟩)
    · exact Or.inr (Or.inr ⟨a, ha, z, hz, remaining + c, by omega, ih tail⟩)

theorem liveStepN_reachAv {u budget cost : ℕ} {av0 s s' : Finset α} {z : α}
    (hr : reachAvN bop uop u budget av0 s)
    (hs : liveStepN bop uop cost s z s') :
    reachAvN bop uop (u + 1) (budget + cost) av0 s' := by
  apply reachAvN_append hr
  rcases hs with ⟨A, rest, hok, _, hseq, rfl⟩
  have hsub : rest ⊆ s := hseq ▸ Finset.subset_union_right
  rcases hok with ⟨rfl, a, d, had, rfl, hz⟩ | ⟨rfl, a, rfl, hz⟩
  · exact Or.inr (Or.inl ⟨a, hseq ▸ Finset.mem_union_left _ (by simp),
      d, hseq ▸ Finset.mem_union_left _ (by simp), had, z, hz,
      Finset.insert_subset_insert z hsub⟩)
  · exact Or.inr (Or.inr ⟨a, hseq ▸ Finset.mem_union_left _ (by simp), z, hz,
      0, rfl, Finset.insert_subset_insert z hsub⟩)

theorem liveTraceN_to_build {zs : List α} {budget : ℕ} {s : Finset α}
    (h : liveTraceN bop uop goal zs budget s) :
    buildN bop uop goal zs.length budget s := by
  induction zs generalizing budget s with
  | nil => change s = {goal} at h; rw [h]; exact Finset.mem_singleton_self goal
  | cons z zs ih =>
    rcases h with ⟨cost, hcost, s', ⟨A, rest, hok, _, hseq, rfl⟩, htl⟩
    have hb := ih htl
    have hsub : insert z rest ⊆ insert z s :=
      Finset.insert_subset_insert z (hseq ▸ Finset.subset_union_right)
    rcases hok with ⟨rfl, a, d, had, rfl, hz⟩ | ⟨rfl, a, rfl, hz⟩
    · exact Or.inr (Or.inl ⟨a, hseq ▸ Finset.mem_union_left _ (by simp),
        d, hseq ▸ Finset.mem_union_left _ (by simp), had, z, hz,
        buildN_subset hb hsub⟩)
    · exact Or.inr (Or.inr ⟨a, hseq ▸ Finset.mem_union_left _ (by simp), z, hz,
        budget - 1, by omega, buildN_subset hb hsub⟩)

def traceReachN (bop : α → α → Finset α) (uop : α → Finset α) : List α → ℕ → Finset α → Finset α → Prop
  | [], _, s0, s => s = s0
  | z :: zs, budget, s0, s => ∃ cost, cost ≤ budget ∧ ∃ sm,
      liveStepN bop uop cost s0 z sm ∧ traceReachN bop uop zs (budget - cost) sm s

theorem traceReachN_snoc {p : List α} {budget cost : ℕ} {s0 s1 s2 : Finset α} {z : α}
    (h : traceReachN bop uop p budget s0 s1)
    (hs : liveStepN bop uop cost s1 z s2) :
    traceReachN bop uop (p ++ [z]) (budget + cost) s0 s2 := by
  induction p generalizing budget s0 with
  | nil => change s1 = s0 at h; subst s1; exact ⟨cost, by omega, s2, hs, rfl⟩
  | cons a p ih =>
    rcases h with ⟨c, hc, sm, hst, htl⟩
    refine ⟨c, by omega, sm, hst, ?_⟩
    have heq : budget + cost - c = (budget - c) + cost := by omega
    simpa [heq] using ih htl

theorem traceReachN_split_last {p : List α} {budget : ℕ} {s0 s : Finset α} {z : α}
    (h : traceReachN bop uop (p ++ [z]) budget s0 s) :
    ∃ cost, cost ≤ budget ∧ ∃ sp,
      traceReachN bop uop p (budget - cost) s0 sp ∧ liveStepN bop uop cost sp z s := by
  induction p generalizing budget s0 with
  | nil =>
    rcases h with ⟨cost, hc, sm, hst, htl⟩
    change s = sm at htl; subst s
    exact ⟨cost, hc, s0, rfl, hst⟩
  | cons a p ih =>
    rcases h with ⟨c, hc, sm, hst, htl⟩
    obtain ⟨cost, hcost, sp, hpre, hlast⟩ := ih htl
    refine ⟨cost, by omega, sp, ⟨c, by omega, sm, hst, ?_⟩, hlast⟩
    have heq : budget - cost - c = budget - c - cost := by omega
    simpa [heq] using hpre

theorem traceReachN_to_liveTrace {p q : List α} {b c : ℕ} {s0 s : Finset α}
    (hr : traceReachN bop uop p b s0 s)
    (ht : liveTraceN bop uop goal q c s) :
    liveTraceN bop uop goal (p ++ q) (b + c) s0 := by
  induction p generalizing b s0 with
  | nil => change s = s0 at hr; subst s; exact liveTraceN_mono ht (by omega)
  | cons a p ih =>
    rcases hr with ⟨cost, hc, sm, hst, htl⟩
    refine ⟨cost, by omega, sm, hst, ?_⟩
    have heq : b + c - cost = (b - cost) + c := by omega
    simpa [heq] using ih htl

theorem traceReachN_reachAv {p : List α} {budget : ℕ} {av0 s0 s : Finset α}
    (hsub : s0 ⊆ av0) (h : traceReachN bop uop p budget s0 s) :
    reachAvN bop uop p.length budget av0 s := by
  induction p generalizing budget av0 s0 with
  | nil => change s = s0 at h; subst s; exact hsub
  | cons a p ih =>
    rcases h with ⟨cost, hc, sm, hst, htl⟩
    have hfirst : reachAvN bop uop 1 cost av0 sm := by
      simpa using liveStepN_reachAv (u := 0) (budget := 0) hsub hst
    have htail := ih (Finset.Subset.refl sm) htl
    have ha := reachAvN_append hfirst htail
    have heq : cost + (budget - cost) = budget := by omega
    simpa [heq, Nat.add_comm] using ha

section Por
variable (bop : ℕ → ℕ → Finset ℕ) (uop : ℕ → Finset ℕ)

def liveStepPorN (cost ls : ℕ) (s : Finset ℕ) (z : ℕ) (s' : Finset ℕ) : Prop :=
  ∃ A rest : Finset ℕ, stepOkN bop uop cost A z ∧
    (ls = 0 ∨ ls ∈ A ∨ ls < z) ∧
    z ∉ s ∧ s = A ∪ rest ∧ s' = insert z rest

variable {bop uop}

-- The original adjacent-step normalization preserves each operation's cost.
-- In the shortening branch it drops only the second operation.
lemma swap_or_shortenN {s0 s1 s2 : Finset ℕ} {z1 z2 cost1 cost2 : ℕ}
    (h1 : liveStepN bop uop cost1 s0 z1 s1)
    (h2 : liveStepN bop uop cost2 s1 z2 s2)
    (hnot : ¬ liveStepPorN bop uop cost2 z1 s1 z2 s2) :
    (∃ s' ⊆ s0, liveStepN bop uop cost1 s' z1 s2) ∨
    (z2 < z1 ∧ ∃ sm, liveStepN bop uop cost2 s0 z2 sm ∧
      liveStepN bop uop cost1 sm z1 s2) := by
  rcases h1 with ⟨A1, r1, hok1, hz1_0, hs0, hs1⟩
  rcases h2 with ⟨A2, r2, hok2, hz2_1, hs1', hs2⟩
  have hne : z1 ≠ z2 := fun he => hz2_1 (hs1 ▸ he ▸ Finset.mem_insert_self _ _)
  have hcond : ¬ (z1 = 0 ∨ z1 ∈ A2 ∨ z1 < z2) := fun hc =>
    hnot ⟨A2, r2, hok2, hc, hz2_1, hs1', hs2⟩
  have hz1_nA2 : z1 ∉ A2 := fun hm => hcond (Or.inr (Or.inl hm))
  have hlt : z2 < z1 := by
    have hle : z2 ≤ z1 := Nat.le_of_not_lt (fun h => hcond (Or.inr (Or.inr h)))
    omega
  have hz1_r2 : z1 ∈ r2 := by
    have hm : z1 ∈ A2 ∪ r2 := hs1' ▸ hs1 ▸ Finset.mem_insert_self _ _
    exact (Finset.mem_union.mp hm).resolve_left hz1_nA2
  let Q := r2.erase z1
  have hz1_nQ : z1 ∉ Q := Finset.notMem_erase z1 r2
  have hr2_eq : r2 = insert z1 Q := (Finset.insert_erase hz1_r2).symm
  have hz1_nr1 : z1 ∉ r1 := fun hm => hz1_0 (hs0 ▸ Finset.mem_union_right _ hm)
  have hr1_eq : r1 = A2 ∪ Q := by
    ext x
    have hmem : x ∈ insert z1 r1 ↔ x ∈ insert z1 (A2 ∪ Q) := by
      have : insert z1 r1 = A2 ∪ insert z1 Q := by rw [← hs1, hs1', ← hr2_eq]
      rw [this, Finset.union_insert]
    by_cases hx : x = z1
    · subst hx; simp [hz1_nr1, hz1_nA2, hz1_nQ]
    · simpa [Finset.mem_insert, hx] using hmem
  by_cases hz2_0 : z2 ∈ s0
  · left
    have hz2_nr1 : z2 ∉ r1 := fun hm => hz2_1 (hs1 ▸ Finset.mem_insert_of_mem hm)
    have hz2_A1 : z2 ∈ A1 := (Finset.mem_union.mp (hs0 ▸ hz2_0)).resolve_right hz2_nr1
    refine ⟨A1 ∪ Q, ?_, A1, insert z2 Q, hok1, ?_, ?_, ?_⟩
    · rw [hs0, hr1_eq]; exact Finset.union_subset_union_right Finset.subset_union_right
    · intro hm; exact hz1_0 (hs0 ▸ (Finset.union_subset_union_right (hr1_eq ▸ Finset.subset_union_right)) hm)
    · ext x; simp only [Finset.mem_union, Finset.mem_insert]
      constructor
      · rintro (h | h)
        · exact Or.inl h
        · exact Or.inr (Or.inr h)
      · rintro (h | rfl | h)
        · exact Or.inl h
        · exact Or.inl hz2_A1
        · exact Or.inr h
    · rw [hs2, hr2_eq, Finset.insert_comm]
  · right
    refine ⟨hlt, insert z2 (A1 ∪ Q),
      ⟨A2, A1 ∪ Q, hok2, hz2_0, ?_, rfl⟩,
      ⟨A1, insert z2 Q, hok1, ?_, ?_, ?_⟩⟩
    · rw [hs0, hr1_eq]; ext x; simp only [Finset.mem_union]; tauto
    · intro hm; rcases Finset.mem_insert.mp hm with he | hm'
      · exact hne he
      · exact hz1_0 (hs0 ▸ (Finset.union_subset_union_right (hr1_eq ▸ Finset.subset_union_right)) hm')
    · rw [Finset.union_insert]
    · rw [hs2, hr2_eq, Finset.insert_comm]

variable (bop uop) (goal : ℕ)

def livePorN : ℕ → List ℕ → ℕ → Finset ℕ → Prop
  | _, [], _, s => s = {goal}
  | ls, z :: zs, budget, s => ∃ cost, cost ≤ budget ∧ ∃ s',
      liveStepPorN bop uop cost ls s z s' ∧ livePorN z zs (budget - cost) s'

variable {bop uop goal}

theorem livePorN_to_trace {ls budget : ℕ} {zs : List ℕ} {s : Finset ℕ}
    (h : livePorN bop uop goal ls zs budget s) : liveTraceN bop uop goal zs budget s := by
  induction zs generalizing ls budget s with
  | nil => exact h
  | cons z zs ih =>
    rcases h with ⟨cost, hc, s', ⟨A, rest, hok, _, hz, hs, hs'⟩, htl⟩
    exact ⟨cost, hc, s', ⟨A, rest, hok, hz, hs, hs'⟩, ih htl⟩

def listLex : List ℕ → List ℕ → Prop
  | [], [] => False
  | a :: xs, b :: ys => a < b ∨ (a = b ∧ listLex xs ys)
  | _, _ => False

lemma listLex_irrefl : ∀ xs, ¬ listLex xs xs
  | [] => id
  | _ :: xs => fun h => by rcases h with hlt | ⟨_, htl⟩; exact Nat.lt_irrefl _ hlt; exact listLex_irrefl xs htl

lemma listLex_append_left (pfx : List ℕ) {xs ys : List ℕ} (h : listLex xs ys) :
    listLex (pfx ++ xs) (pfx ++ ys) := by
  induction pfx with
  | nil => exact h
  | cons a pfx ih => exact Or.inr ⟨rfl, ih⟩

lemma exists_lex_min : ∀ (t : ℕ) (P : List ℕ → Prop),
    (∃ xs, xs.length = t ∧ P xs) →
    ∃ xs, xs.length = t ∧ P xs ∧ ∀ ys, ys.length = t → P ys → ¬ listLex ys xs := by
  intro t; induction t with
  | zero =>
    intro P ⟨xs, hlen, hP⟩
    have hx : xs = [] := List.eq_nil_of_length_eq_zero hlen
    subst hx
    exact ⟨[], rfl, hP, fun ys hly _ => by rw [List.eq_nil_of_length_eq_zero hly]; exact id⟩
  | succ t ih =>
    intro P hex
    classical
    have hex_hd : ∃ a : ℕ, ∃ tl : List ℕ, tl.length = t ∧ P (a :: tl) := by
      rcases hex with ⟨xs, hlen, hP⟩
      cases xs with
      | nil => simp at hlen
      | cons a tl => exact ⟨a, tl, Nat.succ.inj hlen, hP⟩
    let a0 := Nat.find hex_hd
    have ha0 : ∃ tl : List ℕ, tl.length = t ∧ P (a0 :: tl) := Nat.find_spec hex_hd
    obtain ⟨tl0, htl_len, htl_P, htl_min⟩ := ih (fun tl => P (a0 :: tl)) ha0
    refine ⟨a0 :: tl0, by simp [htl_len], htl_P, fun ys hly hPy hlex => ?_⟩
    cases ys with
    | nil => simp at hly
    | cons b yt =>
      rcases hlex with hlt | ⟨rfl, hlex'⟩
      · exact Nat.find_min hex_hd hlt ⟨yt, Nat.succ.inj hly, hPy⟩
      · exact htl_min yt (Nat.succ.inj hly) hPy hlex'


lemma suffix_porN_of_min {t total : ℕ} {av0 s0 : Finset ℕ} {full_zs : List ℕ}
    (hs0 : s0 ⊆ av0)
    (hmin_len : ∀ zs, zs.length < t → ∀ s ⊆ av0,
      ¬ liveTraceN bop uop goal zs total s)
    (hmin_lex : ∀ ys, ys.length = t →
      (∃ s' ⊆ av0, liveTraceN bop uop goal ys total s') → ¬ listLex ys full_zs) :
    ∀ (sfx pfx : List ℕ) (s : Finset ℕ) (used remaining : ℕ),
      pfx ++ sfx = full_zs → full_zs.length = t → used + remaining ≤ total →
      traceReachN bop uop pfx used s0 s →
      liveTraceN bop uop goal sfx remaining s →
      livePorN bop uop goal (pfx.getLastD 0) sfx remaining s := by
  intro sfx; induction sfx with
  | nil => intro pfx s used remaining _ _ _ _ htr; exact htr
  | cons z2 sfx ih =>
    intro pfx s used remaining heq_full hlen hbudget hreach htr
    rcases htr with ⟨cost2, hcost2, s_next, hst2, htr_tl⟩
    have hpor2 : liveStepPorN bop uop cost2 (pfx.getLastD 0) s z2 s_next := by
      cases hpeq : pfx.reverse with
      | nil =>
        have hp : pfx = [] := List.reverse_eq_nil_iff.mp hpeq
        subst hp
        rcases hst2 with ⟨A, rest, hok, hz, hs, hs'⟩
        exact ⟨A, rest, hok, Or.inl rfl, hz, hs, hs'⟩
      | cons z1 prev_rev =>
        have hp : pfx = prev_rev.reverse ++ [z1] := by
          have := congrArg List.reverse hpeq; simpa using this
        have hlast : pfx.getLastD 0 = z1 := by rw [hp]; simp
        rw [hlast]
        by_contra hnot
        obtain ⟨cost1, hcost1, s_prev, hr_prev, hst1⟩ :=
          traceReachN_split_last (p := prev_rev.reverse) (by simpa [hp] using hreach)
        rcases swap_or_shortenN hst1 hst2 hnot with
          ⟨s', hs'sub, hst_short⟩ | ⟨hlt, sm, hst_a, hst_b⟩
        · have hr_av : reachAvN bop uop prev_rev.reverse.length (used - cost1) av0 s' :=
            reachAvN_subset_right (traceReachN_reachAv hs0 hr_prev) hs'sub
          have htr_short : liveTraceN bop uop goal (z1 :: sfx)
              (cost1 + (remaining - cost2)) s' := by
            refine ⟨cost1, by omega, s_next, hst_short, ?_⟩
            simpa using htr_tl
          have hb_tl : buildN bop uop goal (1 + sfx.length)
              (cost1 + (remaining - cost2)) s' := by
            simpa [Nat.add_comm] using liveTraceN_to_build htr_short
          have hb_all : buildN bop uop goal (prev_rev.reverse.length + (1 + sfx.length))
              total av0 :=
            buildN_budget_mono (reachAvN_build hr_av hb_tl) (by omega)
          obtain ⟨zs', hzs'_le, s_w, hs_w, htr_w⟩ := compress_traceN hb_all
          have hlt_t : zs'.length < t := by
            rw [← heq_full, hp] at hlen
            simp only [List.length_append, List.length_cons, List.length_nil] at hlen
            omega
          exact hmin_len zs' hlt_t s_w hs_w htr_w
        · let ys := prev_rev.reverse ++ (z2 :: z1 :: sfx)
          have htr_swap : liveTraceN bop uop goal (z2 :: z1 :: sfx)
              (cost1 + remaining) s_prev := by
            refine ⟨cost2, by omega, sm, hst_a, cost1, by omega, s_next, hst_b, ?_⟩
            have heq : cost1 + remaining - cost2 - cost1 = remaining - cost2 := by omega
            simpa [heq] using htr_tl
          have htr_ys : liveTraceN bop uop goal ys total s0 :=
            liveTraceN_mono (traceReachN_to_liveTrace hr_prev htr_swap) (by omega)
          have hlen_ys : ys.length = t := by
            rw [← heq_full, hp] at hlen
            simp only [ys, List.length_append, List.length_cons, List.length_nil] at hlen ⊢
            omega
          have hlex : listLex ys full_zs := by
            have heq : full_zs = prev_rev.reverse ++ (z1 :: z2 :: sfx) := by
              rw [← heq_full, hp]; simp
            rw [heq]; exact listLex_append_left prev_rev.reverse (Or.inl hlt)
          exact hmin_lex ys hlen_ys ⟨s0, hs0, htr_ys⟩ hlex
    have hreach' : traceReachN bop uop (pfx ++ [z2]) (used + cost2) s0 s_next :=
      traceReachN_snoc hreach hst2
    have heq' : (pfx ++ [z2]) ++ sfx = full_zs := by simpa [List.append_assoc] using heq_full
    have hlast' : (pfx ++ [z2]).getLastD 0 = z2 := by simp
    have htl_por := ih (pfx ++ [z2]) s_next (used + cost2) (remaining - cost2)
      heq' hlen (by omega) hreach' htr_tl
    rw [hlast'] at htl_por
    exact ⟨cost2, hcost2, s_next, hpor2, htl_por⟩

theorem exists_min_porN {k budget : ℕ} {av0 : Finset ℕ}
    (h : buildN bop uop goal k budget av0) :
    ∃ zs : List ℕ, zs.length ≤ k ∧ ∃ s ⊆ av0,
      livePorN bop uop goal 0 zs budget s := by
  classical
  obtain ⟨zs0, hle0, s0, hs0, htr0⟩ := compress_traceN h
  have hex : ∃ t : ℕ, ∃ zs : List ℕ, zs.length = t ∧ ∃ s ⊆ av0,
      liveTraceN bop uop goal zs budget s :=
    ⟨zs0.length, zs0, rfl, s0, hs0, htr0⟩
  let t := Nat.find hex
  have ht_le : t ≤ k := le_trans (Nat.find_min' hex ⟨zs0, rfl, s0, hs0, htr0⟩) hle0
  have ht_spec : ∃ zs : List ℕ, zs.length = t ∧ ∃ s ⊆ av0,
      liveTraceN bop uop goal zs budget s := Nat.find_spec hex
  have hmin_len : ∀ zs, zs.length < t → ∀ s ⊆ av0,
      ¬ liveTraceN bop uop goal zs budget s := by
    intro zs hlt s hs htr
    exact Nat.find_min hex hlt ⟨zs, rfl, s, hs, htr⟩
  obtain ⟨zs, hzs_len, ⟨s, hs, htr⟩, hlex_min⟩ :=
    exists_lex_min t (fun xs => ∃ s ⊆ av0, liveTraceN bop uop goal xs budget s) ht_spec
  refine ⟨zs, hzs_len ▸ ht_le, s, hs, ?_⟩
  have hpor := suffix_porN_of_min hs hmin_len hlex_min zs [] s 0 budget
    rfl hzs_len (by omega) rfl htr
  simpa using hpor

end Por

end PEqualNP.Outside.NotBudgetResearch
