import NotBudget

namespace PEqualNP.Outside.NotBudgetResearch

variable {α : Type} [DecidableEq α]
variable {bop : α → α → Finset α} {uop : α → Finset α} {goal : α}

theorem buildN_zero_invariant (P : α → Prop)
    (hp : ∀ a b z, z ∈ bop a b → P z → P a ∨ P b)
    (hg : P goal) {k : ℕ} {av : Finset α}
    (h : buildN bop uop goal k 0 av) : ∃ a ∈ av, P a := by
  induction k generalizing av with
  | zero => exact ⟨goal, h, hg⟩
  | succ k ih =>
    rcases h with skip | ⟨a, ha, b, hb, hab, z, hz, tail⟩ |
      ⟨a, ha, z, hz, remaining, hbudget, tail⟩
    · exact ih skip
    · obtain ⟨w, hw, hPw⟩ := ih tail
      rcases Finset.mem_insert.mp hw with rfl | hw
      · rcases hp a b w hz hPw with hPa | hPb
        · exact ⟨a, ha, hPa⟩
        · exact ⟨b, hb, hPb⟩
      · exact ⟨w, hw, hPw⟩
    · omega

theorem liveTraceN_zero_invariant (P : α → Prop)
    (hp : ∀ a b z, z ∈ bop a b → P z → P a ∨ P b)
    (hg : P goal) {zs : List α} {s : Finset α}
    (h : liveTraceN bop uop goal zs 0 s) : ∃ a ∈ s, P a := by
  induction zs generalizing s with
  | nil =>
    change s = {goal} at h
    exact ⟨goal, h ▸ Finset.mem_singleton_self goal, hg⟩
  | cons z zs ih =>
    rcases h with ⟨cost, hcost, s', ⟨A, rest, hok, hn, hs, rfl⟩, htail⟩
    have hc : cost = 0 := by omega
    subst cost
    obtain ⟨w, hw, hPw⟩ := ih htail
    rcases Finset.mem_insert.mp hw with rfl | hw
    · rcases hok with ⟨_, a, b, hab, rfl, hz⟩ | ⟨hc, _⟩
      · rcases hp a b w hz hPw with hPa | hPb
        · exact ⟨a, hs ▸ Finset.mem_union_left _ (by simp), hPa⟩
        · exact ⟨b, hs ▸ Finset.mem_union_left _ (by simp), hPb⟩
      · omega
    · exact ⟨w, hs ▸ Finset.mem_union_right _ hw, hPw⟩

end PEqualNP.Outside.NotBudgetResearch
