import BudgetSearch
import BudgetLaneInvariant
import BudgetLaneSoundness

namespace PEqualNP.Research.NotBudgetSoundness
open PEqualNP.Outside.V_meta_125422__k13_aux
open PEqualNP.Research.NotBudgetCompute
open PEqualNP.Outside.NotBudgetResearch
  (buildN liveTraceN livePorN livePorN_to_trace LaneInvN)

-- Base-case assumptions are proved separately by enumerating one/two live steps.
-- The recursive theorem preserves the budget at every binary child and consumes
-- one unit exactly at unary children.
theorem noptNN_complete_core {M target B : ℕ} {avM_fn : ℕ → Finset ℕ}
    {pairs : List (ℕ × ℕ)} {lanes : List (ℕ × ℕ)}
    (strongZero : Bool)
    (hp : ∀ pq ∈ pairs, M.testBit pq.1 = true ∧ target.testBit pq.1 = true ∧
                        M.testBit pq.2 = true ∧ target.testBit pq.2 = false)
    (hL_ok : ∀ p ∈ lanes, p.1 &&& M = p.1 ∧ target &&& p.1 ≠ 0 ∧ target &&& p.1 ≠ p.1 ∧
      1 ≤ p.2 ∧ ¬ buildN (bopM p.1) (uopM p.1) (target &&& p.1) (p.2 - 1) B (avM_fn p.1))
    (hzero : ∀ {zs : List ℕ} {ws : List W}, (∀ w ∈ ws, WWF M pairs lanes w) →
      liveTraceN (bopM M) (uopM M) target zs 0 (ws.map W.tt).toFinset →
      ncuts false ws = 2 ^ pairs.length - 1)
    (hbase1 : ∀ {budget : ℕ} {zs : List ℕ} {ws : List W},
      (ws.map W.tt).Nodup →
      liveTraceN (bopM M) (uopM M) target zs budget (ws.map W.tt).toFinset →
      zs.length ≤ 1 → reach1N target (M ^^^ target) budget ws = true)
    (hbase2 : ∀ {budget : ℕ} {zs : List ℕ} {ws : List W},
      (ws.map W.tt).Nodup → (∀ w ∈ ws, w.tt &&& M = w.tt) →
      liveTraceN (bopM M) (uopM M) target zs budget (ws.map W.tt).toFinset →
      zs.length ≤ 2 → reach2N M target (M ^^^ target) budget ws = true) :
    ∀ (k budget ls pz : ℕ) (zs : List ℕ) (ws : List W),
      budget ≤ B →
      (ws.map W.tt).Nodup → (∀ w ∈ ws, WWF M pairs lanes w) →
      LaneInvN avM_fn lanes B budget k pz ws →
      livePorN (bopM M) (uopM M) target ls zs budget (ws.map W.tt).toFinset →
      zs.length ≤ k →
      noptN strongZero M target (M ^^^ target) (2 ^ pairs.length - 1)
        (packedGuard lanes.length) k budget ls pz ws = true := by
  intro k; induction k with
  | zero =>
    intro budget ls pz zs ws _ hnd _ _ hpor hle
    have hz0 : zs = [] := List.eq_nil_of_length_eq_zero (by omega)
    subst hz0
    obtain ⟨x, rfl, hx⟩ := singleton_list_map hnd hpor
    simp [noptN, isGoalW_eq, hx]
  | succ k ih =>
    cases k with
    | zero =>
      intro budget ls pz zs ws _ hnd _ _ hpor hle
      exact hbase1 hnd (livePorN_to_trace hpor) hle
    | succ k =>
      cases k with
      | zero =>
        intro budget ls pz zs ws _ hnd hwf _ hpor hle
        exact hbase2 hnd (fun w hw => (hwf w hw).sub) (livePorN_to_trace hpor) hle
      | succ k =>
        intro budget ls pz zs ws hbudget hnd hwf hinv hpor hle
        change stepN strongZero M target (2 ^ pairs.length - 1) (packedGuard lanes.length)
          (k + 2) budget
          (noptN strongZero M target (M ^^^ target) (2 ^ pairs.length - 1)
            (packedGuard lanes.length) (k + 2)) ls pz ws = true
        have hst := stepN_eq strongZero M target (2 ^ pairs.length - 1)
          (packedGuard lanes.length) (k + 2) budget
          (noptN strongZero M target (M ^^^ target) (2 ^ pairs.length - 1)
            (packedGuard lanes.length) (k + 2)) ⟨ls, pz, ws⟩
        rw [hst, Bool.or_eq_true]
        by_cases hg : ws.map W.tt = [target]
        · left; simp [isGoalW_eq, hg]
        · right; rw [List.any_eq_true]
          obtain ⟨c, hc, zs', hle', hnc, hwfc, hinvc, hporc⟩ :=
            step_kidsNN strongZero hp hL_ok hzero hbudget hnd hwf hinv hpor hle hg
          exact ⟨c, hc, ih c.1 c.2.ls c.2.pz zs' c.2.ws ((kidsN_budget_le hc).trans hbudget) hnc hwfc hinvc hporc hle'⟩

-- All base cases and the zero-budget pruning hypothesis are discharged here.
theorem noptNN_complete {M target B : ℕ} {avM_fn : ℕ → Finset ℕ}
    {pairs : List (ℕ × ℕ)} {lanes : List (ℕ × ℕ)}
    (strongZero : Bool) (ht0 : target ≠ 0) (ht1 : target ≠ M)
    (hp : ∀ pq ∈ pairs, M.testBit pq.1 = true ∧ target.testBit pq.1 = true ∧
                        M.testBit pq.2 = true ∧ target.testBit pq.2 = false)
    (hL_ok : ∀ p ∈ lanes, p.1 &&& M = p.1 ∧ target &&& p.1 ≠ 0 ∧ target &&& p.1 ≠ p.1 ∧
      1 ≤ p.2 ∧ ¬ buildN (bopM p.1) (uopM p.1) (target &&& p.1) (p.2 - 1) B (avM_fn p.1)) :
    ∀ (k budget ls pz : ℕ) (zs : List ℕ) (ws : List W),
      budget ≤ B →
      (ws.map W.tt).Nodup → (∀ w ∈ ws, WWF M pairs lanes w) →
      LaneInvN avM_fn lanes B budget k pz ws →
      livePorN (bopM M) (uopM M) target ls zs budget (ws.map W.tt).toFinset →
      zs.length ≤ k →
      noptN strongZero M target (M ^^^ target) (2 ^ pairs.length - 1)
        (packedGuard lanes.length) k budget ls pz ws = true := by
  apply noptNN_complete_core strongZero hp hL_ok
  · exact PEqualNP.Outside.NotBudgetResearch.NumericalZeroBudget.ncuts0_of_liveN hp
  · exact PEqualNP.Outside.NotBudgetResearch.reach1N_complete
  · intro budget zs ws hnd hsub htr hle
    exact PEqualNP.Outside.NotBudgetResearch.reach2N_complete hnd hsub ht0 ht1 htr hle

end PEqualNP.Research.NotBudgetSoundness
