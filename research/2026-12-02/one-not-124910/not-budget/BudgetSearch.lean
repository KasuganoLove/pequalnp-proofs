import BudgetSoundness
import BudgetCompute
import NotBudgetBaseCases
import NumericalZeroBudget

namespace PEqualNP.Research.NotBudgetSoundness
open PEqualNP.Outside.V_meta_125422__k13_aux
open PEqualNP.Research.NotBudgetCompute
open PEqualNP.Outside.NotBudgetResearch (liveTraceN livePorN livePorN_to_trace)

theorem stepN_eq (strongZero : Bool) (cell target m60 guard nk budget : ℕ)
    (next : ℕ → ℕ → ℕ → List W → Bool) (st0 : St) :
    stepN strongZero cell target m60 guard nk budget next st0.ls st0.pz st0.ws =
      (isGoalW target st0.ws ||
        (kidsN strongZero cell m60 guard nk budget st0).any
          (fun c => next c.1 c.2.ls c.2.pz c.2.ws)) := by
  unfold stepN kidsN
  simp only [bOuter_eq, uAux_eq]
  split_ifs <;> simp_all [Function.comp_def]

-- Base-case assumptions are proved separately by enumerating one/two live steps.
-- The recursive theorem preserves the budget at every binary child and consumes
-- one unit exactly at unary children.
theorem noptN_complete_core {M target : ℕ} {avM_fn : ℕ → Finset ℕ}
    {pairs : List (ℕ × ℕ)} {lanes : List (ℕ × ℕ)}
    (strongZero : Bool)
    (hp : ∀ pq ∈ pairs, M.testBit pq.1 = true ∧ target.testBit pq.1 = true ∧
                        M.testBit pq.2 = true ∧ target.testBit pq.2 = false)
    (hL_ok : ∀ p ∈ lanes, p.1 &&& M = p.1 ∧ target &&& p.1 ≠ 0 ∧ target &&& p.1 ≠ p.1 ∧
      1 ≤ p.2 ∧ ¬ build (bopM p.1) (uopM p.1) (target &&& p.1) (p.2 - 1) (avM_fn p.1))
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
      (ws.map W.tt).Nodup → (∀ w ∈ ws, WWF M pairs lanes w) →
      LaneInv avM_fn lanes k pz ws →
      livePorN (bopM M) (uopM M) target ls zs budget (ws.map W.tt).toFinset →
      zs.length ≤ k →
      noptN strongZero M target (M ^^^ target) (2 ^ pairs.length - 1)
        (packedGuard lanes.length) k budget ls pz ws = true := by
  intro k; induction k with
  | zero =>
    intro budget ls pz zs ws hnd _ _ hpor hle
    have hz0 : zs = [] := List.eq_nil_of_length_eq_zero (by omega)
    subst hz0
    obtain ⟨x, rfl, hx⟩ := singleton_list_map hnd hpor
    simp [noptN, isGoalW_eq, hx]
  | succ k ih =>
    cases k with
    | zero =>
      intro budget ls pz zs ws hnd _ _ hpor hle
      exact hbase1 hnd (livePorN_to_trace hpor) hle
    | succ k =>
      cases k with
      | zero =>
        intro budget ls pz zs ws hnd hwf _ hpor hle
        exact hbase2 hnd (fun w hw => (hwf w hw).sub) (livePorN_to_trace hpor) hle
      | succ k =>
        intro budget ls pz zs ws hnd hwf hinv hpor hle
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
            step_kidsN strongZero hp hL_ok hzero hnd hwf hinv hpor hle hg
          exact ⟨c, hc, ih c.1 c.2.ls c.2.pz zs' c.2.ws hnc hwfc hinvc hporc hle'⟩

-- All base cases and the zero-budget pruning hypothesis are discharged here.
theorem noptN_complete {M target : ℕ} {avM_fn : ℕ → Finset ℕ}
    {pairs : List (ℕ × ℕ)} {lanes : List (ℕ × ℕ)}
    (strongZero : Bool) (ht0 : target ≠ 0) (ht1 : target ≠ M)
    (hp : ∀ pq ∈ pairs, M.testBit pq.1 = true ∧ target.testBit pq.1 = true ∧
                        M.testBit pq.2 = true ∧ target.testBit pq.2 = false)
    (hL_ok : ∀ p ∈ lanes, p.1 &&& M = p.1 ∧ target &&& p.1 ≠ 0 ∧ target &&& p.1 ≠ p.1 ∧
      1 ≤ p.2 ∧ ¬ build (bopM p.1) (uopM p.1) (target &&& p.1) (p.2 - 1) (avM_fn p.1)) :
    ∀ (k budget ls pz : ℕ) (zs : List ℕ) (ws : List W),
      (ws.map W.tt).Nodup → (∀ w ∈ ws, WWF M pairs lanes w) →
      LaneInv avM_fn lanes k pz ws →
      livePorN (bopM M) (uopM M) target ls zs budget (ws.map W.tt).toFinset →
      zs.length ≤ k →
      noptN strongZero M target (M ^^^ target) (2 ^ pairs.length - 1)
        (packedGuard lanes.length) k budget ls pz ws = true := by
  apply noptN_complete_core strongZero hp hL_ok
  · exact PEqualNP.Outside.NotBudgetResearch.NumericalZeroBudget.ncuts0_of_liveN hp
  · exact PEqualNP.Outside.NotBudgetResearch.reach1N_complete
  · intro budget zs ws hnd hsub htr hle
    exact PEqualNP.Outside.NotBudgetResearch.reach2N_complete hnd hsub ht0 ht1 htr hle

end PEqualNP.Research.NotBudgetSoundness
