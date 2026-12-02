from pathlib import Path
base=Path('/workspace/scratch/911358bbbac2/pnp-dec2')
src=(base/'not-budget-compute/Baseline125422.lean').read_text()
def cut(a,b): return src[src.index(a):src.index(b)]
head='''import Baseline125422
import NotBudget
import BudgetProjection
import BudgetReachSnoc

namespace PEqualNP.Outside.NotBudgetResearch
open PEqualNP.Outside.V_meta_125422__k13_aux

'''
defn=cut('def LaneInv (','lemma laneInv_guard ')
defn=defn.replace('def LaneInv (','def LaneInvN (')
defn=defn.replace('(k pz : ℕ)', '(B budget k pz : ℕ)')
defn=defn.replace('reachAv (bopM M_l) (uopM M_l) u ', 'reachAvN (bopM M_l) (uopM M_l) u (B - budget) ')
guard=cut('lemma laneInv_guard ', 'lemma mem_kidsBInner_app ')
guard=guard.replace('lemma laneInv_guard ', 'lemma laneInvN_guard ')
guard=guard.replace('(hL_ok :', '{B budget : ℕ} (hbudget : budget ≤ B)\n    (hL_ok :')
guard=guard.replace('¬ build (', '¬ buildN (').replace('(p.2 - 1) (avM_fn', '(p.2 - 1) B (avM_fn')
guard=guard.replace('LaneInv avM_fn lanes', 'LaneInvN avM_fn lanes B budget')
guard=guard.replace('(htr : liveTrace (bopM M) (uopM M) target zs ', '(htr : liveTraceN (bopM M) (uopM M) target zs budget ')
guard=guard.replace('liveTrace_proj_submat hsub_l ht0_l ht1_l zs ', 'liveTrace_proj_submatN hsub_l ht0_l ht1_l zs budget ')
guard=guard.replace('have hb_all := reachAv_build hr_av hb_m', 'have hb_all := reachAvN_build hr_av hb_m\n  rw [Nat.sub_add_cancel hbudget] at hb_all')
guard=guard.replace('(build_mono hb_all', '(buildN_mono hb_all')
binary=cut('lemma laneInv_binary_step ', 'lemma laneInv_unary_step ')
binary=binary.replace('lemma laneInv_binary_step ', 'lemma laneInvN_binary_step ')
binary=binary.replace('{k pz : ℕ}', '{B budget k pz : ℕ}')
binary=binary.replace('LaneInv avM_fn lanes', 'LaneInvN avM_fn lanes B budget')
binary=binary.replace('reachAv (bopM M_l) (uopM M_l) u\' ', 'reachAvN (bopM M_l) (uopM M_l) u\' (B - budget) ')
binary=binary.replace('reachAv_snoc_', 'reachAvN_snoc_')
unary=cut('lemma laneInv_unary_step ', 'lemma step_kidsL ')
unary=unary.replace('lemma laneInv_unary_step ', 'lemma laneInvN_unary_step ')
unary=unary.replace('{k pz : ℕ}', '{B budget k pz : ℕ} (hbudget : budget ≤ B) (hpos : 0 < budget)')
unary=unary.replace('(hinv : LaneInv avM_fn lanes', '(hinv : LaneInvN avM_fn lanes B budget')
unary=unary.replace('    LaneInv avM_fn lanes k', '    LaneInvN avM_fn lanes B (budget - 1) k')
unary=unary.replace('reachAv (bopM M_l) (uopM M_l) u\' ', 'reachAvN (bopM M_l) (uopM M_l) u\' (B - (budget - 1)) ')
unary=unary.replace(':= by\n  have hac_bl', ':= by\n  have hspent : B - budget + 1 = B - (budget - 1) := by omega\n  have hac_bl', 1)
unary=unary.replace('reachAv_snoc_noop hr_av', 'reachAvN_budget_mono (reachAvN_snoc_noop hr_av) (by omega)')
unary=unary.replace("reachAv_snoc_uop hr_av ha' hz'", "(by simpa [hspent] using reachAvN_snoc_uop hr_av ha' hz')")
unary=unary.replace('refine ⟨u, av, hr_av, ?_, by omega⟩', 'refine ⟨u, av, reachAvN_budget_mono hr_av (by omega), ?_, by omega⟩')
out=head+defn+guard+binary+unary+'end PEqualNP.Outside.NotBudgetResearch\n'
(base/'not-budget/BudgetLaneInvariant.lean').write_text(out)
print(len(out.encode()), len(out.splitlines()))
