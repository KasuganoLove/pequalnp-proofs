from pathlib import Path
b=Path('/workspace/scratch/911358bbbac2/pnp-dec2/not-budget')
src=(b/'BudgetSearch.lean').read_text()
a=src.index('-- Base-case assumptions')
src=src[a:]
src=src.replace('noptN_complete_core', 'noptNN_complete_core').replace('noptN_complete ', 'noptNN_complete ')
src=src.replace('{M target : ℕ}', '{M target B : ℕ}')
src=src.replace('¬ build (', '¬ buildN (').replace('(p.2 - 1) (avM_fn', '(p.2 - 1) B (avM_fn')
src=src.replace('      (ws.map W.tt).Nodup → (∀ w ∈ ws, WWF M pairs lanes w) →\n      LaneInv', '      budget ≤ B →\n      (ws.map W.tt).Nodup → (∀ w ∈ ws, WWF M pairs lanes w) →\n      LaneInv')
src=src.replace('LaneInv avM_fn lanes k', 'LaneInvN avM_fn lanes B budget k')
src=src.replace('intro budget ls pz zs ws hnd _ _ hpor hle', 'intro budget ls pz zs ws _ hnd _ _ hpor hle')
src=src.replace('intro budget ls pz zs ws hnd hwf _ hpor hle', 'intro budget ls pz zs ws _ hnd hwf _ hpor hle')
src=src.replace('intro budget ls pz zs ws hnd hwf hinv hpor hle', 'intro budget ls pz zs ws hbudget hnd hwf hinv hpor hle')
src=src.replace('step_kidsN strongZero hp hL_ok hzero hnd', 'step_kidsNN strongZero hp hL_ok hzero hbudget hnd')
src=src.replace("ih c.1 c.2.ls c.2.pz zs' c.2.ws hnc", "ih c.1 c.2.ls c.2.pz zs' c.2.ws ((kidsN_budget_le hc).trans hbudget) hnc")
head='''import BudgetSearch
import BudgetLaneInvariant
import BudgetLaneSoundness

namespace PEqualNP.Research.NotBudgetSoundness
open PEqualNP.Outside.V_meta_125422__k13_aux
open PEqualNP.Research.NotBudgetCompute
open PEqualNP.Outside.NotBudgetResearch
  (buildN liveTraceN livePorN livePorN_to_trace LaneInvN)

'''
(b/'BudgetLaneSearch.lean').write_text(head+src)
print(len((head+src).encode()), len((head+src).splitlines()))
