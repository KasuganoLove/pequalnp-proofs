import BudgetProjection

namespace PEqualNP.Research.RootProjection
open PEqualNP.Outside.V_meta_125422__k13_aux
open PEqualNP.Outside.NotBudgetResearch (buildN liveTraceN buildN_mono liveTrace_proj_submatN)

theorem refute_live_of_projection {M M' target K threshold budget : Nat}
    {zs : List Nat} {s av : Finset Nat}
    (hsub : M' &&& M = M')
    (ht0 : target &&& M' ≠ 0) (ht1 : target &&& M' ≠ M')
    (hcover : ∀ w ∈ s, inAvailM M' av (w &&& M'))
    (hno : ¬ buildN (bopM M') (uopM M') (target &&& M') threshold budget av)
    (hcut : K ≤ threshold + (s.filter (fun w => isFlatOn M' w = true)).card)
    (htrace : liveTraceN (bopM M) (uopM M) target zs budget s)
    (hlen : zs.length ≤ K) : False := by
  obtain ⟨m, hm, hb⟩ := liveTrace_proj_submatN hsub ht0 ht1 zs budget s av htrace hcover
  exact hno (buildN_mono hb (by omega))

theorem refute_live_of_projection_sub {M M' target K budget : Nat}
    {zs : List Nat} {s av : Finset Nat}
    (hsub : M' &&& M = M')
    (ht0 : target &&& M' ≠ 0) (ht1 : target &&& M' ≠ M')
    (hcover : ∀ w ∈ s, inAvailM M' av (w &&& M'))
    (hno : ¬ buildN (bopM M') (uopM M') (target &&& M')
      (K - (s.filter (fun w => isFlatOn M' w = true)).card) budget av)
    (htrace : liveTraceN (bopM M) (uopM M) target zs budget s)
    (hlen : zs.length ≤ K) : False := by
  obtain ⟨m, hm, hb⟩ := liveTrace_proj_submatN hsub ht0 ht1 zs budget s av htrace hcover
  exact hno (buildN_mono hb (by omega))

end PEqualNP.Research.RootProjection
