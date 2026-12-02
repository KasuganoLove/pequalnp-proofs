import RootProjection
import BudgetRootObligations
import BudgetInputTransport

namespace PEqualNP.Research.RootProjection

open PEqualNP.Outside.V_meta_125422__k13_aux
open PEqualNP.Outside.NotBudgetResearch (liveTraceN)
open PEqualNP.Research.NotBudgetCompute
open PEqualNP.Research.NotBudgetSoundness

def RefutesInputN (I : List Nat) (M K budget : Nat) : Prop :=
  ∀ zs : List Nat, zs.length ≤ K →
    ¬ liveTraceN (bopM M) (uopM M) (TARGET_FULL &&& M) zs budget I.toFinset

theorem input_projection_covered (I : List Nat) (M : Nat) :
    ∀ w ∈ I.toFinset, inAvailM M (avMI I M) (w &&& M) := by
  intro w hw
  by_cases h0 : w &&& M = 0
  · exact Or.inl h0
  by_cases h1 : w &&& M = M
  · exact Or.inr (Or.inl h1)
  exact Or.inr (Or.inr (Finset.mem_filter.mpr
    ⟨List.mem_toFinset.mpr (List.mem_map.mpr
      ⟨w, List.mem_toFinset.mp hw, rfl⟩), h0, h1⟩))

theorem input_refuted_of_projection {I : List Nat} {M M' K threshold budget : Nat}
    (hsub : M' &&& M = M')
    (ht0 : TARGET_FULL &&& M' ≠ 0) (ht1 : TARGET_FULL &&& M' ≠ M')
    (hno : SubRefuteNI I M' threshold budget)
    (hcut : K ≤ threshold +
      (I.toFinset.filter (fun w => isFlatOn M' w = true)).card) :
    RefutesInputN I M K budget := by
  have ht : (TARGET_FULL &&& M) &&& M' = TARGET_FULL &&& M' := by
    rw [Nat.and_assoc, Nat.and_comm M M', hsub]
  intro zs hlen htrace
  apply refute_live_of_projection hsub
    (ht ▸ ht0) (ht ▸ ht1) (input_projection_covered I M')
    (ht ▸ hno) hcut htrace hlen

theorem buildN_refuted_of_input_obligations {M K budget : Nat}
    {lanes : List (Nat × Nat)} {inputs : List (List Nat)}
    (hchk : checkRootNode M K lanes = true)
    (hL : ∀ p ∈ lanes, SubRefuteN p.1 (p.2 - 1) budget)
    (hcover : (rootsN M (TARGET_FULL &&& M) K lanes).all
      (fun s => inputs.contains (s.ws.map W.tt)) = true)
    (hI : ∀ I ∈ inputs, RefutesInputN I M K budget) :
    SubRefuteN M K budget := by
  apply buildN_refuted_of_root_obligations hchk hL
  intro s hs zs hlen
  have hmem := List.all_eq_true.mp hcover s hs
  have hi : s.ws.map W.tt ∈ inputs := by simpa using hmem
  exact hI _ hi zs hlen

end PEqualNP.Research.RootProjection
