import BudgetInputNode

namespace PEqualNP.Research.NotBudgetSoundness

open PEqualNP.Outside.V_meta_125422__k13_aux
open PEqualNP.Outside.NotBudgetResearch (buildN_subset)

theorem avMI_subset {I J : List Nat} (hsub : I ⊆ J) (M : Nat) :
    avMI I M ⊆ avMI J M := by
  intro x hx
  obtain ⟨hxmap, hx0, hx1⟩ := Finset.mem_filter.mp hx
  obtain ⟨u, hu, hueq⟩ := List.mem_map.mp (List.mem_toFinset.mp hxmap)
  exact Finset.mem_filter.mpr
    ⟨List.mem_toFinset.mpr (List.mem_map.mpr ⟨u, hsub hu, hueq⟩), hx0, hx1⟩

theorem SubRefuteNI_of_avMI_subset {I J : List Nat} {M k budget : Nat}
    (hsub : avMI I M ⊆ avMI J M) (h : SubRefuteNI J M k budget) :
    SubRefuteNI I M k budget := by
  intro hb
  exact h (buildN_subset hb hsub)

theorem SubRefuteNI_mono_inputs {I J : List Nat} {M k budget : Nat}
    (hsub : I ⊆ J) (h : SubRefuteNI J M k budget) :
    SubRefuteNI I M k budget :=
  SubRefuteNI_of_avMI_subset (avMI_subset hsub M) h

theorem SubRefuteNI_of_SubRefuteN {I : List Nat} {M k budget : Nat}
    (hsub : I ⊆ INP_ALL) (h : SubRefuteN M k budget) :
    SubRefuteNI I M k budget :=
  SubRefuteNI_mono_inputs hsub ((SubRefuteNI_all M k budget).mpr h)

theorem SubRefuteNI_of_SubRefute {I : List Nat} {M k budget : Nat}
    (hsub : I ⊆ INP_ALL) (h : SubRefute M k) :
    SubRefuteNI I M k budget :=
  SubRefuteNI_of_SubRefuteN hsub (SubRefuteN_of_SubRefute h)

end PEqualNP.Research.NotBudgetSoundness
