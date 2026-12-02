import RowSymmetry
import BudgetLaneNode

namespace PEqualNP.Research.RowSymmetry
open PEqualNP.Outside.V_meta_125422__k13_aux
open PEqualNP.Outside.NotBudgetResearch (buildN)
open PEqualNP.Research.NotBudgetSoundness (SubRefuteN)

theorem buildN_map {α β : Type} [DecidableEq α] [DecidableEq β]
    {bopA : α → α → Finset α} {uopA : α → Finset α} {goalA : α}
    {bopB : β → β → Finset β} {uopB : β → Finset β} {goalB : β}
    (f : α → β) (hf : Function.Injective f) (hg : f goalA = goalB)
    (hbin : ∀ a b z, z ∈ bopA a b → f z ∈ bopB (f a) (f b))
    (hun : ∀ a z, z ∈ uopA a → f z ∈ uopB (f a))
    {k budget : Nat} {av : Finset α} (h : buildN bopA uopA goalA k budget av) :
    buildN bopB uopB goalB k budget (av.image f) := by
  induction k generalizing budget av with
  | zero =>
    change goalB ∈ av.image f
    rw [← hg]
    exact Finset.mem_image_of_mem f h
  | succ k ih =>
    rcases h with skip | ⟨a, ha, b, hb, hab, z, hz, tail⟩ |
      ⟨a, ha, z, hz, remaining, hbudget, tail⟩
    · exact Or.inl (ih skip)
    · refine Or.inr (Or.inl ⟨f a, Finset.mem_image_of_mem f ha,
        f b, Finset.mem_image_of_mem f hb, fun he => hab (hf he), f z, hbin a b z hz, ?_⟩)
      simpa only [Finset.image_insert] using ih tail
    · refine Or.inr (Or.inr ⟨f a, Finset.mem_image_of_mem f ha,
        f z, hun a z hz, remaining, hbudget, ?_⟩)
      simpa only [Finset.image_insert] using ih tail

theorem buildN_swapRows35 {M target k budget : Nat} {av : Finset Nat}
    (h : buildN (bopM M) (uopM M) target k budget av) :
    buildN (bopM (swapRows35 M)) (uopM (swapRows35 M))
      (swapRows35 target) k budget (av.image swapRows35) := by
  exact buildN_map swapRows35 swapRows35_injective rfl
    (fun _ _ _ hz => swapRows35_bop_mem hz)
    (fun _ _ hz => swapRows35_uop_mem hz) h

theorem SubRefuteN_swapRows35 {M k budget : Nat} (h : SubRefuteN M k budget) :
    SubRefuteN (swapRows35 M) k budget := by
  intro hb
  apply h
  have hh := buildN_swapRows35 hb
  simpa only [swapRows35_and, swapRows35_target, swapRows35_avM,
    swapRows35_involutive] using hh

lemma SubRefuteN_swapRows35_iff (M k budget : Nat) :
    SubRefuteN (swapRows35 M) k budget ↔ SubRefuteN M k budget := by
  constructor
  · intro h
    have hh := SubRefuteN_swapRows35 h
    simpa only [swapRows35_involutive] using hh
  · exact SubRefuteN_swapRows35

lemma swapRows35_row3 : swapRows35 68702961663 = 1073741823 := by decide +kernel

theorem row5_of_row3 {k budget : Nat} (h : SubRefuteN 68702961663 k budget) :
    SubRefuteN 1073741823 k budget := by
  simpa only [swapRows35_row3] using SubRefuteN_swapRows35 h

theorem row3_row5_col5_lanes
    (hrow3 : SubRefuteN 68702961663 12 1)
    (hcol5 : SubRefuteN 33814345695 12 1) :
    ∀ p ∈ ([(68702961663, 13), (1073741823, 13), (33814345695, 13)] : List (Nat × Nat)),
      SubRefuteN p.1 (p.2 - 1) 1 := by
  intro p hp
  simp only [List.mem_cons] at hp
  rcases hp with rfl | rfl | rfl | hp
  · exact hrow3
  · exact row5_of_row3 hrow3
  · exact hcol5
  · cases hp

end PEqualNP.Research.RowSymmetry
