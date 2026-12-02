import BudgetRowSymmetry
import BudgetInputTransport

namespace PEqualNP.Research.InputPermutation
open PEqualNP.Outside.V_meta_125422__k13_aux
open PEqualNP.Outside.NotBudgetResearch (buildN buildN_subset)
open PEqualNP.Research.NotBudgetSoundness
open PEqualNP.Research.RowSymmetry (buildN_map)

def swapGateWord (i j w : Nat) : Nat :=
  if w.testBit i = w.testBit j then w else w ^^^ ((2^i) ||| (2^j))

theorem swapGateWord_bit (i j w k : Nat) :
    (swapGateWord i j w).testBit k = w.testBit (Equiv.swap i j k) := by
  by_cases eqij : i = j
  · subst j
    simp [swapGateWord]
  by_cases ki : k = i
  · subst k
    simp only [Equiv.swap_apply_left]
    by_cases h : w.testBit i = w.testBit j
    · simpa only [swapGateWord, if_pos h] using h
    · simp only [swapGateWord, if_neg h, Nat.testBit_xor, Nat.testBit_lor,
        Nat.testBit_two_pow_self, Bool.true_or]
      cases a : w.testBit i <;> cases b : w.testBit j <;> simp_all
  by_cases kj : k = j
  · subst k
    simp only [Equiv.swap_apply_right]
    by_cases h : w.testBit i = w.testBit j
    · simpa only [swapGateWord, if_pos h] using h.symm
    · simp only [swapGateWord, if_neg h, Nat.testBit_xor, Nat.testBit_lor,
        Nat.testBit_two_pow_self, Bool.or_true]
      cases a : w.testBit i <;> cases b : w.testBit j <;> simp_all
  · rw [Equiv.swap_apply_of_ne_of_ne ki kj]
    unfold swapGateWord
    split
    · rfl
    · simp [Nat.testBit_xor, Nat.testBit_lor, Nat.testBit_two_pow_of_ne (Ne.symm ki),
        Nat.testBit_two_pow_of_ne (Ne.symm kj)]

def permGateWord : List (Nat × Nat) → Nat → Nat
  | [], w => w
  | (i,j)::xs, w => swapGateWord i j (permGateWord xs w)

def permGateIndex : List (Nat × Nat) → Equiv.Perm Nat
  | [] => Equiv.refl _
  | (i,j)::xs => (Equiv.swap i j).trans (permGateIndex xs)

theorem permGateWord_bit (xs : List (Nat × Nat)) (w k : Nat) :
    (permGateWord xs w).testBit k = w.testBit (permGateIndex xs k) := by
  induction xs generalizing k with
  | nil => rfl
  | cons p tail ih =>
    rcases p with ⟨i,j⟩
    exact (swapGateWord_bit i j _ k).trans (ih _)

theorem permGateWord_inj (xs : List (Nat × Nat)) : Function.Injective (permGateWord xs) := by
  intro x y eq
  apply Nat.eq_of_testBit_eq
  intro k
  obtain ⟨j,rfl⟩ := (permGateIndex xs).surjective k
  simpa only [permGateWord_bit] using congrArg (fun z : Nat => z.testBit j) eq

theorem permGateWord_and (xs : List (Nat × Nat)) (a b : Nat) :
    permGateWord xs (a &&& b) = permGateWord xs a &&& permGateWord xs b := by
  apply Nat.eq_of_testBit_eq
  intro j
  simp only [permGateWord_bit, Nat.testBit_land]

theorem permGateWord_or (xs : List (Nat × Nat)) (a b : Nat) :
    permGateWord xs (a ||| b) = permGateWord xs a ||| permGateWord xs b := by
  apply Nat.eq_of_testBit_eq
  intro j
  simp only [permGateWord_bit, Nat.testBit_lor]

theorem permGateWord_xor (xs : List (Nat × Nat)) (a b : Nat) :
    permGateWord xs (a ^^^ b) = permGateWord xs a ^^^ permGateWord xs b := by
  apply Nat.eq_of_testBit_eq
  intro j
  simp only [permGateWord_bit, Nat.testBit_xor]

theorem permGateWord_zero (xs : List (Nat × Nat)) : permGateWord xs 0 = 0 := by
  apply Nat.eq_of_testBit_eq
  intro j
  simp [permGateWord_bit]

theorem permGateWord_buildN (xs : List (Nat × Nat)) {M target k budget : Nat}
    {av : Finset Nat} (h : buildN (bopM M) (uopM M) target k budget av) :
    buildN (bopM (permGateWord xs M)) (uopM (permGateWord xs M))
      (permGateWord xs target) k budget (av.image (permGateWord xs)) := by
  apply buildN_map (permGateWord xs) (permGateWord_inj xs) rfl ?_ ?_ h
  · intro a b z hz
    obtain ⟨hop, hz0, hzM⟩ := Finset.mem_filter.mp hz
    refine Finset.mem_filter.mpr ⟨?_, ?_, ?_⟩
    · simp only [Finset.mem_insert, Finset.mem_singleton] at hop ⊢
      rcases hop with rfl | rfl
      · exact Or.inl (permGateWord_and xs a b)
      · exact Or.inr (permGateWord_or xs a b)
    · intro he; apply hz0; apply permGateWord_inj xs
      simpa only [permGateWord_zero] using he
    · exact fun he => hzM (permGateWord_inj xs he)
  · intro a z hz
    obtain ⟨hop, hz0, hzM⟩ := Finset.mem_filter.mp hz
    refine Finset.mem_filter.mpr ⟨?_, ?_, ?_⟩
    · have he : z = M ^^^ a := Finset.mem_singleton.mp hop
      exact Finset.mem_singleton.mpr (by rw [he, permGateWord_xor])
    · intro he; apply hz0; apply permGateWord_inj xs
      simpa only [permGateWord_zero] using he
    · exact fun he => hzM (permGateWord_inj xs he)

theorem transportNI (xs : List (Nat × Nat)) {I J : List Nat} {M M' k budget : Nat}
    (hM : permGateWord xs M = M')
    (hT : permGateWord xs (TARGET_FULL &&& M) = TARGET_FULL &&& M')
    (hA : (avMI I M).image (permGateWord xs) ⊆ avMI J M')
    (h : SubRefuteNI J M' k budget) : SubRefuteNI I M k budget := by
  intro hb
  have hb' := permGateWord_buildN xs hb
  rw [hM, hT] at hb'
  exact h (buildN_subset hb' hA)

end PEqualNP.Research.InputPermutation
