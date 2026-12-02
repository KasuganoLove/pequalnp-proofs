import Baseline125422

namespace PEqualNP.Research.RowSymmetry

open PEqualNP.Outside.V_meta_125422__k13_aux

-- Exchange the six-bit blocks for rows 3 and 5; all other positions are fixed.
def swapRows35 (x : Nat) : Nat :=
  let d := ((x >>> 18) ^^^ (x >>> 30)) &&& 63
  (x ^^^ (d <<< 18)) ^^^ (d <<< 30)

def swapIndex35 (i : Nat) : Nat :=
  if 18 ≤ i ∧ i < 24 then i + 12
  else if 30 ≤ i ∧ i < 36 then i - 12
  else i

lemma swapIndex35_involutive (i : Nat) : swapIndex35 (swapIndex35 i) = i := by
  simp only [swapIndex35]
  split_ifs <;> omega

lemma swapRows35_testBit (x i : Nat) :
    (swapRows35 x).testBit i = x.testBit (swapIndex35 i) := by
  have hmask (j : Nat) : (63 : Nat).testBit j = decide (j < 6) := by
    change (2 ^ 6 - 1 : Nat).testBit j = _
    rw [Nat.testBit_two_pow_sub_one]
  simp only [swapRows35, Nat.testBit_xor, Nat.testBit_shiftLeft,
    Nat.testBit_land, Nat.testBit_shiftRight, hmask]
  by_cases h18 : i < 18
  · have hn18 : ¬18 ≤ i := by omega
    have hn30 : ¬30 ≤ i := by omega
    simp [swapIndex35, hn18, hn30]
  · have hg18 : 18 ≤ i := by omega
    by_cases h24 : i < 24
    · have hn30 : ¬30 ≤ i := by omega
      have hm18 : i - 18 < 6 := by omega
      have he18 : 18 + (i - 18) = i := by omega
      have he30 : 30 + (i - 18) = i + 12 := by omega
      cases hx : x.testBit i <;> cases hy : x.testBit (i + 12) <;>
        simp [swapIndex35, hg18, h24, hn30, hm18, he18, he30, hx, hy]
    · have hg24 : 24 ≤ i := by omega
      have hm18 : ¬i - 18 < 6 := by omega
      by_cases h30 : i < 30
      · have hn30 : ¬30 ≤ i := by omega
        simp [swapIndex35, hg18, h24, hn30, hm18]
      · have hg30 : 30 ≤ i := by omega
        by_cases h36 : i < 36
        · have hm30 : i - 30 < 6 := by omega
          have he18 : 18 + (i - 30) = i - 12 := by omega
          have he30 : 30 + (i - 30) = i := by omega
          cases hx : x.testBit i <;> cases hy : x.testBit (i - 12) <;>
            simp [swapIndex35, hg18, h24, hg30, h36, hm18, hm30, he18, he30, hx, hy]
        · have hm30 : ¬i - 30 < 6 := by omega
          simp [swapIndex35, hg18, h24, hg30, h36, hm18, hm30]

lemma swapRows35_involutive (x : Nat) : swapRows35 (swapRows35 x) = x := by
  apply Nat.eq_of_testBit_eq
  intro i
  rw [swapRows35_testBit, swapRows35_testBit, swapIndex35_involutive]

lemma swapRows35_injective : Function.Injective swapRows35 := by
  intro x y h
  have hh := congrArg swapRows35 h
  simpa only [swapRows35_involutive] using hh

lemma swapRows35_zero : swapRows35 0 = 0 := by decide +kernel

lemma swapRows35_and (x y : Nat) :
    swapRows35 (x &&& y) = swapRows35 x &&& swapRows35 y := by
  apply Nat.eq_of_testBit_eq
  intro i
  simp only [swapRows35_testBit, Nat.testBit_land]

lemma swapRows35_or (x y : Nat) :
    swapRows35 (x ||| y) = swapRows35 x ||| swapRows35 y := by
  apply Nat.eq_of_testBit_eq
  intro i
  simp only [swapRows35_testBit, Nat.testBit_lor]

lemma swapRows35_xor (x y : Nat) :
    swapRows35 (x ^^^ y) = swapRows35 x ^^^ swapRows35 y := by
  apply Nat.eq_of_testBit_eq
  intro i
  simp only [swapRows35_testBit, Nat.testBit_xor]

lemma swapRows35_target : swapRows35 TARGET_FULL = TARGET_FULL := by decide +kernel

-- An injective operation homomorphism transports every bounded build derivation.
theorem build_map {α β : Type} [DecidableEq α] [DecidableEq β]
    {bopA : α → α → Finset α} {uopA : α → Finset α} {goalA : α}
    {bopB : β → β → Finset β} {uopB : β → Finset β} {goalB : β}
    (f : α → β) (hf : Function.Injective f) (hg : f goalA = goalB)
    (hbin : ∀ a b z, z ∈ bopA a b → f z ∈ bopB (f a) (f b))
    (hun : ∀ a z, z ∈ uopA a → f z ∈ uopB (f a))
    {k : Nat} {av : Finset α} (h : build bopA uopA goalA k av) :
    build bopB uopB goalB k (av.image f) := by
  induction k generalizing av with
  | zero =>
    change goalB ∈ av.image f
    rw [← hg]
    exact Finset.mem_image_of_mem f h
  | succ k ih =>
    rcases h with skip | ⟨a, ha, b, hb, hab, z, hz, tail⟩ | ⟨a, ha, z, hz, tail⟩
    · exact Or.inl (ih skip)
    · refine Or.inr (Or.inl ⟨f a, Finset.mem_image_of_mem f ha,
        f b, Finset.mem_image_of_mem f hb, fun he => hab (hf he), f z, hbin a b z hz, ?_⟩)
      simpa only [Finset.image_insert] using ih tail
    · refine Or.inr (Or.inr ⟨f a, Finset.mem_image_of_mem f ha, f z, hun a z hz, ?_⟩)
      simpa only [Finset.image_insert] using ih tail

lemma swapRows35_bop_mem {M a b z : Nat} (hz : z ∈ bopM M a b) :
    swapRows35 z ∈ bopM (swapRows35 M) (swapRows35 a) (swapRows35 b) := by
  rcases Finset.mem_filter.mp hz with ⟨hop, hz0, hzM⟩
  refine Finset.mem_filter.mpr ⟨?_, ?_, ?_⟩
  · simp only [Finset.mem_insert, Finset.mem_singleton] at hop ⊢
    rcases hop with h | h
    · left; rw [h, swapRows35_and]
    · right; rw [h, swapRows35_or]
  · intro h; apply hz0; apply swapRows35_injective
    simpa only [swapRows35_zero] using h
  · exact fun h => hzM (swapRows35_injective h)

lemma swapRows35_uop_mem {M a z : Nat} (hz : z ∈ uopM M a) :
    swapRows35 z ∈ uopM (swapRows35 M) (swapRows35 a) := by
  rcases Finset.mem_filter.mp hz with ⟨hop, hz0, hzM⟩
  refine Finset.mem_filter.mpr ⟨?_, ?_, ?_⟩
  · have he : z = M ^^^ a := Finset.mem_singleton.mp hop
    exact Finset.mem_singleton.mpr (by rw [he, swapRows35_xor])
  · intro h; apply hz0; apply swapRows35_injective
    simpa only [swapRows35_zero] using h
  · exact fun h => hzM (swapRows35_injective h)

theorem build_swapRows35 {M target k : Nat} {av : Finset Nat}
    (h : build (bopM M) (uopM M) target k av) :
    build (bopM (swapRows35 M)) (uopM (swapRows35 M))
      (swapRows35 target) k (av.image swapRows35) := by
  exact build_map swapRows35 swapRows35_injective rfl
    (fun _ _ _ hz => swapRows35_bop_mem hz)
    (fun _ _ hz => swapRows35_uop_mem hz) h

lemma swapRows35_inputs : INP_ALL.toFinset.image swapRows35 = INP_ALL.toFinset := by
  decide +kernel

lemma swapRows35_input_mem {u : Nat} (hu : u ∈ INP_ALL) : swapRows35 u ∈ INP_ALL := by
  apply List.mem_toFinset.mp
  rw [← swapRows35_inputs]
  exact Finset.mem_image_of_mem swapRows35 (List.mem_toFinset.mpr hu)

lemma swapRows35_avM_mem (M : Nat) {x : Nat} (hx : x ∈ avM M) :
    swapRows35 x ∈ avM (swapRows35 M) := by
  rcases Finset.mem_filter.mp hx with ⟨hxm, hx0, hxM⟩
  obtain ⟨u, hu, rfl⟩ := List.mem_map.mp (List.mem_toFinset.mp hxm)
  refine Finset.mem_filter.mpr ⟨?_, ?_, ?_⟩
  · apply List.mem_toFinset.mpr
    exact List.mem_map.mpr ⟨swapRows35 u, swapRows35_input_mem hu, (swapRows35_and u M).symm⟩
  · intro h; apply hx0; apply swapRows35_injective
    simpa only [swapRows35_zero] using h
  · exact fun h => hxM (swapRows35_injective h)

lemma swapRows35_avM (M : Nat) :
    (avM M).image swapRows35 = avM (swapRows35 M) := by
  ext x
  constructor
  · intro hx
    obtain ⟨y, hy, rfl⟩ := Finset.mem_image.mp hx
    exact swapRows35_avM_mem M hy
  · intro hx
    refine Finset.mem_image.mpr ⟨swapRows35 x, ?_, swapRows35_involutive x⟩
    have hh := swapRows35_avM_mem (swapRows35 M) hx
    simpa only [swapRows35_involutive] using hh

-- The symmetric restriction has exactly the same lower bound; no search is repeated.
theorem SubRefute_swapRows35 {M k : Nat} (h : SubRefute M k) :
    SubRefute (swapRows35 M) k := by
  intro hb
  apply h
  have hh := build_swapRows35 hb
  simpa only [swapRows35_and, swapRows35_target, swapRows35_avM,
    swapRows35_involutive] using hh

lemma SubRefute_swapRows35_iff (M k : Nat) :
    SubRefute (swapRows35 M) k ↔ SubRefute M k := by
  constructor
  · intro h
    have hh := SubRefute_swapRows35 h
    simpa only [swapRows35_involutive] using hh
  · exact SubRefute_swapRows35

end PEqualNP.Research.RowSymmetry
