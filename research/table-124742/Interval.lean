import Lower13

namespace Table124742

open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity PEqualNP.Represents

def core : Circuit :=
  ⟨[⟨.or, [9, 5]⟩,
    ⟨.or, [6, 12]⟩,
    ⟨.or, [1, 7]⟩,
    ⟨.or, [14, 2]⟩,
    ⟨.or, [0, 13]⟩,
    ⟨.and, [16, 15]⟩,
    ⟨.and, [3, 8]⟩,
    ⟨.or, [18, 13]⟩,
    ⟨.or, [19, 14]⟩,
    ⟨.not, [20]⟩,
    ⟨.or, [17, 21]⟩], 22⟩

set_option maxRecDepth 12000 in
/-- The five-by-five restriction extended to the six-by-six instance.
    The two exceptions are the only cells requiring correction. -/
theorem core_table : ∀ i j : Fin 6, core.eval (oneEach i j) =
    if i = 2 ∧ j = 4 then true else if i = 5 ∧ j = 0 then false else graph i j := by
  decide +kernel

def signedWitness : Circuit :=
  ⟨[⟨.or, [9, 5]⟩,
    ⟨.or, [6, 12]⟩,
    ⟨.or, [2, 6]⟩,
    ⟨.or, [5, 10]⟩,
    ⟨.and, [14, 15]⟩,
    ⟨.or, [1, 7]⟩,
    ⟨.or, [17, 16]⟩,
    ⟨.or, [18, 2]⟩,
    ⟨.or, [0, 13]⟩,
    ⟨.and, [20, 19]⟩,
    ⟨.and, [3, 8]⟩,
    ⟨.or, [22, 13]⟩,
    ⟨.or, [23, 18]⟩,
    ⟨.not, [24]⟩,
    ⟨.or, [21, 25]⟩], 26⟩

def allowed (C : Circuit) : Prop :=
  FanInTwo C ∧ NestedCover.ReadsBack 12 C ∧ PEqualNP.NotBracket.notCount C ≤ 1 ∧
    Represents graph C

theorem signed_fan : FanInTwo signedWitness := by
  intro g hg
  simp only [signedWitness,List.mem_cons,List.not_mem_nil,or_false] at hg
  rcases hg with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp

set_option maxRecDepth 12000 in
theorem signed_spec : allowed signedWitness ∧ signedWitness.size = 15 ∧
    PEqualNP.NotBracket.notCount signedWitness = 1 := by
  refine ⟨⟨signed_fan, ?_, ?_, ?_⟩, by decide, by decide⟩
  · unfold NestedCover.ReadsBack NestedCover.gateAt
    decide +kernel
  · decide
  · decide +kernel

theorem interval : ∃ s : ℕ, 13 ≤ s ∧ s ≤ 15 ∧
    (∃ C, allowed C ∧ C.size = s) ∧ (∀ C, allowed C → s ≤ C.size) := by
  classical
  let P (s : ℕ) := ∃ C, allowed C ∧ C.size = s
  have upper : P 15 := ⟨signedWitness,signed_spec.1,signed_spec.2.1⟩
  have existsP : ∃ s, P s := ⟨15,upper⟩
  obtain ⟨C,hC,sz⟩ := Nat.find_spec existsP
  refine ⟨Nat.find existsP, ?_, Nat.find_min' existsP upper, ⟨C,hC,sz⟩,?_⟩
  · rw [← sz]
    exact lower C hC.1 hC.2.2.2
  · intro D hD
    exact Nat.find_min' existsP ⟨D,hD,rfl⟩

end Table124742
