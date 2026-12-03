import ColdAppend
import ColdPhysical
import FlagTransport

namespace ColdBridge2082
open PEqualNP.CircuitLowerBounds PEqualNP.TopForm
open ColdFlag2082 ColdPhysical2082 ColdAppend2082

/-- A 63-gate witness with an AND output would refute the posted nonexistence statement. -/
theorem witness_of_terminal_and (C : Circuit) (sz : C.size ≤ 63) (ao : IsAO2 26 C)
    (nd : ∀ g ∈ C.gates, g.inputs.Nodup) {j : Nat} (hj : j < C.gates.length)
    (hout : C.output = 26+j) (hand : C.gates[j].op = .and)
    (ev : ∀ x : Mask, C.eval (List.ofFn x) = true ↔ x ∈ target) : FlagTransport2082.Posted := by
  obtain ⟨t,u,_,hu,_,support,coldP,coldL⟩ := cold_input_of_output_and C ao hj hout hand ev
  let D := absorb 26 C u
  have htop : C.output < 26+C.gates.length := by omega
  have hD : D.size ≤ 64 := by dsimp [D]; rw [size_eq]; omega
  have hcorrect : ∀ x : Mask, D.eval (List.ofFn x) = true ↔ x ∈ target := by
    intro x
    rw [eval_absorb C u 26 _ (by simp) (support x)]
    exact ev x
  have cold (x : Mask) (cx : (C.wires (List.ofFn x)).getD u false = false) :
      ∀ w ∈ [C.output,u], (D.wires (List.ofFn x)).getD w false = false := by
    have raw : C.eval (List.ofFn x) = false := by
      cases h : C.eval (List.ofFn x) with
      | false => rfl
      | true =>
        have both := support x h
        change (C.wires (List.ofFn x)).getD u false = true at both
        rw [cx] at both
        contradiction
    intro w hw
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hw
    rcases hw with h | h <;> rw [h]
    · exact (earlier C u 26 _ (by simp) _ htop).trans raw
    · exact (earlier C u 26 _ (by simp) _ (lt_trans hu htop)).trans cx
  exact FlagTransport2082.cold_terminal_to_posted D t t hD (ao2 ao htop hu) (nodup nd hu)
    hcorrect (Or.inl rfl) C.gates.length C.output u rfl (gate_last C u 26) (cold _ coldP) (cold _ coldL)

theorem lower_if_posted (negative : ¬ FlagTransport2082.Posted) (C : Circuit) (ao : IsAO2 26 C)
    (nd : ∀ g ∈ C.gates, g.inputs.Nodup) {j : Nat} (hj : j < C.gates.length)
    (hout : C.output = 26+j) (hand : C.gates[j].op = .and)
    (ev : ∀ x : Mask, C.eval (List.ofFn x) = true ↔ x ∈ target) : 64 ≤ C.size := by
  by_contra h
  exact negative (witness_of_terminal_and C (by omega) ao nd hj hout hand ev)

end ColdBridge2082
