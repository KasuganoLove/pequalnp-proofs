import ColdFlag
import PlaneRelabel2071
import Trace2621

namespace FlagTransport2082

open PEqualNP.CircuitLowerBounds PEqualNP.TopForm
open PlaneRelabel2071
open ColdFlag2082

/-- Verbatim positive witness whose negation is the posted L-meta-2082. -/
def Posted : Prop := (have x1 : Fin (13 : ℕ) → Fin (13 : ℕ) → Prop := fun (x1 x2 : Fin (13 : ℕ)) => x1 = x2 ∨ x1 = x2 + (1 : Fin (13 : ℕ)) ∨ x1 = x2 + (3 : Fin (13 : ℕ)) ∨ x1 = x2 + (9 : Fin (13 : ℕ)); have x2 : (Fin (13 : ℕ) → Bool) → Fin (13 : ℕ) → Bool := fun (x2 : Fin (13 : ℕ) → Bool) (x3 : Fin (13 : ℕ)) => !(x2 x3 || x2 (x3 + (1 : Fin (13 : ℕ))) || x2 (x3 + (3 : Fin (13 : ℕ))) || x2 (x3 + (9 : Fin (13 : ℕ)))); ∃ (x3 : PEqualNP.CircuitLowerBounds.Circuit),   x3.size ≤ (64 : ℕ) ∧     PEqualNP.TopForm.IsAO2 (26 : ℕ) x3 ∧       (∀ x4 ∈ x3.gates, x4.inputs.Nodup) ∧         (∀ (x4 x5 : Fin (13 : ℕ)), x1 x4 x5 → x3.eval (List.ofFn fun (x7 : Fin ((13 : ℕ) + (13 : ℕ))) => Fin.addCases (fun (x8 : Fin (13 : ℕ)) => Decidable.decide (x8 = x4)) (fun (x8 : Fin (13 : ℕ)) => Decidable.decide (x8 = x5)) x7) = Bool.true) ∧           (∀ (x4 : Fin (13 : ℕ) → Bool), (∀ (x5 : Fin (13 : ℕ)), x4 x5 = Bool.false → ∃ (x7 : Fin (13 : ℕ)), x1 x5 x7 ∧ x2 x4 x7 = Bool.true) → x3.eval (List.ofFn fun (x6 : Fin ((13 : ℕ) + (13 : ℕ))) => Fin.addCases x4 (x2 x4) x6) = Bool.false) ∧             ∀ (x4 : Bool),               ∃ (x5 : ℕ → Bool),                 (∀ x6 < (26 : ℕ), x5 x6 = Decidable.decide (x6 = if x4 = Bool.true then (0 : ℕ) else (13 : ℕ))) ∧                   (∀ (x6 : ℕ) (x7 : PEqualNP.CircuitLowerBounds.Gate) (x8 x9 : ℕ),                       x3.gates[x6]? = Option.some x7 →                         x7.inputs = [x8, x9] →                           have x12 : List Bool := x3.wires (List.ofFn fun (x12 : Fin (26 : ℕ)) => Decidable.decide (↑x12 = if x4 = Bool.true then (13 : ℕ) else (0 : ℕ)));                           (x7.op = PEqualNP.CircuitLowerBounds.GateOp.and → x5 ((26 : ℕ) + x6) = (x12.getD x8 Bool.false && x5 x9 || x5 x8 && x12.getD x9 Bool.false)) ∧ (x7.op = PEqualNP.CircuitLowerBounds.GateOp.or → x5 ((26 : ℕ) + x6) = (x5 x8 || x5 x9))) ∧                     x5 x3.output = Bool.false)

theorem valid_of_AO {n : ℕ} {C : Circuit} (hao : IsAO2 n C) (distinct : ∀ g ∈ C.gates, g.inputs.Nodup) :
    Valid n C := by
  intro j g found
  have mem := List.mem_of_getElem? found
  obtain ⟨pos,_⟩ := List.getElem?_eq_some_iff.mp found
  have indexed : PEqualNP.MetaComplexity.NestedCover.gateAt C j = g := by
    change C.gates.getD j ⟨.or,[]⟩ = g
    rw [List.getD_eq_getElem?_getD,found]; rfl
  obtain ⟨a,b,ab⟩ := List.length_eq_two.mp (hao.2.2 g mem)
  have ne := distinct g mem
  rw [ab] at ne
  exact ⟨hao.1 g mem,a,b,ab,by simpa using ne, hao.2.1 j pos a (by simp [indexed,ab]),
    hao.2.1 j pos b (by simp [indexed,ab])⟩

theorem trace_exists (C : Circuit) (legal : IsAO2 26 C) (other repeated : ℕ) :
    ∃ d : ℕ → Bool, LinearTrace 26 C other repeated d :=
  PEqualNP.Outside.L_meta_2621 C legal repeated (C.wires (List.ofFn (oneInput 26 other)))

private theorem offsets (u t : V) : u-t ∈ Offsets ↔ incidence u t := by
  unfold incidence
  revert u t
  decide +kernel

private theorem computes_iff (C : Circuit) : Computes C ↔
    ∀ x : Mask, C.eval (List.ofFn x) = true ↔ x ∈ target := by
  unfold Computes target
  simp only [Set.mem_ofPred_eq,offsets,P,L]

/-- Both local traces vanish on the claimed flag. Relabel the flag to (0,0), preserving
    outputs on all ordinary masks and both derivative outputs, then meet the exact tests. -/
theorem arbitraryFlag_to_posted (C : Circuit) (p l : V) (sz : C.size ≤ 64)
    (ao : IsAO2 26 C) (nd : ∀ g ∈ C.gates, g.inputs.Nodup)
    (ev : ∀ x : Mask, C.eval (List.ofFn x) = true ↔ x ∈ target)
    (flag : incidence p l) (r s : ℕ → Bool)
    (hr : LinearTrace 26 C p.val (13+l.val) r) (hs : LinearTrace 26 C (13+l.val) p.val s)
    (zr : r C.output=false) (zs : s C.output=false) : Posted := by
  obtain ⟨D,_,budget,good,eqn,⟨r',rr,rv⟩,⟨s',ss,sv⟩⟩ := normalizeCircuit C p l r s sz
    (valid_of_AO ao nd) ((computes_iff C).mpr ev) ((offsets p l).mpr flag) hr hs
  obtain ⟨dAO,dDist⟩ := valid_toTopForm 26 _ good
  have exactEval := (computes_iff D).mp eqn
  unfold Posted
  dsimp only
  refine ⟨D,budget,dAO,dDist,?_,?_,?_⟩
  · intro i j hi
    apply (exactEval _).mpr
    exact ⟨i,j,hi,by simp only [P,Fin.addCases_left,decide_true], by simp only [L,Fin.addCases_right,decide_true]⟩
  · intro x _
    let z := fun j : Fin 13 => !(x j || x (j+1) || x (j+3) || x (j+9))
    change D.eval (List.ofFn (Fin.addCases x z)) = false
    apply Bool.eq_false_iff.mpr
    intro value
    obtain ⟨i,j,hij,xi,yj⟩ := (exactEval _).mp value
    change Fin.addCases x z (P i)=true at xi
    change Fin.addCases x z (L j)=true at yj
    simp only [P,Fin.addCases_left] at xi
    simp only [L,Fin.addCases_right] at yj
    rcases hij with h|h|h|h <;> subst i <;> simp [z,xi] at yj
  · intro b
    cases b with
    | false => exact ⟨r',rr.1,rr.2,rv.trans zr⟩
    | true => exact ⟨s',ss.1,ss.2,sv.trans zs⟩

private theorem cold_trace (C : Circuit) (other repeated : ℕ) (j a b : ℕ) (d : ℕ → Bool)
    (tr : LinearTrace 26 C other repeated d) (hout : C.output = 26+j)
    (gate : C.gates[j]? = some ⟨.and,[a,b]⟩)
    (cold : ∀ i ∈ [a,b], (C.wires (List.ofFn (oneInput 26 other))).getD i false = false) :
    d C.output = false := by
  have h := (tr.2 j _ a b gate rfl).1 rfl
  rw [hout,h]
  have ha := cold a (by simp)
  have hb := cold b (by simp)
  simp only [val,ha,hb,Bool.false_and,Bool.and_false,Bool.false_or]

/-- A cold-operand AND at any projective flag implies the exact positive witness for 2082. -/
theorem cold_terminal_to_posted (C : Circuit) (p l : V) (sz : C.size ≤ 64)
    (ao : IsAO2 26 C) (nd : ∀ g ∈ C.gates, g.inputs.Nodup)
    (ev : ∀ x : Mask, C.eval (List.ofFn x) = true ↔ x ∈ target)
    (flag : incidence p l) (j a b : ℕ) (hout : C.output=26+j)
    (gate : C.gates[j]? = some ⟨.and,[a,b]⟩)
    (coldP : ∀ i ∈ [a,b], (C.wires (List.ofFn (single (P p)))).getD i false = false)
    (coldL : ∀ i ∈ [a,b], (C.wires (List.ofFn (single (L l)))).getD i false = false) : Posted := by
  obtain ⟨r,hr⟩ := trace_exists C ao p.val (13+l.val)
  obtain ⟨s,hs⟩ := trace_exists C ao (13+l.val) p.val
  have singleEq (v : Fin 26) : oneInput 26 v.val = single v := by
    funext k; simp only [oneInput,single,Fin.val_inj]
  refine arbitraryFlag_to_posted C p l sz ao nd ev flag r s hr hs
    (cold_trace C _ _ j a b r hr hout gate ?_) (cold_trace C _ _ j a b s hs hout gate ?_)
  · rw [show oneInput 26 p.val = single (P p) from singleEq (P p)]
    exact coldP
  · rw [show oneInput 26 (13+l.val) = single (L l) from singleEq (L l)]
    exact coldL

end FlagTransport2082
