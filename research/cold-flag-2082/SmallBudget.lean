import FlagTransport
import ColdAppend

namespace SmallBudget2082

open PEqualNP.CircuitLowerBounds PEqualNP.TopForm
open ColdFlag2082 FlagTransport2082 PlaneRelabel2071

private def orGate (C : Circuit) (z : ℕ) : Gate := ⟨.or,[C.output,z]⟩
private def padOr (C : Circuit) (z : ℕ) : Circuit := ⟨C.gates ++ [orGate C z],26+C.gates.length⟩

private theorem orWires (C : Circuit) (z : ℕ) (x : List Bool) : (padOr C z).wires x =
    (C.wires x) ++ [(C.eval x || (C.wires x).getD z false)] := by
  simp [padOr,orGate,Circuit.eval,Circuit.wires,GateOp.eval,List.foldl_append]

private theorem orEarlier (C : Circuit) (z i : ℕ) (x : List Bool) (hx : x.length=26)
    (hi : i<26+C.gates.length) : ((padOr C z).wires x).getD i false = (C.wires x).getD i false := by
  rw [orWires]
  simp only [List.getD_eq_getElem?_getD,List.getElem?_append_left (show i<(C.wires x).length by
    simpa only [ColdAppend2082.count,hx] using hi)]

private theorem orEval (C : Circuit) (z : ℕ) (x : List Bool) (hx : x.length=26) :
    (padOr C z).eval x = (C.eval x || (C.wires x).getD z false) := by
  change ((padOr C z).wires x).getD (26+C.gates.length) false = _
  rw [orWires,←hx,← ColdAppend2082.count]
  simp [List.getD_eq_getElem?_getD]

private theorem orValid {C : Circuit} {z : ℕ} (valid : Valid 26 C)
    (bd : C.output<26+C.gates.length) (low : z<26) (ne : C.output≠z) : Valid 26 (padOr C z) := by
  intro j g hj
  by_cases old : j < C.gates.length
  · apply valid j g
    simpa only [padOr,List.getElem?_append_left old] using hj
  · obtain ⟨len,_⟩ := List.getElem?_eq_some_iff.mp hj
    change j < (C.gates++[orGate C z]).length at len
    simp only [List.length_append,List.length_singleton] at len
    obtain rfl : j = C.gates.length := by omega
    have same : (orGate C z) = g := by
      simpa only [padOr,List.getElem?_concat_length,Option.some.injEq] using hj
    rw [←same]
    exact ⟨Or.inr rfl,C.output,z,rfl,ne,bd,by omega⟩

private theorem single_bad (v : Fin 26) : single v ∉ target := by
  rintro ⟨p,l,_,hp,hl⟩
  have eqP : P p = v := of_decide_eq_true hp
  have eqL : L l = v := of_decide_eq_true hl
  have same := congrArg Fin.val (eqP.trans eqL.symm)
  change p.val=13+l.val at same
  omega

/-- Two fresh gates suffice regardless of the old output operation. All earlier gates and
    their sharing are kept. An unused out-of-range output cannot represent the incidence function. -/
theorem any_at_most_62 (C : Circuit) (sz : C.size≤62) (ao : IsAO2 26 C)
    (nd : ∀ g ∈ C.gates, g.inputs.Nodup)
    (ev : ∀ x : Mask, C.eval (List.ofFn x) = true ↔ x ∈ target) : Posted := by
  let x0 := pair (P 0) (L 0)
  have positive : x0 ∈ target := ⟨0,0,Or.inl rfl,by simp [x0,pair],by simp [x0,pair]⟩
  have bd : C.output < 26+C.gates.length := by
    by_contra! outside
    have hit := (ev x0).mpr positive
    have late := val_outside C x0 C.output outside
    exact Bool.noConfusion (late.symm.trans hit)
  let z : ℕ := if C.output=1 then 2 else 1
  have hz : z<26 ∧ C.output≠z ∧ z≠0 ∧ z≠13 := by dsimp [z]; split <;> omega
  let O := padOr C z
  let D := ColdAppend2082.absorb 26 O C.output
  have hO := orValid (valid_of_AO ao nd) bd hz.1 hz.2.1
  obtain ⟨oAO,oND⟩ := valid_toTopForm _ _ hO
  have lo : C.output < O.output := bd
  have hi : O.output < 26+O.gates.length := by simp [O,padOr]
  have dAO := ColdAppend2082.ao2 oAO hi lo
  have dND := ColdAppend2082.nodup (n:=26) oND lo
  have budget : D.size ≤ 64 := by
    have diff : O.size = C.size + 1 := by simp [O,padOr,Circuit.size]
    rw [show D.size = O.size + 1 from ColdAppend2082.size_eq ..,diff]
    omega
  have old (x : Mask) : (O.wires (List.ofFn x)).getD C.output false = C.eval (List.ofFn x) :=
    orEarlier C z C.output _ (by simp) bd
  have right (x : Mask) : D.eval (List.ofFn x) = true ↔ x ∈ target := by
    change (ColdAppend2082.absorb 26 O C.output).eval _ = true ↔ _
    rw [ColdAppend2082.eval_eq _ _ _ _ (by simp),old,show O.eval (List.ofFn x)=_ from orEval C z _ (by simp)]
    rw [(by decide : ∀ a b : Bool, ((a || b) && a) = a)]
    exact ev x
  have cold (v : Fin 26) (ne : z≠v.val) :
      ∀ i ∈ [O.output,C.output], (D.wires (List.ofFn (single v))).getD i false = false := by
    let x := List.ofFn (single v)
    have no : C.eval x = false := Bool.eq_false_iff.mpr (fun h => single_bad v ((ev _).mp h))
    have zz : (C.wires x).getD z false = false := by
      change val C (single v) z = false
      rw [val_input _ _ _ hz.1]
      simpa only [single,Fin.ext_iff,decide_eq_false_iff_not] using ne
    have noO : O.eval x = false := by rw [show O.eval x=_ from orEval C z x (by simp [x]),no,zz]; rfl
    intro i mem
    simp only [List.mem_cons,List.not_mem_nil,or_false] at mem
    rcases mem with rfl | rfl
    · exact (ColdAppend2082.earlier O C.output 26 x (by simp [x]) _ hi).trans noO
    · exact (ColdAppend2082.earlier O C.output 26 x (by simp [x]) _ (lo.trans hi)).trans ((old _).trans no)
  exact cold_terminal_to_posted D 0 0 budget dAO dND right (Or.inl rfl) O.gates.length O.output C.output
    rfl (ColdAppend2082.gate_last O C.output 26) (cold _ hz.2.2.1) (cold _ hz.2.2.2)

/-- A proof of L-meta-2082 would rule out every physical circuit of size at most 62. -/
theorem lower_if_negative (hn : ¬Posted) (C : Circuit) (ao : IsAO2 26 C)
    (nd : ∀ g ∈ C.gates, g.inputs.Nodup)
    (ev : ∀ x : Mask, C.eval (List.ofFn x) = true ↔ x ∈ target) : 63 ≤ C.size := by
  by_contra! short
  exact hn (any_at_most_62 C (by omega) ao nd ev)

end SmallBudget2082
