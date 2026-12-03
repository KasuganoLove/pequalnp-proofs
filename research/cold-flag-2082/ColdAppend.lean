import PEqualNP.Defs

namespace ColdAppend2082

open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity.NestedCover PEqualNP.TopForm

def extGate (C : Circuit) (u : Nat) : Gate := ⟨.and,[C.output,u]⟩
def absorb (n : Nat) (C : Circuit) (u : Nat) : Circuit :=
  ⟨C.gates ++ [extGate C u], n + C.gates.length⟩

theorem size_eq (C : Circuit) (u n) : (absorb n C u).size = C.size + 1 := by
  simp [Circuit.size,absorb]

theorem wires_eq (C : Circuit) (u n) (x : List Bool) : (absorb n C u).wires x =
    (C.wires x) ++ [(C.wires x).getD C.output false && (C.wires x).getD u false] := by
  simp [absorb,Circuit.wires,extGate,List.foldl_append,GateOp.eval]

private theorem count_aux (gs : List Gate) (ws : List Bool) :
    (gs.foldl (fun w g => w ++ [g.op.eval (g.inputs.map fun i => w.getD i false)]) ws).length =
      ws.length + gs.length := by
  induction gs generalizing ws with
  | nil => simp
  | cons g gs ih => simp only [List.foldl_cons,ih,List.length_append,List.length_cons,List.length_nil]; omega

theorem count (C : Circuit) (x : List Bool) : (C.wires x).length = x.length + C.gates.length := count_aux .. 

theorem earlier (C : Circuit) (u n) (x : List Bool) (hx : x.length = n) (i) (hi : i < n+C.gates.length) :
    ((absorb n C u).wires x).getD i false = (C.wires x).getD i false := by
  rw [wires_eq]
  simp only [List.getD_eq_getElem?_getD,List.getElem?_append_left (show i < (C.wires x).length by simpa [count,hx] using hi)]

theorem eval_eq (C : Circuit) (u n) (x : List Bool) (hx : x.length = n) :
    (absorb n C u).eval x = (C.eval x && (C.wires x).getD u false) := by
  unfold Circuit.eval
  rw [wires_eq]
  change ((C.wires x) ++ [_]).getD (n + C.gates.length) false = _
  rw [← hx,← count]
  simp [List.getD_eq_getElem?_getD]

theorem eval_absorb (C : Circuit) (u n) (x : List Bool) (hx : x.length = n)
    (hs : C.eval x = true → (C.wires x).getD u false = true) : (absorb n C u).eval x = C.eval x := by
  rw [eval_eq _ _ _ _ hx]
  cases h : C.eval x with
  | false => rfl
  | true => rw [hs h]; rfl

theorem gate_last (C : Circuit) (u n) :
    (absorb n C u).gates[C.gates.length]? = some (extGate C u) := List.getElem?_concat_length

theorem ao2 {C : Circuit} {u n} (ao : IsAO2 n C) (h : C.output < n + C.gates.length)
    (hu : u < C.output) : IsAO2 n (absorb n C u) := by
  rcases ao with ⟨ops,back,arity⟩
  refine ⟨?_,?_,?_⟩
  · intro g hg
    rcases List.mem_append.mp hg with ho | he
    · exact ops g ho
    · have : g = extGate C u := List.mem_singleton.mp he
      subst g; exact Or.inl rfl
  · intro j hj i him
    change j < (C.gates ++ [extGate C u]).length at hj
    by_cases lt : j < C.gates.length
    · apply back j lt i
      simpa only [gateAt,absorb,List.getD_eq_getElem?_getD,List.getElem?_append_left lt] using him
    · have eqn : j = C.gates.length := by simp at hj; omega
      subst j
      have gm : gateAt (absorb n C u) C.gates.length = extGate C u := by
        simp only [gateAt,List.getD_eq_getElem?_getD,gate_last,Option.getD_some]
      rw [gm] at him
      simp only [extGate,List.mem_cons,List.not_mem_nil,or_false] at him
      rcases him with rfl|rfl <;> omega
  · intro g hg
    rcases List.mem_append.mp hg with ho | he
    · exact arity g ho
    · have : g = extGate C u := List.mem_singleton.mp he
      subst g; rfl

theorem nodup {C : Circuit} {u n} (nd : ∀ g ∈ C.gates, g.inputs.Nodup) (hu : u < C.output) :
    ∀ g ∈ (absorb n C u).gates, g.inputs.Nodup := by
  intro g hg
  rcases List.mem_append.mp hg with ho | he
  · exact nd g ho
  · have : g = extGate C u := List.mem_singleton.mp he
    subst g; simp [extGate, Nat.ne_of_gt hu]

end ColdAppend2082
