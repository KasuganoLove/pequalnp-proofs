import PendantLib

namespace Isolated8577
open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity
open PEqualNP.Outside.L_meta_10438.Path

/-- Add a gate at the beginning. Its output is the final physical input to the old circuit. -/
theorem pre_OR {n} (u v : Fin n) (h : (Fin (n+1) → Bool) → Bool) (s : Nat)
    (old : HasCircuitSize (n+1) h s) :
    HasCircuitSize n (fun x => h (Fin.snoc x (x u || x v))) (s+1) := by
  obtain ⟨C,fan,size,correct⟩ := old
  let g : Gate := ⟨.or,[u.val,v.val]⟩
  refine ⟨⟨g :: C.gates,C.output⟩,?_,?_,?_⟩
  · intro b hb
    rcases List.mem_cons.mp hb with rfl | hm
    · simp [g]
    · exact fan b hm
  · change (g::C.gates).length ≤ s+1
    simpa [Circuit.size] using Nat.succ_le_succ size
  · intro x
    have bank : List.ofFn (Fin.snoc x (x u || x v)) = List.ofFn x ++ [x u || x v] := by
      rw [List.ofFn_succ']
      simp
    have gateval : g.op.eval (g.inputs.map fun i => (List.ofFn x).getD i false) = (x u || x v) := by
      simp [g,GateOp.eval,List.getD_eq_getElem?_getD,u.isLt,v.isLt]
    have hc := correct (Fin.snoc x (x u || x v))
    rw [bank] at hc
    change (C.gates.foldl _ (List.ofFn x ++ [_])).getD C.output false = _
    rw [gateval]
    exact hc

def disjointEdge {n} (g : (Fin n → Bool) → Bool) (x : Fin (n+2) → Bool) : Bool :=
  g (fun i => x (Fin.castAdd 2 i)) || (x (Fin.natAdd n 0) && x (Fin.natAdd n 1))

/-- Removing an isolated edge refunds at least two gates even over the full fan-in-two basis.
    A single preliminary OR on the second endpoint turns it into a pendant path. -/
theorem refund {n s} (g : (Fin n → Bool) → Bool) (v : Fin n)
    (pos : ∃ x, g x = true) (off₁ : ∃ x, x v = true ∧ g x = false)
    (off₀ : ∃ x, x v = false ∧ g x = false) (h : HasCircuitSize (n+2) (disjointEdge g) s) :
    ∃ t, t+2 ≤ s ∧ HasCircuitSize n g t := by
  let y : Fin (n+2) := Fin.natAdd n 1
  let π (i : Fin (n+2)) : Fin ((n+2)+1) := if i=y then Fin.last _ else i.castSucc
  have ready := relabel_size π (disjointEdge g) s h
  have add := pre_OR (Fin.castAdd 2 v) y _ _ ready
  have same : (fun x : Fin (n+2) → Bool =>
      disjointEdge g (Fin.snoc x (x (Fin.castAdd 2 v) || x y) ∘ π)) =
      (fun x : Fin (n+2) → Bool => g (fun i => x (Fin.castAdd 2 i)) ||
        (x (Fin.natAdd n 0) && (x (Fin.castAdd 2 v) || x (Fin.natAdd n 1)))) := by
    funext x
    have core (i : Fin n) : Fin.castAdd 2 i ≠ y := by
      intro hz; have hh := congrArg Fin.val hz; simp [y] at hh; omega
    have zero : Fin.natAdd n (0 : Fin 2) ≠ y := by
      intro hz; have hh := congrArg Fin.val hz; simp [y] at hh
    have cp (i : Fin n) : π (Fin.castAdd 2 i) = (Fin.castAdd 2 i).castSucc := by simp [π,core]
    have c₀ : π (Fin.natAdd n (0 : Fin 2)) = (Fin.natAdd n (0 : Fin 2)).castSucc := by simp [π,zero]
    have c₁ : π (Fin.natAdd n (1 : Fin 2)) = Fin.last (n+2) := by simp [π,y]
    simp only [disjointEdge,Function.comp_apply,cp,c₀,c₁,Fin.snoc_castSucc,Fin.snoc_last,y]
  rw [same] at add
  obtain ⟨t,le,proof⟩ := pendant n (s+1) g v pos off₁ off₀ add
  exact ⟨t,by omega,proof⟩

end Isolated8577
