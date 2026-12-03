import CircuitPadding
import PathGraph

namespace Padding8577
open PEqualNP.CircuitLowerBounds PEqualNP.TopForm PEqualNP.MetaComplexity.NestedCover PEqualNP.EdgeOwnership

private def attach (m : ℕ) (C : Circuit) (p0 p1 l0 l1 : ℕ) : Circuit :=
  let g1 := add m C .or l0 l1
  let g2 := add m g1 .and p0 g1.output
  let g3 := add m g2 .and p1 l1
  let g4 := add m g3 .or g2.output g3.output
  add m g4 .or C.output g4.output

private theorem size_add (m C o u v) : (add m C o u v).size=C.size+1 := by
  simp [add,Circuit.size]
private theorem out_add (m C o u v) : (add m C o u v).output=m+C.size := rfl

private theorem attach_ao (m C p0 p1 l0 l1) (ao : IsAO2 m C) (ok : C.output<m+C.size)
    (h0 : p0<m) (h1 : p1<m) (hl0 : l0<m) (hl1 : l1<m) : IsAO2 m (attach m C p0 p1 l0 l1) := by
  unfold attach
  repeat' apply add_ao
  all_goals first | exact ao | exact Or.inr rfl | exact Or.inl rfl | omega | (simp only [size_add,out_add]; omega)

private theorem attach_eval (m C p0 p1 l0 l1) (x : Fin m → Bool) (ok : C.output<m+C.size)
    (h0 : p0<m) (h1 : p1<m) (_hl0 : l0<m) (hl1 : l1<m) :
    (attach m C p0 p1 l0 l1).eval (List.ofFn x) =
      (C.eval (List.ofFn x) ||
         (((C.wires (List.ofFn x)).getD p0 false &&
             ((C.wires (List.ofFn x)).getD l0 false || (C.wires (List.ofFn x)).getD l1 false)) ||
           ((C.wires (List.ofFn x)).getD p1 false && (C.wires (List.ofFn x)).getD l1 false))) := by
  unfold attach Circuit.eval
  simp (disch := omega) only [out_add,size_add,add_wire,getD_snoc,List.length_append,List.length_cons,
    List.length_nil,bank_len,List.map_cons,List.map_nil,GateOp.eval,List.all_cons,
    List.all_nil,List.any_cons,List.any_nil,id_eq,Bool.and_true,Bool.or_false,
    ite_eq_left,ite_eq_right,ite_true]

private abbrev twice (n : ℕ) (C : Circuit) := embedC (n+1) (embedC n C)
def pathC (n : ℕ) (C : Circuit) := attach ((n+2)+(n+2)) (twice n C) 0 1 (n+2) (n+3)

@[simp] theorem path_size (n : ℕ) (C : Circuit) : (pathC n C).size=C.size+5 := by
  simp [pathC,attach,mapC,Circuit.size,add]

private theorem twice_valid {n : ℕ} {C : Circuit} (ok : C.output<n+n+C.size) :
    (twice n C).output < (n+2)+(n+2)+(twice n C).size := by
  simp only [mapC,Circuit.size,List.length_map] at *
  unfold src
  split <;> split <;> omega

theorem path_ao (n : ℕ) (C : Circuit) (ao : IsAO2 (n+n) C) (ok : C.output<n+n+C.size) :
    IsAO2 ((n+2)+(n+2)) (pathC n C) := by
  apply attach_ao _ _ _ _ _ _ (lift_ao (lift_ao ao)) (twice_valid ok) <;> simp only [N] <;> omega

theorem path_eval (n : ℕ) (C : Circuit) (x : Fin ((n+2)+(n+2)) → Bool) (ok : C.output<n+n+C.size) :
    (pathC n C).eval (List.ofFn x) = (C.eval (List.ofFn (restrictInput (restrictInput x))) ||
      ((x (Fin.castAdd (n+2) 0) && (x (Fin.natAdd (n+2) 0) || x (Fin.natAdd (n+2) (newer n)))) ||
        (x (Fin.castAdd (n+2) (newer n)) && x (Fin.natAdd (n+2) (newer n))))) := by
  rw [pathC,attach_eval _ _ _ _ _ _ _ (twice_valid ok) (by omega) (by omega) (by omega) (by omega)]
  have native : (twice n C).eval (List.ofFn x)=C.eval (List.ofFn (restrictInput (restrictInput x))) := by
    change ((twice n C).wires _).getD (src (n+1) (src n C.output)) false=_
    rw [lift_wires,lift_wires]; rfl
  rw [native]
  have pp (i : Fin (n+2)) := source_wire (twice n C) x (Fin.castAdd (n+2) i)
  have ll (i : Fin (n+2)) := source_wire (twice n C) x (Fin.natAdd (n+2) i)
  have hp0 := pp 0
  have hp1 := pp (newer n)
  have hl0 := ll 0
  have hl1 := ll (newer n)
  change ((twice n C).wires _).getD 0 false=_ at hp0
  change ((twice n C).wires _).getD 1 false=_ at hp1
  change ((twice n C).wires _).getD (n+2) false=_ at hl0
  change ((twice n C).wires _).getD (n+3) false=_ at hl1
  rw [hp0,hp1,hl0,hl1]
end Padding8577
