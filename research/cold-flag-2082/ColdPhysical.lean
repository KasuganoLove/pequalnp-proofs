import PEqualNP.Defs
import ColdFlag

namespace ColdPhysical2082

open PEqualNP.CircuitLowerBounds PEqualNP.TopForm PEqualNP.MetaComplexity
  PEqualNP.MetaComplexity.NestedCover PEqualNP.EdgeOwnership PEqualNP.BlindGate
open ColdFlag2082

-- The physical readback identities below are the checked L-meta-4295 prefix.
def evalGates (gs : List Gate) (w : List Bool) : List Bool :=
  gs.foldl (fun w g => w ++ [g.op.eval (g.inputs.map fun i => w.getD i false)]) w

lemma evalGates_length (gs : List Gate) (w : List Bool) :
    (evalGates gs w).length = w.length + gs.length := by
  induction gs generalizing w with
  | nil => simp [evalGates]
  | cons g gs ih =>
    simp only [evalGates, List.foldl_cons] at ih ⊢
    rw [ih]
    simp
    omega

lemma evalGates_append (gs1 gs2 : List Gate) (w : List Bool) :
    evalGates (gs1 ++ gs2) w = evalGates gs2 (evalGates gs1 w) := by
  simp [evalGates, List.foldl_append]

lemma evalGates_getD_lt (gs : List Gate) (w : List Bool) (k : ℕ) (hk : k < w.length) :
    (evalGates gs w).getD k false = w.getD k false := by
  induction gs generalizing w with
  | nil => rfl
  | cons g gs ih =>
    simp only [evalGates, List.foldl_cons] at ih ⊢
    have hk' : k < (w ++ [g.op.eval (g.inputs.map fun i => w.getD i false)]).length := by
      simp
      omega
    rw [ih _ hk']
    simp [List.getD_eq_getElem?_getD, List.getElem?_append_left hk]

lemma evalGates_getD_gate (gs : List Gate) (w : List Bool) (j : ℕ) (hj : j < gs.length) :
    (evalGates gs w).getD (w.length + j) false =
      (gs[j]).op.eval ((gs[j]).inputs.map fun i => (evalGates (gs.take j) w).getD i false) := by
  have hsplit : gs = gs.take j ++ [gs[j]] ++ gs.drop (j + 1) := by
    have h1 := List.take_append_drop j gs
    have h2 : gs.drop j = gs[j] :: gs.drop (j + 1) := List.drop_eq_getElem_cons hj
    rw [h2] at h1
    simp
  conv_lhs => rw [hsplit]
  rw [evalGates_append, evalGates_append]
  set w1 := evalGates (gs.take j) w
  have hw1 : w1.length = w.length + j := by
    rw [evalGates_length, List.length_take]
    omega
  have hlt : w.length + j < (evalGates [gs[j]] w1).length := by
    rw [evalGates_length, hw1]
    simp
  rw [evalGates_getD_lt _ _ _ hlt]
  simp only [evalGates, List.foldl_cons, List.foldl_nil]
  rw [← hw1]
  simp [List.getD_eq_getElem?_getD]

lemma gateAt_eq_getElem (C : Circuit) (j : ℕ) (hj : j < C.gates.length) :
    gateAt C j = C.gates[j] := by
  simp [gateAt, List.getD_eq_getElem?_getD, hj]

lemma wires_getD_gate (n : ℕ) (C : Circuit) (hRB : ReadsBack n C)
    (x : List Bool) (hx : x.length = n) (j : ℕ) (hj : j < C.gates.length) :
    (C.wires x).getD (n + j) false =
      (C.gates[j]).op.eval ((C.gates[j]).inputs.map fun i => (C.wires x).getD i false) := by
  change (evalGates C.gates x).getD (n + j) false = _
  have h1 := evalGates_getD_gate C.gates x j hj
  rw [hx] at h1
  rw [h1]
  congr 1
  apply List.map_congr_left
  intro i hi
  have hi_lt : i < n + j := by
    have := hRB j hj i
    rw [gateAt_eq_getElem C j hj] at this
    exact this hi
  have hlen : (evalGates (C.gates.take j) x).length = n + j := by
    rw [evalGates_length, hx, List.length_take]
    omega
  have hsplit : C.gates = C.gates.take j ++ C.gates.drop j := (List.take_append_drop j C.gates).symm
  symm
  change (evalGates C.gates x).getD i false = (evalGates (C.gates.take j) x).getD i false
  conv_lhs => rw [hsplit, evalGates_append]
  exact evalGates_getD_lt (C.gates.drop j) (evalGates (C.gates.take j) x) i (by omega)


-- Monotonicity of every wire, including out-of-range reads.
def zeroWireStep (w : List Bool) (g : Gate) : List Bool :=
  w ++ [g.op.eval (g.inputs.map fun i => w.getD i false)]

def zeroWireLE (a b : List Bool) : Prop :=
  ∀ i, a.getD i false = true → b.getD i false = true

lemma zeroGateMono (op : GateOp) (hop : op = GateOp.and ∨ op = GateOp.or) (l : List ℕ)
    (f f' : ℕ → Bool) (h : ∀ i, f i = true → f' i = true) :
    op.eval (l.map f) = true → op.eval (l.map f') = true := by
  rcases hop with rfl | rfl
  · simp only [GateOp.eval, List.all_eq_true, List.mem_map, id]
    intro H x hx
    obtain ⟨i, hi, rfl⟩ := hx
    exact h i (H (f i) ⟨i, hi, rfl⟩)
  · simp only [GateOp.eval, List.any_eq_true, List.mem_map, id]
    rintro ⟨x, ⟨i, hi, rfl⟩, hx⟩
    exact ⟨f' i, ⟨i, hi, rfl⟩, h i hx⟩

lemma zeroFoldMono (gs : List Gate) (hgs : ∀ g ∈ gs, g.op = GateOp.and ∨ g.op = GateOp.or) :
    ∀ a b : List Bool, a.length = b.length → zeroWireLE a b →
      zeroWireLE (gs.foldl zeroWireStep a) (gs.foldl zeroWireStep b) := by
  induction gs with
  | nil => intro a b _ h; exact h
  | cons g gs ih =>
    intro a b hl h
    rw [List.foldl_cons, List.foldl_cons]
    apply ih (fun g' hg' => hgs g' (List.mem_cons_of_mem _ hg'))
    · simp [zeroWireStep, hl]
    · intro i hi
      unfold zeroWireStep at hi ⊢
      by_cases hia : i < a.length
      · rw [List.getD_append _ _ _ _ hia] at hi
        rw [List.getD_append _ _ _ _ (by omega)]
        exact h i hi
      · rw [List.getD_append_right _ _ _ _ (by omega)] at hi
        rw [List.getD_append_right _ _ _ _ (by omega)]
        rw [← hl]
        by_cases he : i - a.length = 0
        · rw [he] at hi ⊢
          simp only [List.getD_cons_zero] at hi ⊢
          exact zeroGateMono g.op (hgs g List.mem_cons_self) _ _ _ (fun k => h k) hi
        · obtain ⟨m, hm⟩ : ∃ m, i - a.length = m + 1 := ⟨i - a.length - 1, by omega⟩
          rw [hm] at hi
          simp at hi

lemma zeroWiresMono (n : ℕ) (C : Circuit) (hC : Monotone2 C)
    (a b : Fin n → Bool) (h : ∀ i, a i = true → b i = true) :
    zeroWireLE (C.wires (List.ofFn a)) (C.wires (List.ofFn b)) := by
  apply zeroFoldMono C.gates (fun g hg => by simpa using (hC g hg).1)
  · simp
  · intro i hi
    by_cases hin : i < n
    · simpa [List.getD_eq_getElem?_getD, hin] using
        h ⟨i, hin⟩ (by simpa [List.getD_eq_getElem?_getD, hin] using hi)
    · rw [List.getD_eq_default _ _ (by simpa using Nat.le_of_not_gt hin)] at hi
      cases hi

def wireSet (C : Circuit) (w : ℕ) : Set Mask := {x | wireValue C 26 x w = true}

theorem wire_up (C : Circuit) (ao : IsAO2 26 C) (w : ℕ) : up (wireSet C w) := by
  intro x y hxy hx
  have mono : Monotone2 C := fun g hg => ⟨ao.1 g hg,(ao.2.2 g hg).le⟩
  exact zeroWiresMono 26 C mono x y hxy w hx

/-- A real AND has two earlier operand wires and computes their intersection
as sets of the original 26-variable inputs. -/
theorem and_parents (C : Circuit) (ao : IsAO2 26 C)
    {j : ℕ} (hj : j < C.gates.length) (hand : C.gates[j].op = .and) :
    ∃ u v : ℕ, C.gates[j].inputs = [u,v] ∧ u < 26+j ∧ v < 26+j ∧
      wireSet C (26+j) = wireSet C u ∩ wireSet C v := by
  obtain ⟨u,v,ports⟩ := List.length_eq_two.mp (ao.2.2 _ (List.getElem_mem hj))
  have ordered (a : ℕ) (ha : a ∈ [u,v]) : a < 26+j := by
    apply ao.2.1 j hj a
    rwa [gateAt_eq_getElem _ _ hj,ports]
  refine ⟨u,v,ports,ordered u (by simp),ordered v (by simp),?_⟩
  ext x
  change (C.wires (List.ofFn x)).getD (26+j) false = true ↔
    (C.wires (List.ofFn x)).getD u false = true ∧ (C.wires (List.ofFn x)).getD v false = true
  rw [wires_getD_gate 26 C ao.2.1 _ (by simp) j hj,hand,ports]
  simp [GateOp.eval]

theorem cold_input_of_output_and (C : Circuit) (ao : IsAO2 26 C)
    {j : ℕ} (hj : j < C.gates.length) (output : C.output = 26+j)
    (hand : C.gates[j].op = .and)
    (correct : ∀ x : Mask, C.eval (List.ofFn x) = true ↔ x ∈ target) :
    ∃ (t : V) (u : ℕ), (t=0 ∨ t=1) ∧ u < C.output ∧ u ∈ C.gates[j].inputs ∧
      (∀ x : Mask, C.eval (List.ofFn x) = true → wireValue C 26 x u = true) ∧
      wireValue C 26 (single (P t)) u = false ∧ wireValue C 26 (single (L t)) u = false := by
  obtain ⟨u,v,ports,hu,hv,eqn⟩ := and_parents C ao hj hand
  have eqout : wireSet C (26+j) = target := by
    ext x
    rw [← output]
    exact correct x
  have factorsEq : factors (wireSet C u) (wireSet C v) := eqn.symm.trans eqout
  obtain ⟨t, ht, dark⟩ := two_diagonal_flags _ _ (wire_up C ao u) (wire_up C ao v) factorsEq
  have val {x : Mask} (on : C.eval (List.ofFn x)=true) : x ∈ wireSet C u ∩ wireSet C v := by
    rw [←eqn, ←output]
    exact on
  rcases dark with ⟨hp,hl⟩ | ⟨hp,hl⟩
  · exact ⟨t,u,ht,output.symm ▸ hu,ports ▸ (by simp),fun _ d => (val d).1,
      Bool.eq_false_iff.mpr hp,Bool.eq_false_iff.mpr hl⟩
  · exact ⟨t,v,ht,output.symm ▸ hv,ports ▸ (by simp),fun _ d => (val d).2,
      Bool.eq_false_iff.mpr hp,Bool.eq_false_iff.mpr hl⟩

end ColdPhysical2082
