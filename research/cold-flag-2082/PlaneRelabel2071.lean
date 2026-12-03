import PEqualNP.Defs

open PEqualNP.CircuitLowerBounds
namespace PlaneRelabel2071

set_option maxRecDepth 4096
set_option maxHeartbeats 3000000

def gateStep {α : Type} (op : GateOp → List α → α) (dflt : α)
    (ws : List α) (g : Gate) : List α :=
  ws ++ [op g.op (g.inputs.map fun i => ws.getD i dflt)]

theorem gateStep_length {α : Type} (op : GateOp → List α → α) (dflt : α) (ws : List α) (g : Gate) :
    (gateStep op dflt ws g).length = ws.length + 1 := by
  simp [gateStep]

theorem prefix_value {α : Type} (op : GateOp → List α → α) (dflt : α) (gs : List Gate) (ws : List α) (i : ℕ) (hi : i < ws.length) :
    (gs.foldl (gateStep op dflt) ws).getD i dflt = ws.getD i dflt := by
  induction gs generalizing ws with
  | nil => rfl
  | cons g gs ih =>
    rw [List.foldl_cons, ih _ (by rw [gateStep_length]; omega)]
    simp only [gateStep, List.getD_eq_getElem?_getD, List.getElem?_append_left hi]

theorem wireCount {α : Type} (op : GateOp → List α → α) (dflt : α) (gs : List Gate) (ws : List α) :
    (gs.foldl (gateStep op dflt) ws).length = ws.length + gs.length := by
  induction gs generalizing ws with
  | nil => simp
  | cons g gs ih =>
    rw [List.foldl_cons, ih, gateStep_length, List.length_cons]
    omega

theorem indexed_value {α : Type} (op : GateOp → List α → α) (dflt : α) (gs : List Gate) (ws : List α) (j : ℕ) (g : Gate)
    (hj : gs[j]? = some g) (hback : ∀ i ∈ g.inputs, i < ws.length + j) :
    (gs.foldl (gateStep op dflt) ws).getD (ws.length + j) dflt =
      op g.op (g.inputs.map fun i => (gs.foldl (gateStep op dflt) ws).getD i dflt) := by
  induction gs generalizing ws j with
  | nil => simp at hj
  | cons g0 gs ih =>
    cases j with
    | zero =>
      simp only [List.getElem?_cons_zero, Option.some.injEq] at hj
      subst g0
      rw [Nat.add_zero, List.foldl_cons, prefix_value _ _ _ _ _ (by rw [gateStep_length]; omega)]
      have hstep : (gateStep op dflt ws g).getD ws.length dflt =
          op g.op (g.inputs.map fun i => ws.getD i dflt) := by
        simp only [gateStep, List.getD_eq_getElem?_getD]
        rw [List.getElem?_append_right (le_refl ws.length)]
        simp
      rw [hstep]
      congr 1
      apply List.map_congr_left
      intro i hi
      have hlt : i < ws.length := by simpa using hback i hi
      rw [prefix_value _ _ _ _ _ (by rw [gateStep_length]; omega)]
      simp only [gateStep, List.getD_eq_getElem?_getD, List.getElem?_append_left hlt]
    | succ j =>
      simp only [List.getElem?_cons_succ] at hj
      rw [List.foldl_cons]
      have hidx : ws.length + (j + 1) = (gateStep op dflt ws g0).length + j := by
        rw [gateStep_length]
        omega
      rw [hidx]
      exact ih (gateStep op dflt ws g0) j hj (by simpa only [hidx] using hback)

def Valid (n : ℕ) (C : Circuit) : Prop :=
  ∀ j g, C.gates[j]? = some g →
    (g.op = .and ∨ g.op = .or) ∧ ∃ a b : ℕ,
      g.inputs = [a,b] ∧ a ≠ b ∧ a < n + j ∧ b < n + j

def val {n : ℕ} (C : Circuit) (x : Fin n → Bool) (i : ℕ) : Bool :=
  (C.wires (List.ofFn x)).getD i false

theorem val_input {n : ℕ} (C : Circuit) (x : Fin n → Bool) (i : ℕ) (hi : i < n) :
    val C x i = x ⟨i,hi⟩ := by
  have hi' : i < (List.ofFn x).length := by simpa using hi
  change (C.gates.foldl (gateStep GateOp.eval false) (List.ofFn x)).getD i false = _
  rw [prefix_value _ _ _ _ _ hi', List.getD_eq_getElem _ _ hi', List.getElem_ofFn]

theorem val_outside {n : ℕ} (C : Circuit) (x : Fin n → Bool) (i : ℕ)
    (hi : n + C.gates.length ≤ i) : val C x i = false := by
  change (C.gates.foldl (gateStep GateOp.eval false) (List.ofFn x)).getD i false = false
  rw [List.getD_eq_getElem?_getD, List.getElem?_eq_none]
  · rfl
  · simpa only [wireCount, List.length_ofFn] using hi

theorem val_gate {n : ℕ} (C : Circuit) (x : Fin n → Bool) (j : ℕ) (g : Gate)
    (hj : C.gates[j]? = some g) (a b : ℕ) (hg : g.inputs = [a,b])
    (ha : a < n + j) (hb : b < n + j) :
    (g.op = .and → val C x (n + j) = (val C x a && val C x b)) ∧
    (g.op = .or → val C x (n + j) = (val C x a || val C x b)) := by
  have hback : ∀ i ∈ g.inputs, i < (List.ofFn x).length + j := by
    simp only [hg, List.length_ofFn, List.mem_cons, List.not_mem_nil, or_false]
    rintro i (rfl | rfl) <;> assumption
  have hv := indexed_value GateOp.eval false C.gates (List.ofFn x) j g hj hback
  simp only [List.length_ofFn, hg, List.map_cons, List.map_nil] at hv
  constructor
  · intro ho
    rw [ho] at hv
    change val C x (n+j) = (val C x a && (val C x b && true)) at hv
    simpa only [Bool.and_true] using hv
  · intro ho
    rw [ho] at hv
    change val C x (n+j) = (val C x a || (val C x b || false)) at hv
    simpa only [Bool.or_false] using hv

def oneInput (n z : ℕ) : Fin n → Bool :=
  fun i => decide (i.val = z)

def twoInputs (n p l : ℕ) : Fin n → Bool :=
  fun i => decide (i.val = p ∨ i.val = l)

def LinearTrace (n : ℕ) (C : Circuit) (other repeated : ℕ) (R : ℕ → Bool) : Prop :=
  (∀ i < n, R i = decide (i = repeated)) ∧
  ∀ (j : ℕ) (g : Gate) (a b : ℕ), C.gates[j]? = some g → g.inputs = [a,b] →
    (g.op = .and →
      R (n + j) =
        ((val C (oneInput n other) a && R b) || (R a && val C (oneInput n other) b))) ∧
    (g.op = .or → R (n + j) = (R a || R b))


theorem flagTransitive (p l : Fin 13)
    (h : p - l ∈ ({0, 1, 3, 9} : Finset (Fin 13))) :
    ∃ (α β : Equiv.Perm (Fin 13)),
      α p = 0 ∧ β l = 0 ∧
      ∀ u t, (α u - β t ∈ ({0, 1, 3, 9} : Finset (Fin 13))) ↔
        u - t ∈ ({0, 1, 3, 9} : Finset (Fin 13)) := by
  let offsets : Finset (Fin 13) := {0, 1, 3, 9}
  let P₁ : Fin 13 → Fin 13 := ![1, 0, 4, 3, 5, 6, 11, 8, 10, 9, 7, 12, 2]
  let L₁ : Fin 13 → Fin 13 := ![0, 4, 3, 2, 5, 10, 8, 7, 9, 6, 11, 12, 1]
  let P₃ : Fin 13 → Fin 13 := ![1, 3, 2, 0, 11, 12, 6, 7, 4, 9, 5, 8, 10]
  let L₃ : Fin 13 → Fin 13 := ![0, 2, 12, 10, 11, 3, 6, 4, 8, 9, 5, 7, 1]
  let P₉ : Fin 13 → Fin 13 := ![1, 3, 2, 9, 5, 6, 12, 8, 4, 0, 11, 7, 10]
  let L₉ : Fin 13 → Fin 13 := ![0, 2, 6, 9, 5, 3, 12, 8, 4, 10, 11, 7, 1]
  let e (f : Fin 13 → Fin 13) (hf : ∀ i j, f i = f j → i = j) : Equiv.Perm (Fin 13) :=
    Equiv.ofBijective f ⟨hf, Finite.injective_iff_surjective.mp hf⟩
  have h₁ : ∀ i j, P₁ i - L₁ j ∈ offsets ↔ i - j ∈ offsets := by decide
  have h₃ : ∀ i j, P₃ i - L₃ j ∈ offsets ↔ i - j ∈ offsets := by decide
  have h₉ : ∀ i j, P₉ i - L₉ j ∈ offsets ↔ i - j ∈ offsets := by decide
  have normalize : ∀ d ∈ offsets, ∃ (α β : Equiv.Perm (Fin 13)),
      α d = 0 ∧ β 0 = 0 ∧ ∀ u t, α u - β t ∈ offsets ↔ u - t ∈ offsets := by
    intro d hd
    change d ∈ ({0, 1, 3, 9} : Finset (Fin 13)) at hd
    simp only [Finset.mem_insert, Finset.mem_singleton] at hd
    rcases hd with rfl | rfl | rfl | rfl
    · exact ⟨Equiv.refl _, Equiv.refl _, rfl, rfl, fun _ _ => Iff.rfl⟩
    · exact ⟨e P₁ (by decide), e L₁ (by decide), rfl, rfl, h₁⟩
    · exact ⟨e P₃ (by decide), e L₃ (by decide), rfl, rfl, h₃⟩
    · exact ⟨e P₉ (by decide), e L₉ (by decide), rfl, rfl, h₉⟩
  obtain ⟨α, β, hp, hl, hpres⟩ := normalize (p-l) h
  refine ⟨(Equiv.subRight l).trans α, (Equiv.subRight l).trans β, hp, ?_, ?_⟩
  · change β (l - l) = 0
    simpa only [sub_self] using hl
  · intro u t
    change α (u-l) - β (t-l) ∈ offsets ↔ u - t ∈ offsets
    rw [hpres]
    rw [show (u-l) - (t-l) = u - t by abel]

abbrev Offsets : Finset (Fin 13) := {0, 1, 3, 9}
def Computes (C : Circuit) : Prop :=
  ∀ x : Fin 26 → Bool, C.eval (List.ofFn x) = true ↔
    ∃ u t : Fin 13, u - t ∈ Offsets ∧
      x (Fin.castAdd 13 u) = true ∧ x (Fin.natAdd 13 t) = true
theorem normalizeCircuit (C : Circuit) (p l : Fin 13) (R S : ℕ → Bool)
    (hmax : C.size ≤ 64) (hC : Valid 26 C) (hI : Computes C)
    (hpl : p - l ∈ Offsets)
    (hR : LinearTrace 26 C p.val (13 + l.val) R)
    (hS : LinearTrace 26 C (13 + l.val) p.val S) :
    ∃ D : Circuit, 63 ≤ D.size ∧ D.size ≤ 64 ∧ Valid 26 D ∧ Computes D ∧
      (∃ R', LinearTrace 26 D 0 13 R' ∧ R' D.output = R C.output) ∧
      (∃ S', LinearTrace 26 D 13 0 S' ∧ S' D.output = S C.output) := by
  obtain ⟨α, β, hα, hβ, hab⟩ := flagTransitive p l hpl
  let join : Fin 13 ⊕ Fin 13 ≃ Fin 26 := finSumFinEquiv
  let e : Equiv.Perm (Fin 26) := join.symm.trans ((Equiv.sumCongr α β).trans join)
  have heP (u : Fin 13) : e (Fin.castAdd 13 u) = Fin.castAdd 13 (α u) := by
    have hu : join (.inl u) = Fin.castAdd 13 u := finSumFinEquiv_apply_left u
    have hv : join (.inl (α u)) = Fin.castAdd 13 (α u) := finSumFinEquiv_apply_left (α u)
    rw [← hu, ← hv]
    simp [e]
  have heL (t : Fin 13) : e (Fin.natAdd 13 t) = Fin.natAdd 13 (β t) := by
    have ht : join (.inr t) = Fin.natAdd 13 t := finSumFinEquiv_apply_right t
    have hv : join (.inr (β t)) = Fin.natAdd 13 (β t) := finSumFinEquiv_apply_right (β t)
    rw [← ht, ← hv]
    simp [e]

  let relabel (f : Equiv.Perm (Fin 26)) (i : ℕ) : ℕ :=
    if hi : i < 26 then (f ⟨i, hi⟩).val else i
  let q := relabel e
  let r := relabel e.symm
  have label_input (f : Equiv.Perm (Fin 26)) (i : Fin 26) : relabel f i.val = (f i).val :=
    dite_eq_left i.isLt
  have label_gate (f : Equiv.Perm (Fin 26)) {i : ℕ} (hi : 26 ≤ i) : relabel f i = i :=
    dite_eq_right (Nat.not_lt.mpr hi)
  have label_lt (f : Equiv.Perm (Fin 26)) (i b : ℕ) (hb : 26 ≤ b) :
      relabel f i < b ↔ i < b := by
    by_cases hi : i < 26
    · rw [label_input f (⟨i,hi⟩ : Fin 26)]
      exact iff_of_true (lt_of_lt_of_le (f ⟨i,hi⟩).isLt hb) (lt_of_lt_of_le hi hb)
    · rw [label_gate f (Nat.le_of_not_gt hi)]
  have label_inverse (f : Equiv.Perm (Fin 26)) (i : ℕ) :
      relabel f.symm (relabel f i) = i := by
    by_cases hi : i < 26
    · rw [label_input f (⟨i,hi⟩ : Fin 26), label_input, f.symm_apply_apply]
    · have hi' := Nat.le_of_not_gt hi
      rw [label_gate f hi', label_gate f.symm hi']
  have hrq (i : ℕ) : r (q i) = i := label_inverse e i
  have hqr (i : ℕ) : q (r i) = i := label_inverse e.symm i
  have hqinj : Function.Injective q := (show Function.LeftInverse r q from hrq).injective

  let mapGate (g : Gate) : Gate := ⟨g.op, g.inputs.map q⟩
  let oldG := C.gates.map mapGate
  let pad : Gate := ⟨.and, [0,13]⟩
  let D : Circuit :=
    ⟨oldG ++ List.replicate (63 - C.gates.length) pad, q C.output⟩
  let n := 26 + C.gates.length
  have dlen : D.gates.length = C.gates.length + (63 - C.gates.length) := by
    simp [D, oldG]
  have read_mapped (j : ℕ) (g : Gate) (hg : C.gates[j]? = some g)
      (hj : j < C.gates.length) : D.gates[j]? = some (mapGate g) := by
    change (oldG ++ _)[j]? = _
    rw [List.getElem?_append_left (by simpa only [oldG, List.length_map] using hj)]
    simp only [oldG, List.getElem?_map, hg, Option.map_some]
  have read_pad (j : ℕ) (g : Gate) (hg : D.gates[j]? = some g)
      (hj : C.gates.length ≤ j) : g = pad := by
    change (oldG ++ _)[j]? = _ at hg
    rw [List.getElem?_append_right (by simpa only [oldG, List.length_map] using hj),
      List.getElem?_replicate] at hg
    split at hg
    · exact (Option.some.inj hg).symm
    · cases hg
  have hD : Valid 26 D := by
    intro j g hg
    by_cases hj : j < C.gates.length
    · let g₀ := C.gates[j]
      have hg₀ : C.gates[j]? = some g₀ := List.getElem?_eq_getElem hj
      have heq := Option.some.inj (hg.symm.trans (read_mapped j g₀ hg₀ hj))
      subst g
      obtain ⟨hop, a, b, hin, hne, ha, hb⟩ := hC j g₀ hg₀
      refine ⟨hop, q a, q b, ?_, fun h => hne (hqinj h), ?_, ?_⟩
      · simp only [mapGate, hin, List.map_cons, List.map_nil]
      · exact (label_lt e a _ (by omega)).mpr ha
      · exact (label_lt e b _ (by omega)).mpr hb
    · have heq := read_pad j g hg (by omega)
      subst g
      exact ⟨Or.inl rfl, 0, 13, rfl, by decide, by omega, by omega⟩

  have eval_at (x : Fin 26 → Bool) (i : ℕ) (hi : i < n) :
      val D x (q i) = val C (fun j => x (e j)) i := by
    induction i using Nat.strong_induction_on with
    | ind i ih =>
      by_cases hi₀ : i < 26
      · have hqi : q i < 26 := (label_lt e i 26 (le_refl _)).mpr hi₀
        rw [val_input D x _ hqi, val_input C _ _ hi₀]
        congr 1
        exact Fin.ext (label_input e (⟨i,hi₀⟩ : Fin 26))
      · let j := i - 26
        have heq : i = 26 + j := by dsimp [j]; omega
        have hj : j < C.gates.length := by dsimp [n] at hi; omega
        let g := C.gates[j]
        have hg : C.gates[j]? = some g := List.getElem?_eq_getElem hj
        obtain ⟨hop, a, b, hin, _, ha, hb⟩ := hC j g hg
        have ha' := (label_lt e a (26+j) (by omega)).mpr ha
        have hb' := (label_lt e b (26+j) (by omega)).mpr hb
        have hm : (mapGate g).inputs = [q a,q b] := by
          simp only [mapGate, hin, List.map_cons, List.map_nil]
        have h₀ := val_gate C (fun k => x (e k)) j g hg a b hin ha hb
        have h₁ := val_gate D x j (mapGate g) (read_mapped j g hg hj) (q a) (q b) hm ha' hb'
        clear hm
        rw [heq, show q (26 + j) = 26 + j from label_gate e (by omega)]
        have ea := ih a (by omega) (by omega)
        have eb := ih b (by omega) (by omega)
        rcases hop with h | h
        · rw [h₁.1 h, h₀.1 h, ea, eb]
        · rw [h₁.2 h, h₀.2 h, ea, eb]

  have hout : C.output < n := by
    have hrow : val C (fun _ : Fin 26 => true) C.output = true :=
      (hI _).mpr ⟨0, 0, by decide, rfl, rfl⟩
    by_contra! h
    exact Bool.noConfusion (hrow.symm.trans (val_outside C _ C.output h))
  have hDI : Computes D := by
    intro x
    change val D x (q C.output) = true ↔ _
    rw [eval_at x _ hout]
    change C.eval (List.ofFn fun j => x (e j)) = true ↔ _
    rw [hI (fun j => x (e j))]
    constructor
    · rintro ⟨u,t,hut,hu,ht⟩
      rw [heP] at hu
      rw [heL] at ht
      exact ⟨α u, β t, (hab u t).mpr hut, hu, ht⟩
    · rintro ⟨u,t,hut,hu,ht⟩
      refine ⟨α.symm u, β.symm t, (hab _ _).mp ?_, ?_, ?_⟩
      · simpa only [Equiv.apply_symm_apply] using hut
      · simpa only [heP, Equiv.apply_symm_apply] using hu
      · simpa only [heL, Equiv.apply_symm_apply] using ht

  have transportTrace (other repeated : Fin 26) (T : ℕ → Bool)
      (hT : LinearTrace 26 C other.val repeated.val T) :
      ∃ T', LinearTrace 26 D (e other).val (e repeated).val T' ∧
        T' D.output = T C.output := by
    let V := val D (oneInput 26 (e other).val)
    let T' (i : ℕ) :=
      if i < n then T (r i) else (V 0 && T (r 13)) || (T (r 0) && V 13)
    have at_old (i : ℕ) (hi : i < n) : T' (q i) = T i := by
      have hqi := (label_lt e i n (by dsimp [n]; omega)).mpr hi
      change (if q i < n then T (r (q i)) else _) = T i
      rw [ite_eq_left hqi, hrq]
    have at_input (i : ℕ) (hi : i < 26) : T' i = T (r i) := by
      have hin : i < n := by dsimp [n]; omega
      simp only [T', ite_eq_left hin]
    have pull : (fun i : Fin 26 => oneInput 26 (e other).val (e i)) = oneInput 26 other.val := by
      funext i
      simp only [oneInput, Fin.val_inj, Equiv.apply_eq_iff_eq]
    have val_at_old (i : ℕ) (hi : i < n) :
        V (q i) = val C (oneInput 26 other.val) i := by
      change val D (oneInput 26 (e other).val) (q i) = _
      rw [eval_at _ _ hi, pull]
    refine ⟨T', ⟨?_, ?_⟩, at_old _ hout⟩
    · intro i hi
      have hri := (label_lt e.symm i 26 (le_refl _)).mpr hi
      rw [at_input i hi, hT.1 _ hri]
      have hp : r i = repeated.val ↔ i = (e repeated).val := by
        have hlabel : q repeated.val = (e repeated).val := label_input e repeated
        constructor
        · intro h
          exact (hqr i).symm.trans ((congrArg q h).trans hlabel)
        · intro h
          rw [h.trans hlabel.symm, hrq]
      change decide (r i = repeated.val) = decide (i = (e repeated).val)
      simp only [hp]
    · intro j g a b hg hab'
      by_cases hj : j < C.gates.length
      · let g₀ := C.gates[j]
        have hg₀ : C.gates[j]? = some g₀ := List.getElem?_eq_getElem hj
        have heq := Option.some.inj (hg.symm.trans (read_mapped j g₀ hg₀ hj))
        subst g
        obtain ⟨_, a₀, b₀, h₀, _, ha₀, hb₀⟩ := hC j g₀ hg₀
        have hi : q a₀ = a ∧ q b₀ = b := by
          simpa only [mapGate, h₀, List.map_cons, List.map_nil, List.cons.injEq, and_true] using hab'
        obtain ⟨rfl,rfl⟩ := hi
        have hjn : 26+j < n := by dsimp [n]; omega
        have han : a₀ < n := by omega
        have hbn : b₀ < n := by omega
        have htj : T' (26+j) = T (26+j) := by
          simpa only [q, label_gate e (show 26 ≤ 26+j by omega)] using at_old (26+j) hjn
        change ((g₀.op = .and → T' (26+j) = (V (q a₀) && T' (q b₀) ||
          T' (q a₀) && V (q b₀))) ∧
          (g₀.op = .or → T' (26+j) = (T' (q a₀) || T' (q b₀))))
        rw [htj, at_old _ han, at_old _ hbn, val_at_old _ han, val_at_old _ hbn]
        exact hT.2 j g₀ a₀ b₀ hg₀ h₀
      · have heq := read_pad j g hg (by omega)
        subst g
        have hi : (0 : ℕ) = a ∧ (13 : ℕ) = b := by
          simpa only [pad, List.cons.injEq, and_true] using hab'
        obtain ⟨rfl,rfl⟩ := hi
        refine ⟨fun _ => ?_, by simp [pad]⟩
        have hjn : ¬(26+j) < n := by dsimp [n]; omega
        change T' (26+j) = (V 0 && T' 13 || T' 0 && V 13)
        rw [at_input 0 (by decide), at_input 13 (by decide)]
        simp only [T', ite_eq_right hjn]

  have pointNorm : e (Fin.castAdd 13 p) = Fin.castAdd 13 0 := by rw [heP, hα]
  have lineNorm : e (Fin.natAdd 13 l) = Fin.natAdd 13 (0 : Fin 13) := by rw [heL, hβ]
  have r' := transportTrace (Fin.castAdd 13 p) (Fin.natAdd 13 l) R hR
  have s' := transportTrace (Fin.natAdd 13 l) (Fin.castAdd 13 p) S hS
  rw [pointNorm, lineNorm] at r' s'
  change C.gates.length ≤ 64 at hmax
  refine ⟨D, ?_, ?_, hD, hDI, r', s'⟩
  · change 63 ≤ D.gates.length
    omega
  · change D.gates.length ≤ 64
    omega

noncomputable def linearOp (op : GateOp) (ins : List (Bool × Bool)) : Bool × Bool :=
  GateOp.rec (motive := fun _ => Bool × Bool)
    (ins.foldl (fun acc p =>
      (acc.1 && p.1, (acc.1 && p.2) || (acc.2 && p.1))) (true, false))
    (ins.any (·.1), ins.any (·.2)) (false,false) (fun _ => (false,false))
    (false,false) op

theorem lineSingle_eq_trace (n : ℕ) (C : Circuit) (hC : Valid n C) (other repeated : ℕ)
    (hne : other ≠ repeated) (R : ℕ → Bool) (hR : LinearTrace n C other repeated R)
    (hout : C.output < n + C.gates.length) :
    PEqualNP.ReadK.lineSingle C n (fun i => decide (i = repeated)) other repeated = R C.output := by
  let x := (List.range n).map fun i => i == other || i == repeated
  let start : List (Bool × Bool) :=
    (x.zipIdx).map fun bi => if decide (bi.2 = repeated) then (false,bi.1) else (bi.1,false)
  let W := C.gates.foldl (gateStep linearOp (false,false)) start
  let S := val C (oneInput n other)
  have hlen : start.length = n := by simp [start, x]
  have hparts : ∀ i < n + C.gates.length,
      (W.getD i (false,false)).1 = S i ∧ (W.getD i (false,false)).2 = R i := by
    intro i
    induction i using Nat.strong_induction_on with
    | ind i ih =>
      intro hi
      by_cases hin : i < n
      · have hi' : i < start.length := by rwa [hlen]
        have hx : i < x.length := by simpa [x] using hin
        have hx' : x[i] = (i == other || i == repeated) := by simp [x]
        have h0 : (W.getD i (false,false)) =
            (if decide (i = repeated) then (false,x[i]) else (x[i],false)) := by
          rw [show W.getD i (false,false) = start.getD i (false,false) from
            prefix_value linearOp _ C.gates start i hi', List.getD_eq_getElem _ _ hi']
          simp [start, List.getElem_zipIdx]
        have hS : S i = decide (i = other) := val_input C (oneInput n other) i hin
        rw [h0, hS, hR.1 i hin, hx']
        by_cases hr : i = repeated
        · simp [hr,Ne.symm hne]
        · by_cases ho : i = other <;> simp [hr,ho,hne]
      · let j := i - n
        have heq : i = n + j := by dsimp [j]; omega
        have hj : j < C.gates.length := by omega
        let g := C.gates[j]
        have hg : C.gates[j]? = some g := List.getElem?_eq_getElem hj
        obtain ⟨hop, a, b, hinp, _, ha, hb⟩ := hC j g hg
        have ha' := ih a (by omega) (by omega)
        have hb' := ih b (by omega) (by omega)
        have hback : ∀ k ∈ g.inputs, k < start.length + j := by
          simp only [hlen, hinp, List.mem_cons, List.not_mem_nil, or_false]
          rintro k (rfl | rfl) <;> assumption
        have hW := indexed_value linearOp (false,false) C.gates start j g hg hback
        change W.getD (start.length + j) (false,false) =
          linearOp g.op (g.inputs.map fun k => W.getD k (false,false)) at hW
        rw [hlen, ← heq, hinp, List.map_cons, List.map_cons, List.map_nil] at hW
        have ha'' : W.getD a (false,false) = (S a, R a) := Prod.ext ha'.1 ha'.2
        have hb'' : W.getD b (false,false) = (S b, R b) := Prod.ext hb'.1 hb'.2
        rw [ha'', hb''] at hW
        have hv := val_gate C (oneInput n other) j g hg a b hinp ha hb
        have hr := hR.2 j g a b hg hinp
        rw [← heq] at hv hr
        rcases hop with hop | hop
        · rw [hop] at hW
          rw [hW]
          exact ⟨by simpa [linearOp, S] using (hv.1 hop).symm, by
            simpa [linearOp, S] using (hr.1 hop).symm⟩
        · rw [hop] at hW
          rw [hW]
          exact ⟨by simpa [linearOp, S] using (hv.2 hop).symm, by
            simpa [linearOp, S] using (hr.2 hop).symm⟩
  have hfold : PEqualNP.ReadK.linearParts C (fun i => decide (i = repeated)) x = W := by
    change PEqualNP.ReadK.linearParts C (fun i => decide (i = repeated)) x =
      C.gates.foldl (gateStep linearOp (false,false)) start
    unfold PEqualNP.ReadK.linearParts gateStep start
    congr 1
    funext ws g
    cases g.op <;> rfl
  unfold PEqualNP.ReadK.lineSingle
  change ((PEqualNP.ReadK.linearParts C (fun i => decide (i = repeated)) x).getD
    C.output (false,false)).2 = R C.output
  rw [hfold]
  exact (hparts C.output hout).2

theorem valid_toTopForm (n : ℕ) (C : Circuit) (hC : Valid n C) :
    PEqualNP.TopForm.IsAO2 n C ∧ (∀ g ∈ C.gates, g.inputs.Nodup) := by
  refine ⟨⟨?_, ?_, ?_⟩, ?_⟩
  · intro g hg
    obtain ⟨j,hj,rfl⟩ := List.getElem_of_mem hg
    exact (hC j _ (List.getElem?_eq_getElem hj)).1
  · intro j hj a ha
    let g := C.gates[j]
    have hg : C.gates[j]? = some g := List.getElem?_eq_getElem hj
    obtain ⟨_, b, c, hinp, _, hb, hc⟩ := hC j g hg
    have hg' : PEqualNP.MetaComplexity.NestedCover.gateAt C j = g := by
      change C.gates.getD j ⟨GateOp.or, []⟩ = g
      simp only [List.getD_eq_getElem?_getD, hg, Option.getD_some]
    simp only [hg', hinp, List.mem_cons, List.not_mem_nil, or_false] at ha
    rcases ha with rfl | rfl <;> assumption
  · intro g hg
    obtain ⟨j,hj,rfl⟩ := List.getElem_of_mem hg
    obtain ⟨_, a, b, ha, _⟩ := hC j _ (List.getElem?_eq_getElem hj)
    simp [ha]
  · intro g hg
    obtain ⟨j,hj,rfl⟩ := List.getElem_of_mem hg
    obtain ⟨_, a, b, ha, hne, _⟩ := hC j _ (List.getElem?_eq_getElem hj)
    simp [ha, hne]

def Incidence (C : Circuit) : Prop :=
  ∀ x : Fin 26 → Bool, C.eval (List.ofFn x) = true ↔
    ∃ u t : Fin 13, (u = t ∨ u = t + 1 ∨ u = t + 3 ∨ u = t + 9) ∧
      x (Fin.castAdd 13 u) = true ∧ x (Fin.natAdd 13 t) = true

end PlaneRelabel2071
