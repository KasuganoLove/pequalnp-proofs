import GraphPadding

namespace Padding8577
open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity PEqualNP.MetaComplexity.NestedCover
open PEqualNP.TopForm PEqualNP.EdgeOwnership

-- Adapted from L-meta-4676's gate-by-gate reindexing, with two extra input wires.
def stepW (w : List Bool) (g : Gate) : List Bool :=
  w ++ [g.op.eval (g.inputs.map fun i => w.getD i false)]

def mapG (ρ : ℕ → ℕ) (g : Gate) : Gate := ⟨g.op, g.inputs.map ρ⟩

def mapC (ρ : ℕ → ℕ) (C : Circuit) : Circuit := ⟨C.gates.map (mapG ρ), ρ C.output⟩

theorem getD_snoc (l : List Bool) (x : Bool) (i : ℕ) :
    (l ++ [x]).getD i false =
      if i < l.length then l.getD i false else if i = l.length then x else false := by
  split_ifs with h1 h2
  · rw [List.getD_eq_getElem _ _ (by simp; omega), List.getD_eq_getElem _ _ h1,
      List.getElem_append_left h1]
  · subst h2
    rw [List.getD_eq_getElem _ _ (by simp)]
    simp
  · rw [List.getD_eq_default _ _ (by simp; omega)]

theorem run (ρ : ℕ → ℕ) (N0 : ℕ)
    (hρ : ∀ k, N0 ≤ k → ∀ i, (ρ i < k+2 ↔ i < k) ∧ (ρ i = k+2 ↔ i = k)) (gs : List Gate) :
    ∀ a b : List Bool, N0 ≤ a.length → b.length = a.length+2 →
      (∀ i, b.getD (ρ i) false = a.getD i false) →
      ∀ i, ((gs.map (mapG ρ)).foldl stepW b).getD (ρ i) false =
        (gs.foldl stepW a).getD i false := by
  induction gs with
  | nil => intro a b _ _ h i; exact h i
  | cons g gs ih =>
    intro a b ha hlen h
    rw [List.map_cons, List.foldl_cons, List.foldl_cons]
    have hval : (mapG ρ g).op.eval ((mapG ρ g).inputs.map fun i => b.getD i false)
        = g.op.eval (g.inputs.map fun i => a.getD i false) := by
      simp only [mapG, List.map_map]
      congr 1
      apply List.map_congr_left
      intro j _
      exact h j
    apply ih
    · simp [stepW]; omega
    · simp [stepW]; omega
    · intro i
      simp only [stepW]
      rw [getD_snoc, getD_snoc, hval, hlen]
      obtain ⟨hA, hB⟩ := hρ a.length ha i
      by_cases h1 : i < a.length
      · rw [ite_eq_left (hA.2 h1), ite_eq_left h1]
        exact h i
      · rw [ite_eq_right (fun h' => h1 (hA.1 h')), ite_eq_right h1]
        by_cases h2 : i = a.length
        · rw [ite_eq_left (hB.2 h2), ite_eq_left h2]
        · rw [ite_eq_right (fun h' => h2 (hB.1 h')), ite_eq_right h2]

private theorem src_bounds (n : ℕ) {k : ℕ} (hk : n+n ≤ k) (i : ℕ) :
    (src n i<k+2 ↔ i<k) ∧ (src n i=k+2 ↔ i=k) := by
  unfold src; split <;> omega

abbrev embedC (n : ℕ) := mapC (src n)
abbrev N (n : ℕ) := (n+1)+(n+1)

private theorem prefix_len (gs : List Gate) (w : List Bool) :
    (gs.foldl stepW w).length = w.length+gs.length := by
  induction gs generalizing w with
  | nil => simp
  | cons g gs ih => rw [List.foldl_cons,ih]; simp [stepW]; omega

private theorem raw_unchanged (gs : List Gate) (w : List Bool) (i : ℕ) (hi : i<w.length) :
    (gs.foldl stepW w).getD i false=w.getD i false := by
  induction gs generalizing w with
  | nil => rfl
  | cons g gs ih =>
    rw [List.foldl_cons,ih _ (by simp [stepW]; omega)]
    exact List.getD_append _ _ _ _ hi

theorem source_wire (C : Circuit) (x : Fin m → Bool) (i : Fin m) :
    (C.wires (List.ofFn x)).getD i.val false = x i := by
  change (C.gates.foldl stepW _).getD i.val false=_
  rw [raw_unchanged _ _ _ (by simp)]
  simp only [List.getD_eq_getElem?_getD,List.getElem?_ofFn,i.isLt,dite_true,Option.getD_some]

theorem lift_wires (n : ℕ) (C : Circuit) (x : Fin (N n) → Bool) (w : ℕ) :
    ((embedC n C).wires (List.ofFn x)).getD (src n w) false =
      (C.wires (List.ofFn (restrictInput x))).getD w false := by
  apply run (src n) (n+n) (fun k hk => src_bounds n hk) C.gates
  · simp
  · simp [N]; omega
  · intro i
    by_cases hi : i < n+n
    · have hl : src n i < N n := by unfold src; split <;> (simp only [N] at *; omega)
      simp only [List.getD_eq_getElem?_getD, List.getElem?_ofFn,hi,hl,dite_true,Option.getD_some]
      rfl
    · have hl : N n ≤ src n i := by unfold src; split <;> (simp only [N] at *; omega)
      rw [List.getD_eq_default _ _ (by simpa only [List.length_ofFn] using hl),
          List.getD_eq_default _ _ (by simpa only [List.length_ofFn] using Nat.ge_of_not_lt hi)]

theorem lift_ao {n : ℕ} {C : Circuit} (ao : IsAO2 (n+n) C) : IsAO2 (N n) (embedC n C) := by
  rcases ao with ⟨ops,back,arity⟩
  refine ⟨?_,?_,?_⟩
  · intro g hg
    change g ∈ C.gates.map (mapG (src n)) at hg
    obtain ⟨old,hm,rfl⟩ := List.mem_map.mp hg
    exact ops old hm
  · intro j hj i hi
    have hj' : j<C.gates.length := by simpa [mapC] using hj
    have E : gateAt (embedC n C) j = mapG (src n) (gateAt C j) := by
      simp [gateAt,mapC,List.getD_eq_getElem?_getD,hj']
    rw [E] at hi
    obtain ⟨v,hv,rfl⟩ := List.mem_map.mp hi
    have := back j hj' v hv
    unfold src; split <;> (simp only [N] at *; omega)
  · intro g hg
    change g ∈ C.gates.map (mapG (src n)) at hg
    obtain ⟨old,hm,rfl⟩ := List.mem_map.mp hg
    simpa [mapG] using arity _ hm

def add (m : ℕ) (C : Circuit) (op : GateOp) (u v : ℕ) : Circuit :=
  ⟨C.gates++[⟨op,[u,v]⟩],m+C.size⟩

theorem add_ao {m : ℕ} {C : Circuit} (ao : IsAO2 m C) {op : GateOp}
    (hop : op=.and ∨ op=.or) {u v : ℕ} (hu : u<m+C.size) (hv : v<m+C.size) :
    IsAO2 m (add m C op u v) := by
  rcases ao with ⟨ops,back,arity⟩
  refine ⟨?_,?_,?_⟩
  · intro g hg
    rcases List.mem_append.mp hg with old|hg
    · exact ops _ old
    · obtain rfl := List.mem_singleton.mp hg; exact hop
  · intro j hj i hi
    by_cases old : j<C.gates.length
    · apply back j old
      simpa only [gateAt,add,List.getD_eq_getElem?_getD,List.getElem?_append_left old] using hi
    · have idx : j=C.gates.length := by change j<(C.gates++[_]).length at hj; simp at hj; omega
      subst j
      have e : gateAt (add m C op u v) C.gates.length=⟨op,[u,v]⟩ := by
        simp [gateAt,add,List.getD_eq_getElem?_getD]
      rw [e] at hi
      change i∈[u,v] at hi
      simp only [List.mem_cons,List.not_mem_nil,or_false] at hi
      rcases hi with rfl|rfl <;> assumption
  · intro g hg
    rcases List.mem_append.mp hg with old|hg
    · exact arity _ old
    · obtain rfl := List.mem_singleton.mp hg; rfl

theorem add_wire (m) (C : Circuit) (op u v) (x : Fin m → Bool) :
    (add m C op u v).wires (List.ofFn x)=C.wires (List.ofFn x)++
      [op.eval ([u,v].map fun j => (C.wires (List.ofFn x)).getD j false)] := by
  simp [add,Circuit.wires,List.foldl_append]

theorem bank_len (C : Circuit) (x : Fin m → Bool) : (C.wires (List.ofFn x)).length=m+C.size := by
  change (C.gates.foldl stepW _).length=_
  rw [prefix_len,List.length_ofFn]; rfl

theorem add_eval (m) (C : Circuit) (op u v) (x : Fin m → Bool) :
    (add m C op u v).eval (List.ofFn x)=
      op.eval ([u,v].map fun j => (C.wires (List.ofFn x)).getD j false) := by
  unfold Circuit.eval
  rw [add_wire]
  change (_ ++ [_]).getD (m+C.size) false=_
  rw [← bank_len C x]
  simp [List.getD_eq_getElem?_getD]

theorem add_keeps (m) (C : Circuit) (op u v i) (x : Fin m → Bool) (hi : i<m+C.size) :
    ((add m C op u v).wires (List.ofFn x)).getD i false=(C.wires (List.ofFn x)).getD i false := by
  rw [add_wire,List.getD_append _ _ _ _ (by rw [bank_len]; exact hi)]

private def newEdge (n : ℕ) (C : Circuit) := add (N n) (embedC n C) .and 0 (n+1)
def paddedC (n : ℕ) (C : Circuit) :=
  add (N n) (newEdge n C) .or (src n C.output) ((newEdge n C).output)

@[simp] theorem size_paddedC (n : ℕ) (C : Circuit) : (paddedC n C).size=C.size+2 := by
  simp [paddedC,newEdge,mapC,add,Circuit.size]

theorem ao_paddedC (n : ℕ) (C : Circuit) (ao : IsAO2 (n+n) C)
    (valid : C.output<n+n+C.size) : IsAO2 (N n) (paddedC n C) := by
  have sz : (embedC n C).size=C.size := by simp [mapC,Circuit.size]
  have sz' : (newEdge n C).size=C.size+1 := by simp [newEdge,mapC,add,Circuit.size]
  apply add_ao (add_ao (lift_ao ao) (Or.inl rfl) (by (simp only [N] at *; omega)) (by (simp only [N] at *; omega))) (Or.inr rfl)
  · change src n C.output<N n+(newEdge n C).size
    rw [sz']; unfold src; split <;> (simp only [N] at *; omega)
  · change N n+(embedC n C).size < N n+(newEdge n C).size
    (simp only [N] at *; omega)

theorem paddedC_eval (n : ℕ) (C : Circuit) (x : Fin (N n) → Bool) (valid : C.output<n+n+C.size) :
    (paddedC n C).eval (List.ofFn x) = (C.eval (List.ofFn (restrictInput x)) ||
      (x (Fin.castAdd (n+1) 0) && x (Fin.natAdd (n+1) 0))) := by
  have sz : (embedC n C).size=C.size := by simp [mapC,Circuit.size]
  have h : src n C.output < N n+(embedC n C).size := by rw [sz]; unfold src; split <;> (simp only [N] at *; omega)
  have pval := source_wire (embedC n C) x (Fin.castAdd (n+1) (0 : Fin (n+1)))
  have lval := source_wire (embedC n C) x (Fin.natAdd (n+1) (0 : Fin (n+1)))
  change ((embedC n C).wires (List.ofFn x)).getD 0 false=_ at pval
  change ((embedC n C).wires (List.ofFn x)).getD (n+1+0) false=_ at lval
  simp only [Nat.add_zero] at lval
  have e : (newEdge n C).eval (List.ofFn x)=_ := add_eval _ _ _ _ _ _
  have e' : (newEdge n C).eval (List.ofFn x)=
      (x (Fin.castAdd (n+1) 0) && x (Fin.natAdd (n+1) 0)) := by
    simp only [List.map_cons,List.map_nil,GateOp.eval,List.all_cons,List.all_nil,Bool.and_true,id_eq,pval,lval] at e
    exact e
  unfold paddedC
  rw [add_eval]
  simp only [List.map_cons,List.map_nil,GateOp.eval,List.any_cons,List.any_nil,Bool.or_false,id_eq]
  change (((newEdge n C).wires (List.ofFn x)).getD _ false || (newEdge n C).eval _) = _
  rw [e']
  have keep := add_keeps (N n) (embedC n C) .and 0 (n+1) (src n C.output) x h
  change ((newEdge n C).wires _).getD (src n C.output) false = _ at keep
  rw [keep,lift_wires]
  rfl

theorem output_valid_if_true (C : Circuit) (x : Fin m → Bool) (ht : C.eval (List.ofFn x)=true) :
    C.output<m+C.size := by
  by_contra! bad
  change (C.wires _).getD C.output false=true at ht
  rw [List.getD_eq_default _ _ (by rw [bank_len]; exact bad)] at ht
  contradiction

end Padding8577
