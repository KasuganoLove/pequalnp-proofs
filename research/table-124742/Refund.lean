import RegisteredRestriction349
import Registered5805

namespace Table124742
open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity PEqualNP.Represents
open PEqualNP.Outside.V_meta_124932__k14_aux.Restriction
def graph (i j : Fin 6) := (4106408566 : ℕ).testBit (6*i.val+j.val)
def rowType : Fin 6 → ℕ := ![54,9,45,48,52,3]
def colType : Fin 6 → ℕ := ![38,33,21,6,25,29]
def rowMask : Fin 7 → ℕ := ![0,1,2,4,8,16,32]
def colMask : Fin 7 → ℕ := ![0,1,2,4,8,16,32]
abbrev inClass (r : Fin 7) (c : Fin 7) (i : Fin 12) : Prop :=
  if i.val<6 then (rowMask r).testBit i.val=false else (colMask c).testBit (i.val-6)=false
end Table124742

namespace Table124742
open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity PEqualNP.Represents
open PEqualNP.Outside.V_meta_124932__k14_aux.Restriction
theorem readsEither (C : Circuit) (rep : Represents graph C) (a b : Fin 6 × Fin 6) (i j : ℕ)
    (diff : graph a.1 a.2 ≠ graph b.1 b.2)
    (equal : ∀ k : Fin 12, k.val≠i → k.val≠j →
      (oneEach a.1 a.2).getD k.val false=(oneEach b.1 b.2).getD k.val false) :
    i∈support 12 C ∨ j∈support 12 C := by
  classical
  by_contra! absent
  apply diff
  rw [←rep a.1 a.2,←rep b.1 b.2]
  have la : (oneEach a.1 a.2).length=12 := by simp [oneEach]
  have lb : (oneEach b.1 b.2).length=12 := by simp [oneEach]
  apply eval_compare Eq C 12 _ _ la lb (fun g _ => preserves_eq g)
  intro k hk
  by_cases lt : k<12
  · exact equal ⟨k,lt⟩ (fun e => absent.1 (e ▸ hk)) (fun e => absent.2 (e ▸ hk))
  · rw [List.getD_eq_default _ _ (by omega),List.getD_eq_default _ _ (by omega)]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem rowOptions : ∀ b : Fin 6 → Bool,(∀ i j,rowType i≠rowType j → b i=true ∨ b j=true) →
    ∃ r : Fin 7,∀ i,b i=true ↔ (rowMask r).testBit i.val=false := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem colOptions : ∀ b : Fin 6 → Bool,(∀ i j,colType i≠colType j → b i=true ∨ b j=true) →
    ∃ c : Fin 7,∀ i,b i=true ↔ (colMask c).testBit i.val=false := by decide +kernel

theorem classify (C : Circuit) (rep : Represents graph C) :
    ∃ (r : Fin 7) (c : Fin 7),∀ i : Fin 12,i.val∈support 12 C ↔ inClass r c i := by
  classical
  have dr : ∀ i j : Fin 6,rowType i≠rowType j → ∃ k : Fin 6,graph i k≠graph j k := by decide +kernel
  have dc : ∀ i j : Fin 6,colType i≠colType j → ∃ k : Fin 6,graph k i≠graph k j := by decide +kernel
  have er : ∀ i j c : Fin 6,∀ k : Fin 12,k.val≠i.val → k.val≠j.val →
      (oneEach i c).getD k.val false=(oneEach j c).getD k.val false := by decide +kernel
  have ec : ∀ i j r : Fin 6,∀ k : Fin 12,k.val≠6+i.val → k.val≠6+j.val →
      (oneEach r i).getD k.val false=(oneEach r j).getD k.val false := by decide +kernel
  obtain ⟨r,rows⟩:=rowOptions (fun i=>decide (i.val∈support 12 C)) (by
    intro i j ne;obtain ⟨k,d⟩:=dr i j ne
    simpa only [decide_eq_true_eq] using readsEither C rep (i,k) (j,k) i.val j.val d (er i j k))
  obtain ⟨c,cols⟩:=colOptions (fun i=>decide (6+i.val∈support 12 C)) (by
    intro i j ne;obtain ⟨k,d⟩:=dc i j ne
    simpa only [decide_eq_true_eq] using readsEither C rep (k,i) (k,j) (6+i.val) (6+j.val) d (ec i j k))
  refine ⟨r,c,?_⟩;intro i
  by_cases h:i.val<6
  · simpa only [inClass,ite_eq_left h,decide_eq_true_eq] using rows ⟨i.val,h⟩
  · let j : Fin 6:=⟨i.val-6,by have:=i.isLt;omega⟩
    have ix : 6+j.val=i.val:=by change 6+(i.val-6)=i.val;omega
    have test:=cols j
    simpa only [inClass,ite_eq_right h,decide_eq_true_eq,ix,j] using test
end Table124742


namespace Table124742
open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity PEqualNP.Represents
open PEqualNP.Outside.V_meta_124932__k14_aux.Restriction

abbrev Cell (d : ℕ) := Fin d × Fin d

def raw {d} (r c : Fin d → Fin 6) (w : ℕ) (p : Cell d) :=
  if w < 6 then decide ((r p.1).val = w) else decide (6 + (c p.2).val = w)

def physical {d} (r c : Fin d → Fin 6) := (List.range 12).map (raw r c)
def root (d w : ℕ) (p : Cell d) := if w < d then decide (p.1.val = w) else decide (d+p.2.val = w)
def roots (d : ℕ) := (List.range (d+d)).map (root d)
def charged (S : Finset (Fin 12)) (r c : Fin 7) := (S.filter (inClass r c)).image Fin.val

theorem refund {d : ℕ} (r c : Fin d → Fin 6) (A : Fin d → Fin d → Bool) (S : Finset (Fin 12))
    (input : ∀ p : Cell d, atRow (physical r c) p = oneEach (r p.1) (c p.2))
    (bits : ∀ p : Cell d, graph (r p.1) (c p.2) = A p.1 p.2)
    (rootBits : ∀ p : Cell d, atRow (roots d) p = oneEach p.1 p.2)
    (nonconst : ¬ Fixed (fun (p : Cell d) => A p.1 p.2))
    (supplied : ∀ i : Fin 12, (∀ p,raw r c i p = false) ∨ ∃ j : Fin (d+d), ∀ p,raw r c i p = root d j p)
    (hidden : ∀ i ∈ S, ∀ p, readCol (physical r c) i.val p = false)
    (C : Circuit) (fan : FanInTwo C) (rep : Represents graph C) (a b : Fin 7)
    (used : ∀ i : Fin 12, i.val ∈ support 12 C ↔ inClass a b i) :
    ∃ D : Circuit, FanInTwo D ∧ Represents A D ∧ D.size + (charged S a b).card ≤ C.size := by
  classical
  have run : Computes (physical r c) (fun (p : Cell d) => A p.1 p.2) C := by
    intro p; rw [input, rep, bits]
  have avail : ∀ x ∈ physical r c, Supplied (roots d).toFinset x := by
    intro x hx; obtain ⟨i, hi, rfl⟩ := List.mem_map.mp hx
    obtain zero | ⟨j, eq⟩ := supplied ⟨i,List.mem_range.mp hi⟩
    · exact Or.inl ⟨false,zero⟩
    · right; rw [show raw r c i = root d j.val from funext eq]
      exact List.mem_toFinset.mpr (List.mem_map.mpr ⟨_,List.mem_range.mpr j.isLt,rfl⟩)
  obtain ⟨D,dFan,_,loss,count,dRun⟩ := contract_output (roots d) (physical r c) C _ fan run nonconst avail
  have dRep : Represents A D := fun i j => by simpa only [rootBits] using dRun (i,j)
  have inc : charged S a b ⊆ constWires (physical r c) (support 12 C) := by
    intro i hi
    obtain ⟨j,hj,rfl⟩ := Finset.mem_image.mp hi
    obtain ⟨keep,hit⟩ := Finset.mem_filter.mp hj
    exact Finset.mem_filter.mpr ⟨(used j).mpr hit,⟨false,hidden j keep⟩⟩
  have massBound : (charged S a b).card ≤ mass (physical r c) (support 12 C) := Finset.card_le_card inc
  rw [show (physical r c).length=12 by simp [physical]] at loss
  have := fee_tally D
  have := fee_tally C
  exact ⟨D,dFan,dRep,by omega⟩

def rows4 : Fin 4 → Fin 6 := ![0,2,5,3]
def cols4 : Fin 4 → Fin 6 := ![4,0,1,2]
def goal4 (i j : Fin 4) := (5805 : ℕ).testBit (4*i.val+j.val)
def delete4 : Finset (Fin 12) := {1,4,9,11}
def rows5 : Fin 5 → Fin 6 := ![0,4,3,5,1]
def cols5 : Fin 5 → Fin 6 := ![2,3,1,0,5]
def goal5 (i j : Fin 5) := (22658506 : ℕ).testBit (5*i.val+j.val)
def delete5 : Finset (Fin 12) := {2,10}

/-- Complementing a projected circuit costs one gate. The projected circuit need not read
    all its inputs, and the former output can be a raw wire. -/
def flip {n : ℕ} (D : Circuit) : Circuit :=
  ⟨D.gates ++ [⟨.not,[D.output]⟩], n+D.size⟩

private theorem wires_len (D : Circuit) (x : List Bool) : (D.wires x).length = x.length + D.size := by
  obtain ⟨g,o⟩ := D
  unfold Circuit.wires Circuit.size
  induction g generalizing x with
  | nil => simp
  | cons gate tail ih => simp only [List.foldl_cons,List.length_cons]; rw [ih]; simp; omega

theorem flip_rep (D : Circuit) (fan : FanInTwo D) (h : Represents (fun i j => !(goal5 i j)) D) :
    FanInTwo (flip (n:=10) D) ∧ Represents goal5 (flip (n:=10) D) := by
  constructor
  · intro g hg
    rcases List.mem_append.mp hg with old | last
    · exact fan g old
    · obtain rfl := List.mem_singleton.mp last
      simp
  · intro i j
    let x := oneEach i j
    have sizeX : x.length = 10 := by simp [x,oneEach]
    have l := wires_len D x
    rw [sizeX] at l
    have v : (flip (n:=10) D).eval x = !(D.eval x) := by
      unfold Circuit.eval
      simp only [flip, Circuit.wires, List.foldl_append, List.foldl_cons, List.foldl_nil]
      change ((D.wires x) ++ [!((D.wires x).getD D.output false)]).getD (10+D.size) false = _
      rw [← l]
      simp [List.getD_eq_getElem?_getD, Circuit.wires]
    exact v.trans (by change (!(D.eval (oneEach i j))) = _; rw [h i j,Bool.not_not])

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem lower_from_minor (minor : ∀ D : Circuit, FanInTwo D → Represents goal5 D → 12 ≤ D.size)
    (C : Circuit) (fan : FanInTwo C) (rep : Represents graph C) : 13 ≤ C.size := by
  obtain ⟨a,b,used⟩ := classify C rep
  have non4 : ¬Fixed (fun p : Cell 4 => goal4 p.1 p.2) := by
    rintro ⟨v,h⟩; exact (by decide : goal4 0 0 ≠ goal4 0 1) ((h (0,0)).trans (h (0,1)).symm)
  have non5 : ¬Fixed (fun p : Cell 5 => !(goal5 p.1 p.2)) := by
    rintro ⟨v,h⟩; exact (by decide : (!(goal5 0 0)) ≠ (!(goal5 0 1))) ((h (0,0)).trans (h (0,1)).symm)
  obtain ⟨D,dfan,drep,dsize⟩ := refund rows4 cols4 goal4 delete4 (by decide +kernel) (by decide +kernel)
    (by decide +kernel) non4 (by decide +kernel) (by decide +kernel) C fan rep a b used
  have dmin : 10 ≤ D.size := by by_contra! h; exact PEqualNP.Outside.V_meta_123678__k11.MinorCert.limited ⟨D,dfan,by omega,drep⟩
  obtain ⟨F,ffan,frep,fsize⟩ := refund rows5 cols5 (fun i j => !(goal5 i j)) delete5 (by decide +kernel)
    (by decide +kernel) (by decide +kernel) non5 (by decide +kernel) (by decide +kernel) C fan rep a b used
  obtain ⟨nf,nr⟩ := flip_rep F ffan frep
  have fmin := minor _ nf nr
  rw [show (flip (n:=10) F).size = F.size+1 by simp [flip,Circuit.size]] at fmin
  have cases' := (by decide +kernel : ∀ a b, 3 ≤ (charged delete4 a b).card ∨ 2 ≤ (charged delete5 a b).card) a b
  rcases cases' with h | h <;> omega

end Table124742
