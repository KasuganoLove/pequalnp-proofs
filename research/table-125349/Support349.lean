import RegisteredRestriction349
import Registered5805

namespace Table125349.Support
open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity PEqualNP.Represents
open PEqualNP.Outside.V_meta_124932__k14_aux.Restriction
def graph (i j : Fin 6) := (7587890868 : ℕ).testBit (6*i.val+j.val)
def rowType : Fin 6 → ℕ := ![52,26,32,17,4,7]
def colType : Fin 6 → ℕ := ![40,34,49,2,11,5]
def rowMask : Fin 7 → ℕ := ![0,1,2,4,8,16,32]
def colMask : Fin 7 → ℕ := ![0,1,2,4,8,16,32]
abbrev inClass (r : Fin 7) (c : Fin 7) (i : Fin 12) : Prop :=
  if i.val<6 then (rowMask r).testBit i.val=false else (colMask c).testBit (i.val-6)=false
end Table125349.Support

namespace Table125349.Support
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
end Table125349.Support


namespace Table125349.Support
open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity PEqualNP.Represents
open PEqualNP.Outside.V_meta_124932__k14_aux.Restriction

abbrev Cell := Fin 4 × Fin 4
def rows : Fin 5 → Fin 4 → Fin 6 := ![![5, 1, 3, 4], ![0, 3, 5, 2], ![1, 5, 0, 3], ![0, 5, 1, 3], ![0, 1, 5, 2]]
def cols : Fin 5 → Fin 4 → Fin 6 := ![![2, 4, 0, 1], ![5, 0, 2, 4], ![4, 0, 2, 3], ![4, 0, 1, 5], ![5, 1, 2, 4]]
def transpose : Fin 5 → Bool := ![false,false,true,true,false]
def rowMap (t : Fin 5) (p : Cell) := rows t (if transpose t then p.2 else p.1)
def colMap (t : Fin 5) (p : Cell) := cols t (if transpose t then p.1 else p.2)
def target (p : Cell) := (5805 : ℕ).testBit (4*p.1.val+p.2.val)
def raw (t : Fin 5) (i : ℕ) (p : Cell) :=
  if i<6 then decide ((rowMap t p).val=i) else decide (6+(colMap t p).val=i)
def root (i : ℕ) (p : Cell) := if i<4 then decide (p.1.val=i) else decide (4+p.2.val=i)
def physical (t : Fin 5) := (List.range 12).map (raw t)
def roots := (List.range 8).map root

def removed : Fin 5 → Finset (Fin 12) := ![{0,2,9,11}, {1,4,7,9}, {2,4,7,11}, {2,4,8,9}, {3,4,6,9}]
def choice : Fin 7 → Fin 7 → Fin 5 := ![![0, 0, 0, 0, 2, 0, 1], ![1, 1, 3, 1, 2, 1, 1], ![0, 0, 0, 0, 2, 0, 3], ![1, 1, 4, 1, 1, 1, 1], ![0, 0, 0, 0, 2, 0, 1], ![0, 0, 0, 0, 0, 0, 0], ![0, 0, 0, 0, 2, 0, 1]]

def charged (r c : Fin 7) : Finset ℕ :=
  ((removed (choice r c)).filter fun i => inClass r c i).image Fin.val

def exceptional (r c : Fin 7) : Prop :=
  (r=3 ∧ c=4) ∨ (r=5 ∧ c=4) ∨ (r=5 ∧ c=6)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem supportBudget (C : Circuit) (fan : FanInTwo C) (rep : Represents graph C)
    (r c : Fin 7) (used : ∀ i : Fin 12, i.val∈support 12 C ↔ inClass r c i) :
    10+(charged r c).card ≤ C.size := by
  classical
  let t := choice r c
  have bits : ∀ k p,graph (rowMap k p) (colMap k p)=target p := by decide +kernel
  have input : ∀ k p,atRow (physical k) p=oneEach (rowMap k p) (colMap k p) := by decide +kernel
  have run : Computes (physical t) target C := by intro p; rw [input,rep,bits]
  have nc : ¬ Fixed target := by
    rintro ⟨v,h⟩
    have h₁ := h ((0,0) : Cell)
    have h₂ := h ((0,1) : Cell)
    exact (by decide : target (0,0) ≠ target (0,1)) (h₁.trans h₂.symm)
  have covered : ∀ k (i : Fin 12),(∀ p,raw k i.val p=false) ∨ ∃ j : Fin 8,∀ p,raw k i.val p=root j.val p := by decide +kernel
  have avail : ∀ x∈physical t,Supplied roots.toFinset x := by
    intro x hx
    obtain ⟨i,hi,rfl⟩ := List.mem_map.mp hx
    obtain zero|⟨j,eq⟩ := covered t ⟨i,List.mem_range.mp hi⟩
    · exact Or.inl ⟨false,zero⟩
    · right
      rw [show raw t i=root j.val from funext eq]
      exact List.mem_toFinset.mpr (List.mem_map.mpr ⟨j.val,List.mem_range.mpr j.isLt,rfl⟩)
  obtain ⟨D,dFan,_,loss,count,dRun⟩ := contract_output roots (physical t) C target fan run nc avail
  have mapped : ∀ p : Cell,atRow roots p=oneEach p.1 p.2 := by decide +kernel
  have dRep : Represents (fun i j : Fin 4 => (5805 : ℕ).testBit (4*i.val+j.val)) D :=
    fun i j => by simpa only [mapped,target] using dRun (i,j)
  have minD : 10 ≤ D.size := by
    by_contra! h
    exact PEqualNP.Outside.V_meta_123678__k11.MinorCert.limited ⟨D,dFan,by omega,dRep⟩
  have hidden : ∀ k (i : Fin 12),i ∈ removed k → ∀ p,readCol (physical k) i.val p=false := by decide +kernel
  have included : charged r c ⊆ constWires (physical t) (support 12 C) := by
    intro i hi
    obtain ⟨j,hj,rfl⟩ := Finset.mem_image.mp hi
    obtain ⟨hj,hit⟩ := Finset.mem_filter.mp hj
    exact Finset.mem_filter.mpr ⟨(used j).mpr hit,⟨false,hidden t j hj⟩⟩
  have card : (charged r c).card ≤ mass (physical t) (support 12 C) := Finset.card_le_card included
  rw [show (physical t).length=12 by simp [physical]] at loss
  have a := fee_tally D
  have b := fee_tally C
  omega

theorem lower (C : Circuit) (fan : FanInTwo C) (rep : Represents graph C) : 13 ≤ C.size := by
  obtain ⟨r,c,used⟩ := classify C rep
  have h := supportBudget C fan rep r c used
  have card := (by decide +kernel : ∀ r c,3 ≤ (charged r c).card) r c
  omega

theorem small_class (C : Circuit) (fan : FanInTwo C) (rep : Represents graph C) (small : C.size≤13) :
    (2 ∉ support 12 C ∧ 9 ∉ support 12 C) ∨
    (4 ∉ support 12 C ∧ 9 ∉ support 12 C) ∨
    (4 ∉ support 12 C ∧ 11 ∉ support 12 C) := by
  obtain ⟨r,c,used⟩ := classify C rep
  have h := supportBudget C fan rep r c used
  have ex := (by unfold exceptional; decide +kernel :
    ∀ r c, (charged r c).card ≤ 3 → exceptional r c) r c (by omega)
  rcases ex with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
  · left
    exact ⟨fun p => (by decide : ¬inClass 3 4 2) ((used 2).mp p),
      fun p => (by decide : ¬inClass 3 4 9) ((used 9).mp p)⟩
  · right; left
    exact ⟨fun p => (by decide : ¬inClass 5 4 4) ((used 4).mp p),
      fun p => (by decide : ¬inClass 5 4 9) ((used 9).mp p)⟩
  · right; right
    exact ⟨fun p => (by decide : ¬inClass 5 6 4) ((used 4).mp p),
      fun p => (by decide : ¬inClass 5 6 11) ((used 11).mp p)⟩

end Table125349.Support
