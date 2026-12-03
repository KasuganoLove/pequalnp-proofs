import Support349

namespace Table125349.Support

open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity PEqualNP.Represents
open PEqualNP.Outside.V_meta_124932__k14_aux.Restriction

/-- Three row indicators followed by four column indicators. The missing
fourth row is encoded by setting all three row indicators to false. -/
def sevenRoot (i : ℕ) (p : Cell) : Bool :=
  if i < 3 then decide (p.1.val = i) else decide (3 + p.2.val = i)
def sevenRoots := (List.range 7).map sevenRoot

private def dormant (t : Fin 5) : Fin 12 :=
  if transpose t then Fin.natAdd 6 (cols t 3) else Fin.castAdd 6 (rows t 3)
private def thinned (t : Fin 5) (i : ℕ) (p : Cell) : Bool :=
  if i = (dormant t).val then false else raw t i p
private def thinPhysical (t : Fin 5) := (List.range 12).map (thinned t)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
/-- Any circuit of size at most thirteen would give an ordered circuit of
size at most ten for the seven-input, sixteen-sample table. -/
theorem seven_of_thirteen (C : Circuit) (fan : FanInTwo C) (rep : Represents graph C)
    (small : C.size ≤ 13) :
    ∃ D : Circuit, FanInTwo D ∧ NestedCover.ReadsBack 7 D ∧ D.size ≤ 10 ∧
      Computes sevenRoots target D := by
  classical
  obtain ⟨r,c,used⟩ := classify C rep
  have budget := supportBudget C fan rep r c used
  have ex := (by unfold exceptional; decide +kernel :
    ∀ r c, (charged r c).card ≤ 3 → exceptional r c) r c (by omega)
  let t := choice r c
  have absent : (dormant t).val ∉ support 12 C := by
    have no := (by unfold exceptional; decide +kernel : ∀ r c,
      exceptional r c → ¬inClass r c (dormant (choice r c))) r c ex
    exact fun hm => no ((used _).mp hm)
  have bits : ∀ k p, graph (rowMap k p) (colMap k p)=target p := by decide +kernel
  have original : ∀ k p, atRow (physical k) p=oneEach (rowMap k p) (colMap k p) := by decide +kernel
  have eqInput : ∀ k (i : Fin 12) p, i.val≠(dormant k).val →
    (atRow (thinPhysical k) p).getD i.val false = (atRow (physical k) p).getD i.val false := by decide +kernel
  have run : Computes (thinPhysical t) target C := by
    intro p
    have la : (atRow (thinPhysical t) p).length=12 := by simp [atRow,thinPhysical]
    have lb : (atRow (physical t) p).length=12 := by simp [atRow,physical]
    calc
      _ = C.eval (atRow (physical t) p) := by
        apply eval_compare Eq C 12 _ _ la lb (fun g _ => preserves_eq g)
        intro j hj
        by_cases lt : j<12
        · exact eqInput t ⟨j,lt⟩ p (fun e => absent (e ▸ hj))
        · rw [List.getD_eq_default _ _ (by omega), List.getD_eq_default _ _ (by omega)]
      _ = target p := by rw [original,rep,bits]
  have nc : ¬ Fixed target := by
    rintro ⟨v,h⟩
    exact (by decide : target (0,0) ≠ target (0,1)) ((h (0,0)).trans (h (0,1)).symm)
  have covered : ∀ k (i : Fin 12), (∀ p,thinned k i.val p=false) ∨
      ∃ j : Fin 7, ∀ p,thinned k i.val p=sevenRoot j.val p := by decide +kernel
  have avail : ∀ x∈thinPhysical t, Supplied sevenRoots.toFinset x := by
    intro x hx
    obtain ⟨i,hi,rfl⟩ := List.mem_map.mp hx
    obtain zero|⟨j,eq⟩ := covered t ⟨i,List.mem_range.mp hi⟩
    · exact Or.inl ⟨false,zero⟩
    · right
      rw [show thinned t i=sevenRoot j.val from funext eq]
      exact List.mem_toFinset.mpr (List.mem_map.mpr ⟨j.val,List.mem_range.mpr j.isLt,rfl⟩)
  obtain ⟨D,ok,back,loss,nots,repD⟩ := contract_output sevenRoots (thinPhysical t) C target fan run nc avail
  have hidden : ∀ k (i : Fin 12), i∈removed k → ∀ p,readCol (thinPhysical k) i.val p=false := by decide +kernel
  have included : charged r c ⊆ constWires (thinPhysical t) (support 12 C) := by
    intro i hi
    obtain ⟨j,hj,rfl⟩ := Finset.mem_image.mp hi
    obtain ⟨hj,hit⟩ := Finset.mem_filter.mp hj
    exact Finset.mem_filter.mpr ⟨(used _).mpr hit,⟨false,hidden t j hj⟩⟩
  have card : (charged r c).card ≤ mass (thinPhysical t) (support 12 C) := Finset.card_le_card included
  have three := (by decide +kernel : ∀ r c, 3 ≤ (charged r c).card) r c
  rw [show (thinPhysical t).length=12 by simp [thinPhysical]] at loss
  have := fee_tally C
  have := fee_tally D
  exact ⟨D,ok,by simpa [sevenRoots] using back,by omega,repD⟩

theorem lower14_of_seven (no : ¬ ∃ D : Circuit, FanInTwo D ∧ NestedCover.ReadsBack 7 D ∧
    D.size ≤ 10 ∧ Computes sevenRoots target D) (C : Circuit) (fan : FanInTwo C)
    (rep : Represents graph C) : 14 ≤ C.size := by
  by_contra! short
  exact no (seven_of_thirteen C fan rep (by omega))

end Table125349.Support
