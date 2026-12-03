import Mathlib

namespace Plane10008

abbrev V := Fin 31
abbrev K := ZMod 2
abbrev Box := Finset V × Finset V

def incidence (i j : V) : Bool :=
  (([1141899472, 136315297, 272630594, 545261188, 1090522376, 33561105, 67122210, 134244420, 268488840, 536977680, 1073955360, 427073, 854146, 1708292, 3416584, 6833168, 13666336, 27332672, 54665344, 109330688, 218661376, 437322752, 874645504, 1749291008, 1351098369, 554713091, 1109426182, 71368717, 142737434, 285474868, 570949736] : List ℕ).getD i.val 0).testBit j.val

def noninc : Matrix V V K := fun i j => if incidence i j then 0 else 1

def leftFactor {k : ℕ} (R : Fin k → Box) : Matrix V (Fin k) K :=
  fun i t => if i ∈ (R t).1 then 1 else 0

def rightFactor {k : ℕ} (R : Fin k → Box) : Matrix (Fin k) V K :=
  fun t j => if j ∈ (R t).2 then 1 else 0

def multiplicity {k : ℕ} (R : Fin k → Box) (i j : V) : ℕ :=
  ∑ t : Fin k, if i ∈ (R t).1 ∧ j ∈ (R t).2 then 1 else 0

def overlapMatrix {k : ℕ} (R : Fin k → Box) : Matrix V V K :=
  noninc + leftFactor R * rightFactor R

theorem product_apply {k : ℕ} (R : Fin k → Box) (i j : V) :
    (leftFactor R * rightFactor R) i j = (multiplicity R i j : K) := by
  rw [Matrix.mul_apply, multiplicity, Nat.cast_sum]
  apply Finset.sum_congr rfl
  intro t _
  by_cases h : i ∈ (R t).1 <;> by_cases u : j ∈ (R t).2 <;> simp [leftFactor,rightFactor,h,u]

theorem overlap_support {k : ℕ} (R : Fin k → Box)
    (good : ∀ t i, i∈(R t).1 → ∀ j, j∈(R t).2 → incidence i j=false)
    (cover : ∀ i j, incidence i j=false → ∃ t, i∈(R t).1 ∧ j∈(R t).2)
    (i j : V) : overlapMatrix R i j ≠ 0 ↔ incidence i j=false ∧
      0 < multiplicity R i j ∧ Even (multiplicity R i j) := by
  rw [overlapMatrix,Matrix.add_apply,product_apply]
  cases h : incidence i j with
  | false =>
    obtain ⟨t,ht⟩ := cover i j h
    have one : 1 ≤ multiplicity R i j := by
      have sub := Finset.single_le_sum (s := (Finset.univ : Finset (Fin k)))
        (f := fun u => if i∈(R u).1 ∧ j∈(R u).2 then 1 else (0:ℕ))
        (fun u _ => Nat.zero_le _) (Finset.mem_univ t)
      simpa only [if_pos ht,multiplicity] using sub
    have fact : ∀ a : K, (1+a ≠ 0) ↔ a=0 := by decide
    simp only [noninc,h,Bool.false_eq_true,if_false,true_and,show 0 < multiplicity R i j by omega,true_and,fact,ZMod.natCast_eq_zero_iff,
      even_iff_two_dvd]
  | true =>
    have zero : multiplicity R i j=0 := by
      apply Finset.sum_eq_zero
      intro t _
      have no : ¬(i∈(R t).1 ∧ j∈(R t).2) := fun z => Bool.noConfusion (h.symm.trans (good t i z.1 j z.2))
      simp [no]
    simp [noninc,h,zero]

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
theorem gram : noninc * noninc.transpose = 1 := by
  have counts : ∀ p q : Fin 31,
      (Finset.univ.filter fun j : Fin 31 => incidence p j = false ∧ incidence q j = false).card =
        (if p=q then 25 else 20) := by decide +kernel
  ext i j
  rw [Matrix.mul_apply,Matrix.one_apply]
  calc
    _ = ∑ l : Fin 31, if incidence i l=false ∧ incidence j l=false then (1 : K) else 0 := by
      apply Finset.sum_congr rfl
      intro l _
      change (if incidence i l then (0:K) else 1)*(if incidence j l then 0 else 1) = _
      cases h : incidence i l <;> cases e : incidence j l <;> simp [h,e]
    _ = _ := by
      rw [Finset.sum_boole,counts]
      by_cases e : i=j <;> simp only [e,ite_true,ite_false] <;> decide

theorem noninc_rank : noninc.rank=31 := by
  have high := Matrix.rank_mul_le_left noninc noninc.transpose
  rw [gram,Matrix.rank_one,Fintype.card_fin] at high
  exact (noninc.rank_le_card_width.trans_eq (Fintype.card_fin _)).antisymm high

theorem rank_add_le (A B : Matrix V V K) : (A+B).rank ≤ A.rank+B.rank := by
  unfold Matrix.rank
  rw [Matrix.mulVecLin_add]
  have bound := Submodule.finrank_mono (LinearMap.range_add_le A.mulVecLin B.mulVecLin)
  have dims := Submodule.finrank_sup_add_finrank_inf_eq A.mulVecLin.range B.mulVecLin.range
  omega

theorem overlap_rank {k : ℕ} (R : Fin k → Box) : 31-k ≤ (overlapMatrix R).rank := by
  let W := leftFactor R * rightFactor R
  have equal : overlapMatrix R + W=noninc := by
    ext i j
    change (noninc i j+W i j)+W i j=noninc i j
    exact (by decide : ∀ a b : K, a+b+b=a) _ _
  have upper := rank_add_le (overlapMatrix R) W
  rw [equal,noninc_rank] at upper
  have cost : W.rank ≤ k :=
    (Matrix.rank_mul_le_left (leftFactor R) (rightFactor R)).trans
      ((leftFactor R).rank_le_card_width.trans_eq (Fintype.card_fin _))
  omega

theorem cover_obstruction (L : List Box)
    (good : ∀ r∈L, ∀ i∈r.1, ∀ j∈r.2, incidence i j=false)
    (cover : ∀ i j, incidence i j=false → ∃ r∈L, i∈r.1 ∧ j∈r.2) :
    (31-L.length ≤ (overlapMatrix L.get).rank) ∧
    (∀ i j, overlapMatrix L.get i j ≠ 0 ↔ incidence i j=false ∧
      0 < multiplicity L.get i j ∧ Even (multiplicity L.get i j)) := by
  refine ⟨overlap_rank _,overlap_support L.get ?_ ?_⟩
  · intro t
    exact good (L.get t) (List.get_mem L t)
  · intro i j h
    obtain ⟨r,hr,hi,hj⟩ := cover i j h
    obtain ⟨t,rfl⟩ := List.mem_iff_get.mp hr
    exact ⟨t,hi,hj⟩

theorem at_most_seventeen (L : List Box) (bound : L.length≤17) :
    14 ≤ (overlapMatrix L.get).rank := by have := overlap_rank L.get; omega

end Plane10008
