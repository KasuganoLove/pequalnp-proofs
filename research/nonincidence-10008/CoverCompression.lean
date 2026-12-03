import ParityMatching
import OverlapCompression

namespace Plane10008

def coverCompression {k : ℕ} (R : Fin k → Box) : Matrix (Fin k) (Fin k) K :=
  1 + rightFactor R * (noninc.transpose * leftFactor R)

private theorem matrixSub_add {a b : Type*} (M N : Matrix a b K) :
    M - N = M + N := by
  ext i j
  exact CharTwo.sub_eq_add _ _

private theorem swap_inverse {n : ℕ} (A B : Matrix (Fin n) (Fin n) K)
    (h : A * B = 1) : B * A = 1 :=
  mul_eq_one_comm.mp h

/-- The remainder above the basic lower bound is the rank of a matrix indexed
    by the rectangles of the proposed cover. -/
theorem exact_overlap_rank {k : ℕ} (R : Fin k → Box) :
    (overlapMatrix R).rank + k = (coverCompression R).rank + 31 := by
  have hg : noninc.transpose * noninc = 1 := swap_inverse noninc noninc.transpose gram
  have eqn := RectangleCover10008.invertible_reference noninc noninc.transpose
    gram hg (leftFactor R) (rightFactor R)
  simpa only [matrixSub_add, overlapMatrix, coverCompression] using eqn

/-- Each diagonal entry of the smaller product counts all cells of one
    rectangle, modulo two. -/
theorem compression_diagonal {k : ℕ} (R : Fin k → Box)
    (good : ∀ t i, i ∈ (R t).1 → ∀ j, j ∈ (R t).2 → incidence i j = false)
    (t : Fin k) :
    coverCompression R t t = 1 + ((R t).2.card : K) * ((R t).1.card : K) := by
  classical
  have sumR : (rightFactor R * (noninc.transpose * leftFactor R)) t t =
      ∑ j : V, if j ∈ (R t).2 then ((R t).1.card : K) else 0 := by
    rw [Matrix.mul_apply]
    apply Finset.sum_congr rfl
    intro j _
    rw [Matrix.mul_apply, Finset.mul_sum]
    by_cases hj : j ∈ (R t).2
    · rw [ite_eq_left hj]
      calc
        _ = ∑ i : V, if i ∈ (R t).1 then (1:K) else 0 := by
          apply Finset.sum_congr rfl
          intro i _
          by_cases hi : i ∈ (R t).1
          · simp [rightFactor,leftFactor,Matrix.transpose_apply,noninc,hj,hi,good t i hi j hj]
          · simp [rightFactor,leftFactor,hi]
        _ = _ := by simp
    · simp [rightFactor,hj]
  rw [coverCompression, Matrix.add_apply, Matrix.one_apply_eq, sumR]
  simp

/-- One even-area box already forces an additional independent row of the
    even-overlap matrix beyond the basic 17-box bound. -/
theorem even_area_seventeen (R : Fin 17 → Box)
    (good : ∀ t i, i ∈ (R t).1 → ∀ j, j ∈ (R t).2 → incidence i j = false)
    (t : Fin 17) (h : 2 ∣ (R t).1.card * (R t).2.card) :
    15 ≤ (overlapMatrix R).rank := by
  have area : (((R t).2.card * (R t).1.card : ℕ) : K) = 0 :=
    (ZMod.natCast_eq_zero_iff _ _).mpr (by rwa [Nat.mul_comm])
  have diag : coverCompression R t t = 1 := by
    rw [compression_diagonal R good t, ← Nat.cast_mul, area, add_zero]
  let ix : Fin 1 → Fin 17 := fun _ => t
  have cell : (coverCompression R).submatrix ix ix = 1 := by
    ext i j
    have e : i = j := Subsingleton.elim _ _
    subst j
    simpa only [Matrix.submatrix_apply, Matrix.one_apply_eq, ix] using diag
  have small := Matrix.rank_submatrix_le (coverCompression R) ix ix
  rw [cell, Matrix.rank_one, Fintype.card_fin] at small
  have exactRank := exact_overlap_rank R
  omega

/-- In a genuine cover the independent rows yield a matching on exactly
    those nonincident cells whose multiplicity is positive and even. -/
theorem even_area_matching (R : Fin 17 → Box)
    (good : ∀ t i, i ∈ (R t).1 → ∀ j, j ∈ (R t).2 → incidence i j = false)
    (cover : ∀ i j, incidence i j = false → ∃ t, i ∈ (R t).1 ∧ j ∈ (R t).2)
    (t : Fin 17) (h : 2 ∣ (R t).1.card * (R t).2.card) :
    ∃ S : Finset V, 15 ≤ S.card ∧ ∃ f : S ↪ V, ∀ i : S,
      incidence i (f i) = false ∧ 0 < multiplicity R i (f i) ∧
      Even (multiplicity R i (f i)) := by
  obtain ⟨S, size, f, matched⟩ := support_matching (overlapMatrix R)
  exact ⟨S, (even_area_seventeen R good t h).trans size, f,
    fun i => (overlap_support R good cover i (f i)).mp (matched i)⟩

end Plane10008
