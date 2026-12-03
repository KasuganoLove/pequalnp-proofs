import Mathlib

namespace RectangleCover10008

open LinearMap Module

/-- The two compositions have isomorphic fixed subspaces, even when the
    intermediate and ambient vector spaces have different dimensions. -/
noncomputable def fixedSpaceEquiv {K V W : Type*} [Field K]
    [AddCommGroup V] [Module K V] [AddCommGroup W] [Module K W]
    (a : V →ₗ[K] W) (b : W →ₗ[K] V) :
    ker ((id : V →ₗ[K] V) - b.comp a) ≃ₗ[K] ker ((id : W →ₗ[K] W) - a.comp b) := by
  let leftFix (x : ker ((id : V →ₗ[K] V) - b.comp a)) : (x : V) = b (a x) :=
    sub_eq_zero.mp (show (x : V) - b (a x) = 0 from x.property)
  let rightFix (x : ker ((id : W →ₗ[K] W) - a.comp b)) : (x : W) = a (b x) :=
    sub_eq_zero.mp (show (x : W) - a (b x) = 0 from x.property)
  exact {
    toFun := fun x => ⟨a x, sub_eq_zero.mpr (congrArg a (leftFix x))⟩
    invFun := fun x => ⟨b x, sub_eq_zero.mpr (congrArg b (rightFix x))⟩
    left_inv := fun x => Subtype.ext (leftFix x).symm
    right_inv := fun x => Subtype.ext (rightFix x).symm
    map_add' := fun _ _ => Subtype.ext (map_add a _ _)
    map_smul' := fun _ _ => Subtype.ext (map_smul a _ _) }

/-- Rank loss in the ambient space is measured exactly on the much smaller
    space indexed by the rectangles. -/
theorem rank_difference {K V W : Type*} [Field K]
    [AddCommGroup V] [Module K V] [FiniteDimensional K V]
    [AddCommGroup W] [Module K W] [FiniteDimensional K W]
    (a : V →ₗ[K] W) (b : W →ₗ[K] V) :
    finrank K (range ((id : V →ₗ[K] V) - b.comp a)) + finrank K W =
      finrank K (range ((id : W →ₗ[K] W) - a.comp b)) + finrank K V := by
  have h := (fixedSpaceEquiv a b).finrank_eq
  have hv := ((id : V →ₗ[K] V) - b.comp a).finrank_range_add_finrank_ker
  have hw := ((id : W →ₗ[K] W) - a.comp b).finrank_range_add_finrank_ker
  omega

end RectangleCover10008

namespace RectangleCover10008

private theorem sub_linear {K : Type*} [Field K] {n m : ℕ}
    (X Y : Matrix (Fin n) (Fin m) K) :
    (X-Y).mulVecLin = X.mulVecLin - Y.mulVecLin := by
  apply LinearMap.ext
  intro x
  exact Matrix.sub_mulVec X Y x

theorem compressed_rank {K : Type*} [Field K] {n k : ℕ}
    (X : Matrix (Fin n) (Fin k) K) (Y : Matrix (Fin k) (Fin n) K) :
    (1-X*Y).rank + k = (1-Y*X).rank + n := by
  have xy := sub_linear (1 : Matrix (Fin n) (Fin n) K) (X*Y)
  have yx := sub_linear (1 : Matrix (Fin k) (Fin k) K) (Y*X)
  simp only [Matrix.mulVecLin_one, Matrix.mulVecLin_mul] at xy yx
  unfold Matrix.rank
  rw [xy, yx]
  simpa only [Module.finrank_pi, Fintype.card_fin] using
    rank_difference Y.mulVecLin X.mulVecLin

/-- The defect can be computed on k rows instead of n when the reference
    matrix has a two-sided inverse. In characteristic two, both differences
    are sums. -/
theorem invertible_reference {K : Type*} [Field K] {n k : ℕ}
    (N D : Matrix (Fin n) (Fin n) K) (hND : N*D=1) (hDN : D*N=1)
    (X : Matrix (Fin n) (Fin k) K) (Y : Matrix (Fin k) (Fin n) K) :
    (N-X*Y).rank + k = (1-Y*(D*X)).rank + n := by
  let Z : Matrix (Fin n) (Fin n) K := 1 - (D*X)*Y
  have same : N * Z = N - X*Y := by
    simp only [Z, mul_sub, mul_one, ← Matrix.mul_assoc, hND, Matrix.one_mul]
  have left : (N*Z).rank = Z.rank := by
    refine le_antisymm (Matrix.rank_mul_le_right N Z) ?_
    have restore : D*(N*Z)=Z := by rw [← Matrix.mul_assoc, hDN, one_mul]
    calc Z.rank = (D*(N*Z)).rank := congrArg Matrix.rank restore.symm
         _ ≤ (N*Z).rank := Matrix.rank_mul_le_right _ _
  rw [← same, left]
  exact compressed_rank (D*X) Y

end RectangleCover10008
