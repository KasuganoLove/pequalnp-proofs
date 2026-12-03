import Mathlib

namespace BinaryWeights33605

open Finset

/-- Decomposing permutations at the private vertex. This is the checked
`L_lib_7327_aux.decompA`, from artifact sha256
612abfb350d416cb9ffc8b6336859007621a87435572714045e48fd099bbc27b. -/
private theorem decompA (n : ℕ) (A : Fin (n + 1) → Fin (n + 1) → ℕ) (h00 : A 0 0 = 1) :
    ∑ σ : Equiv.Perm (Fin (n + 1)), ∏ i, A i (σ i)
      = ∑ e : Equiv.Perm (Fin n), (∏ i, A i.succ (e i).succ
          + ∑ k, A k.succ 0 * A 0 (e k).succ * ∏ i ∈ Finset.univ.erase k, A i.succ (e i).succ) := by
  rw [← Equiv.sum_comp Equiv.Perm.decomposeFin.symm, Fintype.sum_prod_type, Fin.sum_univ_succ]
  have h0 : ∀ e : Equiv.Perm (Fin n),
      ∏ i, A i (Equiv.Perm.decomposeFin.symm (0, e) i) = ∏ i, A i.succ (e i).succ := by
    intro e
    rw [Fin.prod_univ_succ]
    simp [Equiv.Perm.decomposeFin_symm_apply_zero, Equiv.Perm.decomposeFin_symm_apply_succ, h00]
  have h1 : ∀ e : Equiv.Perm (Fin n),
      ∑ j : Fin n, ∏ i, A i (Equiv.Perm.decomposeFin.symm (j.succ, e) i)
        = ∑ k, A k.succ 0 * A 0 (e k).succ * ∏ i ∈ Finset.univ.erase k, A i.succ (e i).succ := by
    intro e
    rw [← Equiv.sum_comp e]
    refine Finset.sum_congr rfl (fun k _ => ?_)
    rw [Fin.prod_univ_succ, Equiv.Perm.decomposeFin_symm_apply_zero,
      ← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ k)]
    simp only [Equiv.Perm.decomposeFin_symm_apply_succ, Equiv.swap_apply_right]
    rw [Finset.prod_congr rfl (g := fun i => A i.succ (e i).succ)]
    · ring
    · intro i hi
      have hik : i ≠ k := Finset.ne_of_mem_erase hi
      rw [Equiv.swap_apply_of_ne_of_ne]
      · exact Fin.succ_ne_zero _
      · exact fun h => hik (e.injective (Fin.succ_injective _ h))
  rw [Finset.sum_comm, Finset.sum_add_distrib]
  congr 1
  · exact Finset.sum_congr rfl (fun e _ => h0 e)
  · exact Finset.sum_congr rfl (fun e _ => h1 e)

/-- Add a private vertex on each shore. Their internal edge and their two
external edges provide a second route from row u to column v. -/
def pathBoard {n : ℕ} (A : Matrix (Fin n) (Fin n) ℕ) (u v : Fin n) :
    Matrix (Fin (n+1)) (Fin (n+1)) ℕ :=
  Fin.cases (Fin.cases 1 (fun j => if j=v then 1 else 0))
    (fun i => Fin.cases (if i=u then 1 else 0) (fun j => A i j))

/-- The matrix with one additional unit at (u,v). -/
def bump {n : ℕ} (A : Matrix (Fin n) (Fin n) ℕ) (u v : Fin n) :
    Matrix (Fin n) (Fin n) ℕ :=
  fun i j => A i j + if i=u ∧ j=v then 1 else 0

private theorem perm_rows {n : ℕ} (A : Matrix (Fin n) (Fin n) ℕ) :
    A.permanent = ∑ σ : Equiv.Perm (Fin n), ∏ i, A i (σ i) := by
  rw [← Matrix.permanent_transpose A]
  rfl

/-- The two cases of a perfect matching at the new private vertex reproduce
the incremented matrix exactly, also for other entries greater than one. -/
theorem pathBoard_permanent {n : ℕ} (A : Matrix (Fin n) (Fin n) ℕ) (u v : Fin n) :
    (pathBoard A u v).permanent = (bump A u v).permanent := by
  rw [perm_rows, perm_rows, decompA n (pathBoard A u v) rfl]
  apply Finset.sum_congr rfl
  intro σ _
  simp only [pathBoard, Fin.cases_zero, Fin.cases_succ]
  have hx : ∏ i ∈ (univ.erase u), bump A u v i (σ i) =
      ∏ i ∈ (univ.erase u), A i (σ i) := by
    apply Finset.prod_congr rfl
    intro i hi
    simp [bump, Finset.ne_of_mem_erase hi]
  have hs : (∑ k, (if k=u then 1 else 0) * (if σ k=v then 1 else 0) *
      ∏ i ∈ univ.erase k, A i (σ i)) =
      (if σ u=v then 1 else 0) * ∏ i ∈ univ.erase u, A i (σ i) := by
    rw [Finset.sum_eq_single u]
    · simp
    · intro k _ h
      simp [h]
    · simp
  rw [hs, ← Finset.mul_prod_erase univ (fun i => bump A u v i (σ i)) (mem_univ u),
    ← Finset.mul_prod_erase univ (fun i => A i (σ i)) (mem_univ u), hx]
  simp [bump, add_mul]

/-- Number of entries needing their private path. -/
def doubles {n : ℕ} (A : Matrix (Fin n) (Fin n) ℕ) : ℕ :=
  ∑ i, ∑ j, if A i j = 2 then 1 else 0

private theorem no_new_twos {n : ℕ} (A : Matrix (Fin n) (Fin n) ℕ) (u v : Fin n) :
    doubles (pathBoard A u v) = doubles A := by
  have small (b : Prop) [Decidable b] : (if b then 1 else 0 : ℕ) ≠ 2 := by split <;> decide
  simp [doubles, pathBoard, Fin.sum_univ_succ, small]
  simp only [Finset.card_filter]
  apply Finset.sum_congr rfl
  intro i _
  apply Finset.sum_congr rfl
  intro j _
  by_cases h : A i j = 2 <;> simp [h]

private theorem remove_two {n : ℕ} (A : Matrix (Fin n) (Fin n) ℕ) (u v : Fin n)
    (h : A u v = 2) :
    let B : Matrix (Fin n) (Fin n) ℕ := fun i j => if i=u ∧ j=v then 1 else A i j
    doubles A = doubles B + 1 := by
  intro B
  have pointwise (i j : Fin n) : (if A i j = 2 then 1 else 0 : ℕ) =
      (if B i j = 2 then 1 else 0) + (if i=u ∧ j=v then 1 else 0) := by
    by_cases hi : i=u <;> by_cases hj : j=v <;> simp_all [B]
  have cell (i : Fin n) : (∑ j : Fin n, if i=u ∧ j=v then 1 else 0 : ℕ) =
      (if i=u then 1 else 0) := by
    by_cases hi : i=u <;> simp [hi]
  simp only [doubles,pointwise,Finset.sum_add_distrib,cell]
  simp

/-- Convert any ternary matrix into a binary one. Each double entry costs
exactly one new row and one new column. This statement includes order zero. -/
theorem exists_binary {n : ℕ} (A : Matrix (Fin n) (Fin n) ℕ)
    (bounded : ∀ i j, A i j ≤ 2) :
    ∃ m, m = n + doubles A ∧ ∃ B : Matrix (Fin m) (Fin m) ℕ,
      (∀ i j, B i j ≤ 1) ∧ B.permanent = A.permanent := by
  generalize hcount : doubles A = k
  induction k generalizing n with
  | zero =>
    refine ⟨n, by omega, A, ?_, rfl⟩
    intro i j
    have h := bounded i j
    have ht : A i j ≠ 2 := by
      intro hij
      have row := Finset.sum_eq_zero_iff.mp hcount i (Finset.mem_univ _)
      have spot := Finset.sum_eq_zero_iff.mp row j (Finset.mem_univ _)
      simp [hij] at spot
    omega
  | succ k ih =>
    have found : ∃ u v, A u v = 2 := by
      by_contra! h
      have : doubles A = 0 := by simp [doubles, h]
      omega
    obtain ⟨u,v,h⟩ := found
    let B : Matrix (Fin n) (Fin n) ℕ := fun i j => if i=u ∧ j=v then 1 else A i j
    have hbump : bump B u v = A := by
      funext i j
      by_cases hi : i=u <;> by_cases hj : j=v <;> simp_all [bump, B]
    have hb : ∀ i j, B i j ≤ 2 := by
      intro i j
      simp only [B]
      split <;> first | decide | exact bounded i j
    have hpad : ∀ i j, pathBoard B u v i j ≤ 2 := by
      intro i j
      refine Fin.cases ?_ (fun i => ?_) i <;> refine Fin.cases ?_ (fun j => ?_) j <;>
        simp [pathBoard, hb] <;> split <;> decide
    have smaller : doubles (pathBoard B u v) = k := by
      rw [no_new_twos]
      have heq : doubles A = doubles B + 1 := remove_two A u v h
      omega
    obtain ⟨m, hm, C, binary, perm⟩ := ih _ hpad smaller
    refine ⟨m, by omega, C, binary, ?_⟩
    rw [perm,pathBoard_permanent,hbump]

theorem doubles_le {n : ℕ} (A : Matrix (Fin n) (Fin n) ℕ) : doubles A ≤ n*n := by
  calc
    doubles A ≤ ∑ _i : Fin n, ∑ _j : Fin n, 1 := by
      apply Finset.sum_le_sum
      intro i _
      exact Finset.sum_le_sum (fun j _ => by split <;> decide)
    _ = n*n := by simp

/-- In a binary board containing the direct edge (u,v), legal matchings of
the enlarged board are parametrized by a legal old matching and a route.
The private edge is used when the parameter is zero. The other parameter is
v.succ, available precisely when the old matching uses (u,v). -/
theorem supported_route {n : ℕ} (A : Matrix (Fin n) (Fin n) ℕ) (u v : Fin n)
    (direct : A u v = 1) (t : Fin (n+1)) (p : Equiv.Perm (Fin n)) :
    (∀ i, pathBoard A u v i (Equiv.Perm.decomposeFin.symm (t,p) i) = 1) ↔
      (∀ i, A i (p i) = 1) ∧ (t = 0 ∨ t = v.succ ∧ p u = v) := by
  refine Fin.cases ?_ (fun w => ?_) t
  · simp [Fin.forall_fin_succ, Equiv.Perm.decomposeFin_symm_apply_zero,
      Equiv.Perm.decomposeFin_symm_apply_succ, pathBoard]
  · constructor
    · intro h
      have at0 := h 0
      simp only [Equiv.Perm.decomposeFin_symm_apply_zero, pathBoard, Fin.cases_zero,
        Fin.cases_succ] at at0
      have hw : w=v := by by_contra hh; simp [hh] at at0
      subst w
      have hup := h (p.symm v).succ
      simp only [Equiv.Perm.decomposeFin_symm_apply_succ, Equiv.apply_symm_apply,
        Equiv.swap_apply_right, pathBoard, Fin.cases_succ, Fin.cases_zero] at hup
      have hinv : p.symm v = u := by by_contra hh; simp [hh] at hup
      have hp : p u = v := by rw [← hinv, p.apply_symm_apply]
      refine ⟨fun i => ?_, Or.inr ⟨rfl,hp⟩⟩
      by_cases hi : i=u
      · simpa [hi,hp] using direct
      · have hv : p i ≠ v := fun eq => hi (p.injective (eq.trans hp.symm))
        have old := h i.succ
        rw [Equiv.Perm.decomposeFin_symm_apply_succ,
          Equiv.swap_apply_of_ne_of_ne (Fin.succ_ne_zero _)
            (fun eq => hv (Fin.succ_injective _ eq))] at old
        exact old
    · rintro ⟨old, hw | ⟨hw,hp⟩⟩
      · exact (Fin.succ_ne_zero _ hw).elim
      have h := Fin.succ_injective _ hw
      subst w
      refine Fin.cases ?_ (fun i => ?_)
      · simp [Equiv.Perm.decomposeFin_symm_apply_zero, pathBoard]
      · rw [Equiv.Perm.decomposeFin_symm_apply_succ]
        by_cases hi : i=u
        · subst i
          simp [hp, pathBoard]
        · have hv : p i ≠ v := fun eq => hi (p.injective (eq.trans hp.symm))
          rw [Equiv.swap_apply_of_ne_of_ne (Fin.succ_ne_zero _)
            (fun eq => hv (Fin.succ_injective _ eq))]
          exact old i

/-- Explicit matching equivalence induced by removing and reinserting the
private vertex. The route in the codomain distinguishes the two old choices. -/
def matchingEquiv {n : ℕ} (A : Matrix (Fin n) (Fin n) ℕ) (u v : Fin n)
    (direct : A u v = 1) :
    {s : Equiv.Perm (Fin (n+1)) // ∀ i, pathBoard A u v i (s i) = 1} ≃
      {tp : Fin (n+1) × Equiv.Perm (Fin n) //
        (∀ i, A i (tp.2 i) = 1) ∧ (tp.1=0 ∨ tp.1=v.succ ∧ tp.2 u=v)} := by
  apply Equiv.subtypeEquiv Equiv.Perm.decomposeFin
  intro s
  simpa using supported_route A u v direct (Equiv.Perm.decomposeFin s).1
    (Equiv.Perm.decomposeFin s).2

end BinaryWeights33605
