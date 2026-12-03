import BinaryWeights
import TapeBudget

namespace Histogram33605

def unary (j : ℕ) : List Bool := List.replicate j true ++ [false]

def frame (j : ℕ) : List Bool := j.bits.flatMap (fun bit => [true,bit]) ++ [false]

def matrixInput {n : ℕ} (A : Matrix (Fin n) (Fin n) ℕ) (b a : ℕ) : List Bool :=
  unary n ++ unary b ++ unary a ++
    (List.finRange n).flatMap (fun i => (List.finRange n).map (fun j => decide (A i j=1)))

theorem matrix_input_length {n : ℕ} (A : Matrix (Fin n) (Fin n) ℕ) (b a : ℕ) :
    (matrixInput A b a).length + 2 = n^2 + n + b + a + 5 := by
  simp [matrixInput,unary,List.length_flatMap,pow_two]
  omega

/-- This is the estimator specification in the antecedent of L-meta-72474. -/
def BinaryOracle (run : List Bool → List Bool) (d : ℕ) : Prop :=
  ∀ (m : ℕ) (B : Matrix (Fin m) (Fin m) ℕ), (∀ i j, B i j ≤ 1) →
    ∀ b a : ℕ, 2 ≤ b → 1 ≤ a →
      let input := matrixInput B b a
      let count := (input.length+2)^d
      ∃ z : Tape count → ℕ,
        (∀ v, run (input ++ List.ofFn v) = frame (z v) ∧ (z v=0 ↔ B.permanent=0)) ∧
        (2^a-1)*2^count ≤ 2^a * Nat.card {v : Tape count //
          (4*b-4)*B.permanent ≤ z v ∧ z v ≤ (4*b+4)*B.permanent}

theorem bad_of_success (ell a : ℕ) (good : Tape ell → Prop)
    (h : (2^a-1)*2^ell ≤ 2^a * Nat.card {v : Tape ell // good v}) :
    2^a * Nat.card {v : Tape ell // ¬good v} ≤ 2^ell := by
  classical
  have split := Fintype.card_subtype_compl good
  have total : Fintype.card (Tape ell)=2^ell := by simp [Tape]
  simp only [Nat.card_eq_fintype_card] at h ⊢
  rw [split,total]
  have within := (Fintype.card_subtype_le good).trans_eq total
  have totalSum := congrArg (fun v => 2^a*v) (Nat.sub_add_cancel within)
  simp only [Nat.mul_add] at totalSum
  rw [Nat.sub_mul,Nat.one_mul] at h
  omega

/-- Convert ternary boards, allocate individual binary oracle calls, and
    collect all physical slot estimates on one tape of explicit length. -/
theorem binary_oracle_histogram {run : List Bool → List Bool} {d : ℕ} (oracle : BinaryOracle run d)
    {n : ℕ} (X : Finset (Fin n)) (a b L : ℕ) (hb : 2 ≤ b) (ha : 1 ≤ a)
    (scale : n+a+b+8 ≤ L)
    (A : (s : Fin (n/2+1)) → Finset (Fin n) →
      Matrix (Fin (2*n-s.val)) (Fin (2*n-s.val)) ℕ)
    (bounded : ∀ s Y, ∀ i j, A s Y i j ≤ 2)
    (hist : Fin (n/2+1) → ℕ)
    (identity : ∀ s : Fin (n/2+1),
      X.powerset.sum (fun Y => (A s Y).permanent) = 2^X.card * ((n-s.val).factorial)^2 * hist s) :
    ∃ (m : Fin (n/2+1) → Finset (Fin n) → ℕ)
      (B : ∀ s Y, Matrix (Fin (m s Y)) (Fin (m s Y)) ℕ)
      (callValue : Tape (L^(7*d)) → Fin (n/2+1) → Finset (Fin n) → ℕ)
      (z : Tape (L^(7*d)) → Fin (n/2+1) → ℕ),
      (∀ s Y, m s Y ≤ 2*n+(2*n)^2 ∧ (∀ i j, B s Y i j ≤ 1) ∧
        (B s Y).permanent = (A s Y).permanent ∧
        ∃ h : ((matrixInput (B s Y) b (a+extraConfidence X)).length+2)^d ≤ L^(7*d),
          ∀ v, run (matrixInput (B s Y) b (a+extraConfidence X) ++ List.ofFn (readPrefix h v)) =
            frame (callValue v s Y)) ∧
      (∀ v s, z v s = normalize (X.powerset.sum (callValue v s))
        (2^X.card * ((n-s.val).factorial)^2)) ∧
      (∀ v s, z v s = 0 ↔ hist s = 0) ∧
      (2^a-1)*2^(L^(7*d)) ≤ 2^a*Nat.card {v : Tape (L^(7*d)) //
        ∀ s, (4*b-4)*hist s ≤ z v s ∧ z v s ≤ (4*b+4)*hist s} := by
  classical
  have make (s) (Y) := BinaryWeights33605.exists_binary (A s Y) (bounded s Y)
  choose m dims board binary same using make
  let len (s) (Y) := ((matrixInput (board s Y) b (a+extraConfidence X)).length+2)^d
  have size (s) (Y) : m s Y ≤ 2*n+(2*n)^2 := by
    rw [dims]
    have h := BinaryWeights33605.doubles_le (A s Y)
    have h₁ : 2*n-s.val ≤ 2*n := Nat.sub_le _ _
    calc
      (2*n-s.val) + BinaryWeights33605.doubles (A s Y) ≤
          (2*n-s.val) + (2*n-s.val)*(2*n-s.val) := Nat.add_le_add_left h _
      _ ≤ (2*n) + (2*n)*(2*n) := by gcongr
      _ = _ := by ring
  have within (s) (Y) : len s Y ≤ L^(7*d) := by
    dsimp only [len]
    rw [matrix_input_length]
    exact oracle_budget X d scale (size s Y)
  have give s Y := oracle (m s Y) (board s Y) (binary s Y) b (a+extraConfidence X) hb (by omega)
  choose estimate spec using give
  have supp (s) (Y) (_ : Y ∈ X.powerset) (v) :
      estimate s Y v = 0 ↔ (A s Y).permanent = 0 := by
    rw [←same s Y]
    exact ((spec s Y).1 v).2
  have conf (s) (Y) (_ : Y ∈ X.powerset) :
      2^(a+extraConfidence X) * Nat.card {v : Tape (len s Y) //
        ¬((4*b-4)*(A s Y).permanent ≤ estimate s Y v ∧
          estimate s Y v ≤ (4*b+4)*(A s Y).permanent)} ≤ 2^(len s Y) := by
    rw [←same s Y]
    exact bad_of_success _ _ _ (spec s Y).2
  obtain ⟨z,values,zero,prob⟩ :=
    permanent_histogram X a b A hist identity len within estimate supp conf
  refine ⟨m,board,fun v s Y => estimate s Y (readPrefix (within s Y) v),z,?_,values,zero,prob⟩
  exact fun s Y => ⟨size s Y, binary s Y, same s Y, within s Y,
    fun v => ((spec s Y).1 (readPrefix (within s Y) v)).1⟩

end Histogram33605
