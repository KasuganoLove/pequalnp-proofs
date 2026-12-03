import Registered33604
import PermanentTape

namespace Histogram33605

set_option maxRecDepth 15000 in
/-- The conditional numerical portion of the desk statement, using the registered matrix writer. -/
theorem posted_aggregation :
let header := fun j : Nat => List.replicate j true ++ [false]
let fast := fun f : List Bool → List Bool =>
  ∃ M : Turing.TM2ComputableInPolyTime (fun x : List Bool => x) (fun x : List Bool => x) f,
    ∀ i, Finite (M.tm.Γ i)

∃ write : List Bool → List Bool, fast write ∧
∀ (n : Nat), 2 ≤ n →
  ∀ (pos : List (Finset (Fin n))) (neg : List (Finset (Fin n) × Finset (Fin n))),
  let ends := fun e : Fin n × Fin n => ({e.1,e.2} : Finset (Fin n))
  let E := (Finset.univ : Finset (Fin n × Fin n)).filter (fun e => e.1 < e.2 ∧
    ∀ z ∈ neg, ¬(ends e ⊆ z.1) ∧ ¬(ends e ⊆ z.2))
  let proper := fun (X : Finset (Fin n)) (side : Fin n → Bool) =>
    ∀ e ∈ E, e.1 ∉ X → e.2 ∉ X → side e.1 ≠ side e.2
  (∀ R ∈ pos, ∀ e ∈ E, ends e ⊆ R → ∀ f ∈ E, ends f ⊆ R →
    ¬Disjoint (ends e) (ends f)) →
  let Fn := (Fin n → Bool) → (Fin n → Bool) → Bool
  let obs := fun (f : Fn) (R S : Finset (Fin n)) =>
    f (fun i => decide (i ∈ R)) (fun j => decide (j ∈ S))
  let fits := fun f : Fn => (∃ C : PEqualNP.CircuitLowerBounds.Circuit,
    PEqualNP.MetaComplexity.Monotone2 C ∧ C.size+1 ≤ 2*n ∧
    PEqualNP.Represents.Represents (fun i j : Fin n => decide (i=j)) C ∧
    ∀ x y, f x y = C.eval (List.ofFn x ++ List.ofFn y)) ∧
    (∀ R ∈ pos, obs f R ∅ = true) ∧ (∀ z ∈ neg, obs f z.1 z.2 = false)

  let size := fun f : Fn => (Finset.univ.filter (fun z : Fin n × Fin n =>
    z.1 < z.2 ∧ obs f {z.1,z.2} ∅ = true)).card
  let hist := fun s : Nat => Nat.card {f : Fn // fits f ∧ size f = s}

  let bank := fun R : Finset (Fin n) => (List.finRange n).map (fun i => decide (i ∈ R))
  let input := header n ++ header pos.length ++ pos.flatMap bank ++
    header neg.length ++ neg.flatMap (fun z => bank z.1 ++ bank z.2)

  ∀ (X : Finset (Fin n)) (side : Fin n → Bool), proper X side →
    ∃ A : (s : Fin (n/2+1)) → Finset (Fin n) →
        Matrix (Fin (2*n-s.val)) (Fin (2*n-s.val)) Nat,
      (∀ s Y, Y ∈ X.powerset →
        (∀ i j, A s Y i j ≤ 2) ∧
        write (header s.val ++ input ++ bank X ++ List.ofFn side ++ bank Y) =
          (List.finRange (2*n-s.val)).flatMap (fun i =>
            (List.finRange (2*n-s.val)).flatMap (fun j =>
              [(A s Y i j).testBit 0, (A s Y i j).testBit 1]))) ∧
      ∀ (ell a b : ℕ) (len : Fin (n/2+1) → Finset (Fin n) → ℕ)
        (within : ∀ s Y, len s Y ≤ ell) (estimate : ∀ s Y, Tape (len s Y) → ℕ),
        (∀ s Y, Y ∈ X.powerset → ∀ tape, estimate s Y tape = 0 ↔ (A s Y).permanent = 0) →
        (∀ s Y, Y ∈ X.powerset →
          2^(a+extraConfidence X) * Nat.card {v : Tape (len s Y) //
            ¬ ((4*b-4)*(A s Y).permanent ≤ estimate s Y v ∧
               estimate s Y v ≤ (4*b+4)*(A s Y).permanent)} ≤ 2^(len s Y)) →
        ∃ z : Tape ell → Fin (n/2+1) → Nat,
          (∀ tape s, z tape s = normalize
            (X.powerset.sum (fun Y => estimate s Y (readPrefix (within s Y) tape)))
            (2^X.card * ((n-s.val).factorial)^2)) ∧
          (∀ tape s, z tape s = 0 ↔ hist s.val = 0) ∧
          2^a * Nat.card {tape : Tape ell // ∀ s : Fin (n/2+1),
            (4*b-4)*hist s.val ≤ z tape s ∧ z tape s ≤ (4*b+4)*hist s.val}
            ≥ (2^a-1)*2^ell := by
  classical
  intro header fast
  obtain ⟨write,efficient,matrixOf⟩ := PEqualNP.Outside.L_meta_33604
  refine ⟨write,efficient,?_⟩
  intro n hn pos neg ends E proper star Fn obs fits size hist bank input X side valid
  have produce (s : Fin (n/2+1)) := matrixOf n hn pos neg star X side valid s.val (by omega)
  let A := fun s : Fin (n/2+1) => Classical.choose (produce s)
  have specs := fun s : Fin (n/2+1) => Classical.choose_spec (produce s)
  refine ⟨A,fun s Y h => (specs s).1 Y h,?_⟩
  intro ell a b len within estimate support confidence
  exact permanent_histogram X a b A (fun s => hist s.val)
    (fun s => (specs s).2) len within estimate support confidence

end Histogram33605
