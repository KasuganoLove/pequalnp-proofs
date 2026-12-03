import Equivalent
import PathCircuit

namespace Padding8577

open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity PEqualNP.TopForm

/-- The perfect-matching lower bound with no edge-count, gate-count or leaf hypothesis. -/
def FullBound : Prop :=
  ∀ (n : ℕ) (E : Finset (Edge n)) (π : Equiv.Perm (Fin n)) (C : Circuit),
    SquareFree E → (∀ p, (p,π p)∈E) → IsAO2 (n+n) C →
    (∀ x : Fin (n+n) → Bool, C.eval (List.ofFn x)=true ↔ flag E x) →
    E.card+n ≤ C.size+1

private structure Instance where
  n : ℕ
  E : Finset (Edge n)
  π : Equiv.Perm (Fin n)
  C : Circuit
  rect : SquareFree E
  matching : ∀ p, (p,π p)∈E
  ao : IsAO2 (n+n) C
  good : ∀ x : Fin (n+n) → Bool, C.eval (List.ofFn x)=true ↔ flag E x
  valid : C.output<n+n+C.size

private def grow (I : Instance) : Instance where
  n := I.n+2
  E := pathGraph I.E
  π := paddedPerm (paddedPerm I.π)
  C := pathC I.n I.C
  rect := path_squareFree I.rect
  matching := path_match I.matching
  ao := path_ao _ _ I.ao I.valid
  good := by
    intro x
    rw [path_eval _ _ _ I.valid,path_flag,Bool.or_eq_true,Bool.or_eq_true,Bool.and_eq_true,
      Bool.and_eq_true,Bool.or_eq_true,I.good]
  valid := by
    let x : Fin ((I.n+2)+(I.n+2)) → Bool := fun _ => true
    apply output_valid_if_true (pathC I.n I.C) x
    rw [path_eval _ _ _ I.valid]
    simp [x]

private def Result (I : Instance) := I.E.card+I.n ≤ I.C.size+1
private def HasLeaf (I : Instance) : Prop :=
  (∃ p, ∀ l, (p,l)∈I.E → l=I.π p) ∨ (∃ l, ∀ p, (p,l)∈I.E → I.π p=l)

private theorem reduce_one {I : Instance} (next : Result (grow I)) : Result I := by
  change (pathGraph I.E).card+(I.n+2) ≤ (pathC I.n I.C).size+1 at next
  rw [path_card,path_size] at next
  unfold Result
  omega

private theorem eventually (posted : Posted) (k : ℕ) (I : Instance) (leaf : HasLeaf I)
    (rows : I.n+1<I.E.card+k) (gates : I.n+I.n≤I.C.size+k) : Result I := by
  induction k generalizing I with
  | zero =>
    have corr (x : Fin (I.n+I.n) → Bool) :
        circuitFun _ I.C x = decide (∃ p l, (p,l)∈I.E ∧ x (Fin.castAdd _ p)=true ∧ x (Fin.natAdd _ l)=true) := by
      apply Bool.eq_iff_iff.mpr
      simpa only [circuitFun,flag,decide_eq_true_eq] using I.good x
    exact posted _ _ _ _ (by simpa using rows) (by simpa using gates) I.rect I.matching I.ao corr leaf
  | succ k ih =>
    apply reduce_one
    apply ih (grow I) (Or.inr ⟨(0 : Fin (I.n+2)),path_leaf I.E I.π⟩)
    · change I.n+2+1 < (pathGraph I.E).card+k
      rw [path_card]; omega
    · change (I.n+2)+(I.n+2) ≤ (pathC I.n I.C).size+k
      rw [path_size]; omega

/-- The exact public L-meta-8577 statement is as strong as the unrestricted
squarefree perfect-matching conjecture. No optimality of the padded circuit is used. -/
theorem posted_iff_full : Posted ↔ FullBound := by
  classical
  constructor
  · intro h n E π C rectangle matching ao good
    by_cases hn : n=0
    · subst n
      have empty : E=∅ := Finset.eq_empty_iff_forall_notMem.mpr (fun e => Fin.elim0 e.1)
      simp [empty]
    let p : Fin n := ⟨0,by omega⟩
    let ones : Fin (n+n) → Bool := fun _ => true
    have valid := output_valid_if_true C ones ((good ones).mpr ⟨p,π p,matching p,rfl,rfl⟩)
    let I : Instance := ⟨n,E,π,C,rectangle,matching,ao,good,valid⟩
    apply reduce_one (I := I)
    apply eventually h (2*n+1) (grow I) (Or.inr ⟨(0 : Fin (n+2)),path_leaf E π⟩)
    · change n+2+1 < (pathGraph E).card+(2*n+1)
      rw [path_card]; omega
    · change (n+2)+(n+2) ≤ (pathC n C).size+(2*n+1)
      rw [path_size]; omega
  · intro full
    apply posted_iff_unrestricted.mpr
    intro n E π C _ _ rect matching ao good
    exact full n E π C rect matching ao good

end Padding8577
