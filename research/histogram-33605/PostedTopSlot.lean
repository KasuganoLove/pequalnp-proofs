import TopSlot

namespace Histogram33605.TopSlot

open PEqualNP.Outside.L_meta_33641
open PEqualNP.Outside.L_meta_32063
open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity PEqualNP.Represents

def allowed {k : ℕ} (neg : List (Sample k)) :=
  (Finset.univ : Finset (Edge k)).filter (fun e => e.1 < e.2 ∧
    ∀ z ∈ neg, ¬(Circ.ends e ⊆ z.1) ∧ ¬(Circ.ends e ⊆ z.2))

theorem allowed_iff {k : ℕ} (G : Finset (ℕ × ℕ)) (e : Edge k) :
    e ∈ allowed (negative G) ↔ e.1 < e.2 ∧ tag e ∈ G := by
  simp only [allowed, Finset.mem_filter, Finset.mem_univ, true_and]
  constructor
  · rintro ⟨ord,permits⟩
    refine ⟨ord,?_⟩
    by_contra no
    have mem : (Circ.ends e,∅) ∈ negative G := List.mem_map.mpr ⟨e,List.mem_filter.mpr
      ⟨List.mem_toFinset.mp (S.ord.mpr ord),decide_eq_true no⟩,rfl⟩
    exact (permits _ mem).1 Finset.Subset.rfl
  · rintro ⟨ord,edge⟩
    refine ⟨ord,?_⟩
    intro z hz
    obtain ⟨a,ha,rfl⟩ := List.mem_map.mp hz
    obtain ⟨inV,no⟩ := List.mem_filter.mp ha
    have aOrd := S.ord.mp (List.mem_toFinset.mpr inV)
    refine ⟨?_,?_⟩
    · intro sub
      have same : Circ.ends e = Circ.ends a := Finset.eq_of_subset_of_card_le sub
        (by simp [Circ.ends, aOrd.ne, ord.ne])
      exact of_decide_eq_true no ((Circ.ends_injective e a ord aOrd same) ▸ edge)
    · intro sub
      exact Finset.notMem_empty e.1 (sub (by simp [Circ.ends]))

/-- The promised deletion budget is zero: the empty deletion set and the original two shores
    already properly color every surviving pair. -/
theorem possible_zero (n : ℕ) (A : Fin n → Fin n → Bool) :
    ∃ (X : Finset (Fin (2*n))) (side : Fin (2*n) → Bool), X.card ≤ 0 ∧
      ∀ e ∈ allowed (negative (Bridge.edgeSet A)), e.1 ∉ X → e.2 ∉ X → side e.1 ≠ side e.2 := by
  refine ⟨∅,fun x => decide (x.val<n),by simp,?_⟩
  intro e he _ _
  obtain ⟨p,_,pair⟩ := Finset.mem_image.mp ((allowed_iff _ _).mp he).2
  have row := congrArg Prod.fst pair
  have col := congrArg Prod.snd pair
  change p.1.val=e.1.val at row
  change n+p.2.val=e.2.val at col
  have l : e.1.val < n := row ▸ p.1.isLt
  have r : ¬ e.2.val < n := by omega
  simp [l,r]

/-- This uses the exact function type, query list, size and histogram of 33605 on empty
    positive samples and our explicit two-name negatives. -/
theorem posted_top_slot (n : ℕ) (hn : 0 < n) (A : Fin n → Fin n → Bool) :
    let k := 2*n
    let pos : List (Finset (Fin k)) := []
    let neg : List (Finset (Fin k) × Finset (Fin k)) := negative (Bridge.edgeSet A)
    let Fn := (Fin k → Bool) → (Fin k → Bool) → Bool
    let obs := fun (f : Fn) (R S : Finset (Fin k)) =>
      f (fun i => decide (i ∈ R)) (fun j => decide (j ∈ S))
    let fits := fun f : Fn => (∃ C : Circuit,
      Monotone2 C ∧ C.size+1 ≤ 2*k ∧ Represents (fun i j : Fin k => decide (i=j)) C ∧
      ∀ x y, f x y = C.eval (List.ofFn x ++ List.ofFn y)) ∧
      (∀ R ∈ pos, obs f R ∅ = true) ∧ (∀ z ∈ neg, obs f z.1 z.2 = false)
    let size := fun f : Fn => (Finset.univ.filter (fun z : Fin k × Fin k =>
      z.1 < z.2 ∧ obs f {z.1,z.2} ∅ = true)).card
    let hist := fun s : Nat => Nat.card {f : Fn // fits f ∧ size f = s}
    hist n = Matrix.permanent (fun i j => (A i j).toNat) := by
  simpa [fits, eligible, size, obs, Circ.ends] using top_slot n hn A

end Histogram33605.TopSlot
