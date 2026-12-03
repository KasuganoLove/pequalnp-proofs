import PEqualNP.Defs

namespace Adaptive33669.WeightedProbe

abbrev Edge (k : ℕ) := Fin k × Fin k
abbrev Sample (k : ℕ) := (Fin k → Bool) × (Fin k → Bool)
abbrev Fn (k : ℕ) := (Fin k → Bool) → (Fin k → Bool) → Bool

def pairs (k : ℕ) : List (Edge k) := (List.finRange k).flatMap fun i =>
  ((List.finRange k).filter (fun j => decide (i < j))).map fun j => (i,j)

-- The same pair enumeration and no-duplicates proof occur in L_meta_33641.
theorem pairs_nodup (k : ℕ) : (pairs k).Nodup := by
  rw [pairs,List.nodup_flatMap]
  refine ⟨fun i _ => ((List.nodup_finRange k).filter _).map (fun a b h => (Prod.mk.inj h).2), ?_⟩
  exact (List.nodup_finRange k).imp fun hab => List.disjoint_left.2 (by
    intro e h1 h2
    simp at h1 h2
    obtain ⟨_,_,rfl⟩ := h1
    obtain ⟨_,_,h⟩ := h2
    exact hab (congrArg Prod.fst h).symm)

def query {k : ℕ} (e : Edge k) : Sample k :=
  (fun i => decide (i.val = e.1.val ∨ i.val = e.2.val), fun _ => false)

def hit {k : ℕ} (f : Fn k) (e : Edge k) : Bool := f (query e).1 (query e).2

def probe {k : ℕ} (f : Fn k) : Finset (Edge k) :=
  (pairs k).toFinset.filter fun e => hit f e = true

def hard {k : ℕ} (allowed : Finset (Edge k)) : List (Sample k) :=
  ((pairs k).filter fun e => decide (e ∉ allowed)).map query

/-- A negative hard query for every missing edge is exactly the constraint
    that the observed transpositions stay inside the supplied graph. -/
theorem hard_iff {k : ℕ} (allowed : Finset (Edge k)) (f : Fn k) :
    (∀ s ∈ hard allowed, f s.1 s.2 = false) ↔ probe f ⊆ allowed := by
  constructor
  · intro h e he
    obtain ⟨listed,on⟩ := Finset.mem_filter.mp he
    by_contra missing
    have q : query e ∈ hard allowed := by
      apply List.mem_map.mpr
      exact ⟨e, List.mem_filter.mpr ⟨List.mem_toFinset.mp listed, by simp [missing]⟩, rfl⟩
    exact Bool.noConfusion (on.symm.trans (h _ q))
  · intro inside s hs
    obtain ⟨e,he,rfl⟩ := List.mem_map.mp hs
    obtain ⟨listed,missing⟩ := List.mem_filter.mp he
    change hit f e = false
    cases hx : hit f e with
    | false => rfl
    | true =>
      exact (of_decide_eq_true missing
        (inside (Finset.mem_filter.mpr ⟨List.mem_toFinset.mpr listed,hx⟩))).elim

def positives {k : ℕ} (es : List (Edge k)) (weight : Edge k → ℕ) :
    List (Sample k × Bool) :=
  es.flatMap fun e => List.replicate (weight e) (query e, true)

def score {k : ℕ} (xs : List (Sample k × Bool)) (f : Fn k) : ℕ :=
  (xs.filter fun z => decide (f z.1.1 z.1.2 = z.2)).length

private theorem countCopies {k : ℕ} (es : List (Edge k)) (weight : Edge k → ℕ) (f : Fn k)
    (unique : es.Nodup) :
    score (positives es weight) f = (es.toFinset.filter fun e => hit f e = true).sum weight := by
  induction es with
  | nil => simp [score, positives]
  | cons e es ih =>
    obtain ⟨fresh,tail⟩ := List.nodup_cons.mp unique
    have notin : e ∉ es.toFinset.filter (fun z => hit f z = true) := by
      intro h
      exact fresh (List.mem_toFinset.mp (Finset.mem_filter.mp h).1)
    have tailCount := ih tail
    unfold score positives at tailCount ⊢
    cases he : hit f e with
    | false =>
      have off : f (query e).1 (query e).2 = false := he
      simp [List.filter_append, off, Finset.filter_insert, he, tailCount]
    | true =>
      have on : f (query e).1 (query e).2 = true := he
      simp [List.filter_append, on, Finset.filter_insert, he,
        notin, tailCount]

/-- Repeating a positive test w(e) times realizes its unary weight. This holds
    for every Boolean function, even before optimal-circuit eligibility is imposed. -/
theorem weightedScore {k : ℕ} (weight : Edge k → ℕ) (f : Fn k) :
    score (positives (pairs k) weight) f = (probe f).sum weight :=
  countCopies (pairs k) weight f (pairs_nodup k)

/-- In the empty-tree reduction the same zero offset and weights work at
    every leaf. The statement also holds for arbitrary routes and fit filters. -/
theorem affineOnAnyRoute {k : ℕ} (weight : Edge k → ℕ)
    (fits : Fn k → Prop) (route : Fn k → List Bool) :
    ∀ a : List Bool, ∃ b : ℤ, ∃ w : Edge k → ℤ, ∀ f : Fn k,
      fits f → route f = a →
        (score (positives (pairs k) weight) f : ℤ) = b + (probe f).sum w := by
  intro a
  refine ⟨0, fun e => (weight e : ℤ), ?_⟩
  intro f _ _
  simp [weightedScore]

end Adaptive33669.WeightedProbe
