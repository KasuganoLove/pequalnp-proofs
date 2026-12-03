import NegativeCount
import OrFactorBoundary

namespace Boundary18862.OrFactor

/-- For an essential terminal raw OR, exactly one of the 704 certified maximal negative
    rows is positive on the partner wire. Both wires still have to share the given prefix. -/
theorem one_of_704 (xs : List (Set A)) (ok : legal xs) :
    let pool := inputs ∪ (↑xs.toFinset : Set (Set A))
    (∃ (C D : Finset V), guard C D ∈ pool ∧ ∃ B ∈ pool, B ≠ target ∧ guard C D ∩ B = target) ↔
      ∃ r ∈ representatives, boundaryGuard (r : Set V) ∈ pool ∧ ∃ B ∈ pool,
        negative (r : Set V) ∈ B ∧ (∀ i j, Inc i j → edgeTest i j ∈ B) ∧
        (representatives.erase r).card = 703 ∧ ∀ t ∈ representatives.erase r, negative (t : Set V) ∉ B := by
  classical
  intro pool
  refine (posted_or_terminal_iff xs ok).trans ?_
  constructor
  · rintro ⟨s,closed,raw,B,wire,hit,positive,others⟩
    have rep : s.toFinset ∈ representatives := (repr_iff _).mpr (by simpa using closed)
    refine ⟨s.toFinset,rep,by simpa [pool] using raw,B,wire,by simpa using hit,positive,?_,?_⟩
    · rw [Finset.card_erase_of_mem rep,reps_count]
    · intro t ht
      obtain ⟨ne,mem⟩ := Finset.mem_erase.mp ht
      apply others _ ((repr_iff _).mp mem)
      exact fun eqn => ne (Finset.coe_injective (by simpa using eqn : (t : Set V) = (↑s.toFinset : Set V)))
  · rintro ⟨r,mem,raw,B,wire,hit,positive,_,others⟩
    refine ⟨(r : Set V),(repr_iff _).mp mem,raw,B,wire,hit,positive,?_⟩
    intro t closed ne
    have pass : t.toFinset ∈ representatives.erase r := Finset.mem_erase.mpr
      ⟨fun eqn => ne (by simpa using congrArg (fun S : Finset V => (S : Set V)) eqn),
       (repr_iff _).mpr (by simpa using closed)⟩
    simpa using others t.toFinset pass

end Boundary18862.OrFactor
