import ExactClauseBound

namespace Boundary18862

noncomputable def posted : Prop := by
  classical exact have x1 : Set (Set (Fin (26 : ℕ) → Bool)) := {∅, Set.univ} ∪ Set.range fun (x1 : Fin (26 : ℕ)) => {x2 : Fin (26 : ℕ) → Bool | x2 x1 = Bool.true}; ∀ (x2 : List (Set (Fin (26 : ℕ) → Bool))), x2.length ≤ (62 : ℕ) → (∀ (x4 : ℕ) (x5 : Set (Fin (26 : ℕ) → Bool)), x2[x4]? = Option.some x5 → ∃ x7 ∈ x1 ∪ ↑(List.take x4 x2).toFinset, ∃ x8 ∈ x1 ∪ ↑(List.take x4 x2).toFinset, x5 = x7 ∩ x8 ∨ x5 = x7 ∪ x8) → ∀ x5 ∈ x1 ∪ ↑x2.toFinset, ∀ x7 ∈ x1 ∪ ↑x2.toFinset, x5 ∩ x7 ≠ {x9 : Fin (26 : ℕ) → Bool | ∃ (x10 : Fin (13 : ℕ)) (x11 : Fin (13 : ℕ)), (↑x10 + ↑x11) % (13 : ℕ) ∈ [(0 : ℕ), (1 : ℕ), (3 : ℕ), (9 : ℕ)] ∧ x9 (Fin.castAdd (13 : ℕ) x10) = Bool.true ∧ x9 (Fin.natAdd (13 : ℕ) x11) = Bool.true}

/-- An equivalent finite-label obstruction. The very same generated wires occur on both sides. -/
theorem posted_iff_boundary : posted ↔
    ∀ xs : List (Set A), xs.length ≤ 62 → legal xs →
    ∀ a ∈ inputs ∪ (↑xs.toFinset : Set (Set A)), ∀ b ∈ inputs ∪ (↑xs.toFinset : Set (Set A)),
      ¬ ((∀ i j, Inc i j → edgeTest i j ∈ a ∧ edgeTest i j ∈ b) ∧
          (∀ s : representatives, negative (s.val : Set V) ∉ a ∨ negative (s.val : Set V) ∉ b)) := by
  classical
  change (∀ xs : List (Set A), xs.length ≤ 62 → legal xs →
    ∀ a ∈ inputs ∪ (↑xs.toFinset : Set (Set A)), ∀ b ∈ inputs ∪ (↑xs.toFinset : Set (Set A)), a ∩ b ≠ target) ↔ _
  constructor
  · intro h xs hlen hlegal a ha b hb tests
    apply h xs hlen hlegal a ha b hb
    apply (posted_pair _ hlegal ha hb).mpr
    refine ⟨tests.1,?_⟩
    intro s hs
    have hr : s.toFinset ∈ representatives := (repr_iff _).2 (by simpa using hs)
    simpa using tests.2 ⟨s.toFinset,hr⟩
  · intro h xs hlen hlegal a ha b hb he
    obtain ⟨hp,hn⟩ := (posted_pair _ hlegal ha hb).mp he
    exact h xs hlen hlegal a ha b hb ⟨hp,fun s => hn _ ((repr_iff _).mp s.property)⟩

/-- A 62-wire counterexample would need a genuine non-clause join inside the prefix. -/
theorem needs_nonclause_join (xs : List (Set A)) (hlen : xs.length ≤ 62) (hc : legal xs) {a b}
    (ha : a ∈ inputs ∪ (↑xs.toFinset : Set (Set A))) (hb : b ∈ inputs ∪ (↑xs.toFinset : Set (Set A)))
    (eqn : a ∩ b = target) :
    ∃ (k : Nat) (g : Set A), xs[k]? = some g ∧ ¬primeTest g ∧
      (∃ u ∈ inputs ∪ (↑(xs.take k).toFinset : Set (Set A)), ∃ v ∈ inputs ∪ (↑(xs.take k).toFinset : Set (Set A)), g = u ∪ v) ∧
      ¬ (∃ u ∈ inputs ∪ (↑(xs.take k).toFinset : Set (Set A)), ∃ v ∈ inputs ∪ (↑(xs.take k).toFinset : Set (Set A)), g = u ∩ v) := by
  classical
  have no : ¬layered xs := fun hl => (by have := shared_clause_floor xs hl ha hb eqn; omega)
  unfold layered at no
  push Not at no
  obtain ⟨k,g,hg,np,nm⟩ := no
  have nmeet : ¬ (∃ u ∈ inputs ∪ (↑(xs.take k).toFinset : Set (Set A)), ∃ v ∈ inputs ∪ (↑(xs.take k).toFinset : Set (Set A)), g = u ∩ v) := by
    rintro ⟨u,hu,v,hv,he⟩
    exact nm u hu v hv he
  obtain ⟨u,hu,v,hv,hmeet | hjoin⟩ := hc k g hg
  · exact (nmeet ⟨u,hu,v,hv,hmeet⟩).elim
  · exact ⟨k,g,hg,np,⟨u,hu,v,hv,hjoin⟩,nmeet⟩

end Boundary18862
