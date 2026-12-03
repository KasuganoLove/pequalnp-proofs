import Transcript

namespace AdaptiveLeaf33669

variable {α : Type*} [DecidableEq α]

omit [DecidableEq α] in
private theorem found_at_unique_key {tree : List (List Bool × α)} {p : List Bool} {e : α}
    (unique : (tree.map Prod.fst).Nodup) (item : (p,e) ∈ tree) : atNode tree p = some e := by
  induction tree with
  | nil => simp at item
  | cons t tree ih =>
    rcases List.mem_cons.mp item with same | later
    · subst t
      simp [atNode, List.find?_cons]
    · have nd := List.nodup_cons.mp (show (t.1 :: tree.map Prod.fst).Nodup from unique)
      have diff : t.1 ≠ p := fun eqn => nd.1 (eqn ▸ List.mem_map.mpr ⟨(p,e), later, rfl⟩)
      simpa [atNode, List.find?_cons, diff] using ih nd.2 later

private theorem prefix_before_or_at {q p : List Bool} {b : Bool} (h : q <+: p ++ [b]) :
    q <+: p ∨ q = p ++ [b] := by
  obtain ⟨tail,eqn⟩ := h
  by_cases endHere : tail = []
  · exact Or.inr (by simpa [endHere] using eqn)
  · apply Or.inl
    refine ⟨tail.dropLast,?_⟩
    simpa [List.dropLast_append_of_ne_nil endHere] using congrArg List.dropLast eqn

private def agrees (tree : List (List Bool × α)) (S : Finset α) (p : List Bool) : Prop :=
  ∀ q e, (q,e) ∈ tree → ∀ b, q ++ [b] <+: p → decide (e ∈ S) = b

private theorem agrees_advance (tree : List (List Bool × α))
    (unique : (tree.map Prod.fst).Nodup) (S : Finset α) {p : List Bool}
    (valid : agrees tree S p) : agrees tree S (advance tree S p) := by
  intro q e item b hp
  cases hn : atNode tree p with
  | none => exact valid q e item b (by simpa [advance, hn] using hp)
  | some t =>
    have later : q ++ [b] <+: p ++ [decide (t ∈ S)] := by simpa [advance, hn] using hp
    rcases prefix_before_or_at later with early | last
    · exact valid q e item b early
    · obtain ⟨rfl,bs⟩ := List.append_inj' last (by simp)
      have te := found_at_unique_key unique item
      rw [hn] at te
      cases Option.some.inj te
      simpa using bs.symm

private theorem agrees_walk (tree : List (List Bool × α))
    (unique : (tree.map Prod.fst).Nodup) (S : Finset α) (p : List Bool) (steps : List ℕ)
    (valid : agrees tree S p) : agrees tree S (walk tree S p steps) := by
  induction steps generalizing p with
  | nil => exact valid
  | cons j steps ih => exact ih _ (agrees_advance tree unique S valid)

private theorem forced_value (tree : List (List Bool × α)) (S : Finset α) (leaf : List Bool)
    (valid : agrees tree S leaf) {e : α} {b : Bool} (mem : e ∈ forced tree leaf b) : decide (e ∈ S) = b := by
  obtain ⟨⟨p,t⟩, h, rfl⟩ := List.mem_map.mp (List.mem_toFinset.mp mem)
  obtain ⟨item, path⟩ := List.mem_filter.mp h
  exact valid p t item b (List.isPrefixOf_iff_prefix.mp path)

/-- Every positive and negative query along an actual walk from the root agrees with its mask. -/
theorem constraints_of_walk (tree : List (List Bool × α)) (unique : (tree.map Prod.fst).Nodup)
    (S : Finset α) (steps : List ℕ) (leaf : List Bool) (actual : walk tree S [] steps = leaf) :
    forced tree leaf true ⊆ S ∧ Disjoint (forced tree leaf false) S := by
  have root : agrees tree S [] := by
    intro q e item b h
    simpa using h
  have valid : agrees tree S leaf := actual ▸ agrees_walk tree unique S [] steps root
  refine ⟨fun _ mem => of_decide_eq_true (forced_value tree S leaf valid mem),
    Finset.disjoint_left.mpr (fun _ mem => of_decide_eq_false (forced_value tree S leaf valid mem))⟩

/-- For a reachable transcript, imposing exactly its positive and negative queries
    characterizes every mask arriving there, for any fixed number of walk steps. -/
theorem walk_iff_constraints (tree : List (List Bool × α)) (unique : (tree.map Prod.fst).Nodup)
    (S T : Finset α) (steps : List ℕ) (leaf : List Bool) (reached : walk tree S [] steps = leaf) :
    walk tree T [] steps = leaf ↔ forced tree leaf true ⊆ T ∧ Disjoint (forced tree leaf false) T :=
  ⟨constraints_of_walk tree unique T steps leaf,
    fun ⟨yes,no⟩ => walk_of_constraints tree S T [] steps leaf reached yes no⟩

end AdaptiveLeaf33669
