import Mathlib

namespace AdaptiveLeaf33669

variable {α : Type*} [DecidableEq α]

def atNode (tree : List (List Bool × α)) (p : List Bool) : Option α :=
  (tree.find? (fun r => decide (r.1 = p))).map Prod.snd

def advance (tree : List (List Bool × α)) (S : Finset α) (p : List Bool) :=
  (atNode tree p).elim p (fun e => p ++ [decide (e ∈ S)])

def walk (tree : List (List Bool × α)) (S : Finset α) (p : List Bool) (steps : List ℕ) :=
  steps.foldl (fun a _ => advance tree S a) p

def forced (tree : List (List Bool × α)) (leaf : List Bool) (answer : Bool) :=
  ((tree.filter (fun t => (t.1 ++ [answer]).isPrefixOf leaf)).map Prod.snd).toFinset

omit [DecidableEq α] in
private theorem found_mem {tree : List (List Bool × α)} {p : List Bool} {e : α}
    (h : atNode tree p = some e) : (p,e) ∈ tree := by
  unfold atNode at h
  cases hx : tree.find? (fun r => decide (r.1 = p)) with
  | none => simp [hx] at h
  | some t =>
    have key : t.1 = p := of_decide_eq_true (List.find?_some (p := fun r : List Bool × α => decide (r.1 = p)) hx)
    have item : t.2 = e := by simpa [hx] using h
    have ht := List.mem_of_find?_eq_some hx
    rwa [← key, ← item, Prod.mk.eta]

private theorem prefix_walk (tree : List (List Bool × α)) (S : Finset α) (p : List Bool)
    (steps : List ℕ) : p <+: walk tree S p steps := by
  induction steps generalizing p with
  | nil => exact List.prefix_refl _
  | cons i steps ih =>
    change p <+: walk tree S (advance tree S p) steps
    have hp : p <+: advance tree S p := by
      unfold advance
      cases atNode tree p with
      | none => exact List.prefix_refl _
      | some e => exact ⟨_, rfl⟩
    exact hp.trans (ih _)

private theorem path_mem (tree : List (List Bool × α)) (leaf p : List Bool) (e : α) (b : Bool)
    (h : atNode tree p = some e) (hp : p ++ [b] <+: leaf) :
    e ∈ forced tree leaf b := by
  apply List.mem_toFinset.mpr
  exact List.mem_map.mpr ⟨(p,e), List.mem_filter.mpr ⟨found_mem h,
    List.isPrefixOf_iff_prefix.mpr hp⟩, rfl⟩

/-- Changing the probe mask away from the answers fixed by an observed leaf
    preserves that leaf, including repeated queries and early termination. -/
theorem walk_of_constraints (tree : List (List Bool × α)) (S T : Finset α)
    (p : List Bool) (steps : List ℕ) (leaf : List Bool)
    (actual : walk tree S p steps = leaf)
    (yes : forced tree leaf true ⊆ T) (no : Disjoint (forced tree leaf false) T) :
    walk tree T p steps = leaf := by
  induction steps generalizing p with
  | nil => exact actual
  | cons i steps ih =>
    change walk tree S (advance tree S p) steps = leaf at actual
    change walk tree T (advance tree T p) steps = leaf
    suffices same : advance tree T p = advance tree S p by
      rw [same]; exact ih _ actual
    have hp := prefix_walk tree S (advance tree S p) steps
    rw [actual] at hp
    cases h : atNode tree p with
    | none => simp [advance,h]
    | some e =>
      simp only [advance,h,Option.elim_some] at hp ⊢
      by_cases hs : e ∈ S
      · have mem := path_mem tree leaf p e true h (by simpa [hs] using hp)
        simp [hs,yes mem]
      · have mem := path_mem tree leaf p e false h (by simpa [hs] using hp)
        have hn := Finset.disjoint_left.mp no mem
        simp [hs,hn]

end AdaptiveLeaf33669
