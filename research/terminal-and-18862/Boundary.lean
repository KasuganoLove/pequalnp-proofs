import Mathlib

namespace Boundary18862

abbrev V := Fin 13
abbrev A := Fin 26 → Bool
def pt (v : V) : Fin 26 := v.castAdd 13
def ln (v : V) : Fin 26 := Fin.natAdd 13 v
def Inc (i j : V) : Prop := (i.val+j.val)%13 ∈ [0,1,3,9]
def target : Set A := {x | ∃ i j, Inc i j ∧ x (pt i) = true ∧ x (ln j) = true}

def below (x y : A) : Prop := ∀ k, x k = true → y k = true
def upward (g : Set A) : Prop := ∀ ⦃x y⦄, below x y → x ∈ g → y ∈ g

noncomputable def layout (s t : Set V) : A := by
  classical exact Fin.append (fun i => decide (i ∈ s)) (fun j => decide (j ∈ t))

@[simp] theorem layout_pt (s t : Set V) (i : V) : layout s t (pt i) = true ↔ i ∈ s := by
  classical simp [layout,pt]
@[simp] theorem layout_ln (s t : Set V) (i : V) : layout s t (ln i) = true ↔ i ∈ t := by
  classical simp only [layout,ln,Fin.append_right,decide_eq_true_eq]

def avoidL (s : Set V) : Set V := {j | ∀ i ∈ s, ¬ Inc i j}
def avoidP (t : Set V) : Set V := {i | ∀ j ∈ t, ¬ Inc i j}
def closeP (s : Set V) : Set V := avoidP (avoidL s)

theorem sub_close (s : Set V) : s ⊆ closeP s := fun _ hi _ hj => hj _ hi

theorem avoid_close (s : Set V) : avoidL (closeP s) = avoidL s := by
  ext j
  constructor
  · exact fun h i hi => h i (sub_close s hi)
  · exact fun h i hi => hi j h

noncomputable def edgeTest (i j : V) : A := layout {i} {j}
noncomputable def negative (s : Set V) : A := layout (closeP s) (avoidL s)

theorem negative_out (s : Set V) : negative s ∉ target := by
  rintro ⟨i,j,h,hi,hj⟩
  exact (layout_pt .. |>.mp hi) j ((layout_ln ..).mp hj) h

theorem edge_in {i j : V} (h : Inc i j) : edgeTest i j ∈ target :=
  ⟨i,j,h,(layout_pt ..).2 rfl,(layout_ln ..).2 rfl⟩

theorem positive_below {x : A} (hx : x ∈ target) :
    ∃ i j, Inc i j ∧ below (edgeTest i j) x := by
  obtain ⟨i,j,h,hi,hj⟩ := hx
  refine ⟨i,j,h,?_⟩
  intro k hk
  change Fin (13+13) at k
  cases k using Fin.addCases with
  | left u =>
    have hu : u = i := (layout_pt ..).mp hk
    simpa [hu,pt] using hi
  | right v =>
    have hv : v = j := (layout_ln ..).mp hk
    simpa [hv,ln] using hj

theorem negative_above {x : A} (hx : x ∉ target) :
    ∃ s : Set V, closeP s = s ∧ below x (negative s) := by
  let s : Set V := {i | x (pt i) = true}
  have h : closeP (closeP s) = closeP s := congrArg avoidP (avoid_close s)
  refine ⟨closeP s,h,?_⟩
  intro k hk
  change Fin (13+13) at k
  cases k using Fin.addCases with
  | left u =>
    apply (layout_pt ..).mpr
    rw [h]
    exact sub_close s hk
  | right v =>
    apply (layout_ln ..).mpr
    rw [avoid_close]
    exact fun i hi hij => hx ⟨i,v,hij,hi,hk⟩

theorem boundary_iff {g h : Set A} (hg : upward g) (hh : upward h) :
    g ∩ h = target ↔
    (∀ i j, Inc i j → edgeTest i j ∈ g ∧ edgeTest i j ∈ h) ∧
    (∀ s, closeP s = s → negative s ∉ g ∨ negative s ∉ h) := by
  classical
  constructor
  · intro e
    constructor
    · intro i j hij
      have t := edge_in hij
      rwa [← e] at t
    · intro s _
      have t := negative_out s
      rw [← e] at t
      exact not_and_or.mp t
  · rintro ⟨hp,hn⟩
    ext x
    constructor
    · intro hx
      by_contra hx'
      obtain ⟨s,hs,hxy⟩ := negative_above hx'
      rcases hn s hs with no | no
      · exact no (hg hxy hx.1)
      · exact no (hh hxy hx.2)
    · intro hx
      obtain ⟨i,j,hij,hxy⟩ := positive_below hx
      exact ⟨hg hxy (hp i j hij).1, hh hxy (hp i j hij).2⟩

def inputs : Set (Set A) := {∅, Set.univ} ∪ Set.range (fun k => {x : A | x k = true})

theorem inputs_up {a} (ha : a ∈ inputs) : upward a := by
  rcases ha with ((h|h)|⟨k,rfl⟩)
  · subst a; exact fun _ _ _ h => h.elim
  · have : a = Set.univ := h
    subst a; exact fun _ _ _ _ => Set.mem_univ _
  · exact fun _ _ h hk => h k hk

def legal (xs : List (Set A)) : Prop := by
  classical exact ∀ (k : Nat) (g : Set A), xs[k]? = some g →
    ∃ a ∈ inputs ∪ ↑(xs.take k).toFinset, ∃ b ∈ inputs ∪ ↑(xs.take k).toFinset,
      g = a ∩ b ∨ g = a ∪ b

theorem wires_up (xs : List (Set A)) (h : legal xs) (i : Nat) :
    ∀ g, xs[i]? = some g → upward g := by
  classical
  induction i using Nat.strong_induction_on with
  | ind i ih =>
    intro g hg
    obtain ⟨a,ha,b,hb,hg'⟩ := h i g hg
    have hu : ∀ z ∈ inputs ∪ (↑(xs.take i).toFinset : Set (Set A)), upward z := by
      intro z hz
      rcases hz with hbase | hprev
      · exact inputs_up hbase
      · have hm : z ∈ xs.take i := by simpa using hprev
        obtain ⟨j,hj⟩ := List.mem_iff_getElem?.mp hm
        have hlt : j < (xs.take i).length := (List.getElem?_eq_some_iff.mp hj).choose
        have hjlt : j < i := lt_of_lt_of_le hlt (by simp)
        rw [List.getElem?_take_of_lt hjlt] at hj
        exact ih j hjlt z hj
    rcases hg' with rfl | rfl
    · exact fun _ _ hxy hx => ⟨hu a ha hxy hx.1,hu b hb hxy hx.2⟩
    · exact fun _ _ hxy hx => hx.elim (fun t => Or.inl (hu a ha hxy t)) (fun t => Or.inr (hu b hb hxy t))

theorem pool_up (xs : List (Set A)) (h : legal xs) {g}
    (hg : g ∈ inputs ∪ (↑xs.toFinset : Set (Set A))) : upward g := by
  rcases hg with hb|hw
  · exact inputs_up hb
  · obtain ⟨i,hi⟩ := List.mem_iff_getElem?.mp (List.mem_toFinset.mp hw)
    exact wires_up xs h i g hi

theorem posted_pair (xs : List (Set A)) (h : legal xs) {a b}
    (ha : a ∈ inputs ∪ (↑xs.toFinset : Set (Set A)))
    (hb : b ∈ inputs ∪ (↑xs.toFinset : Set (Set A))) :
    a ∩ b = target ↔
    (∀ i j, Inc i j → edgeTest i j ∈ a ∧ edgeTest i j ∈ b) ∧
    (∀ s, closeP s = s → negative s ∉ a ∨ negative s ∉ b) :=
  boundary_iff (pool_up xs h ha) (pool_up xs h hb)

end Boundary18862
