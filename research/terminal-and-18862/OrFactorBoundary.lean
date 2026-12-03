import OrFactor

namespace Boundary18862.OrFactor

open GuardGeometry18862 (cover)

private theorem below_trans {x y z : A} (h : below x y) (g : below y z) : below x z :=
  fun k hk => g k (h k hk)

private theorem below_antisymm {x y : A} (h : below x y) (g : below y x) : x=y := by
  funext k
  exact Bool.eq_iff_iff.mpr ⟨h k,g k⟩

private theorem closed_antichain {s t : Set V} (hs : closeP s = s) (ht : closeP t = t)
    (h : below (negative s) (negative t)) : s = t := by
  apply Set.Subset.antisymm
  · intro p hp
    rw [← ht]
    apply (layout_pt ..).mp (h (pt p) ((layout_pt ..).mpr (sub_close s hp)))
  · intro p hp
    rw [← hs]
    intro l hl edge
    have larger : l ∈ avoidL t := (layout_ln ..).mp (h (ln l) ((layout_ln ..).mpr hl))
    exact larger p hp edge

private theorem maximal {s : Set V} (hs : closeP s = s) {y : A}
    (h : below (negative s) y) (negY : y ∉ target) : y = negative s := by
  obtain ⟨t,ht,up⟩ := negative_above negY
  obtain rfl := closed_antichain hs ht (below_trans h up)
  exact below_antisymm up h

noncomputable def outside (C D : Finset V) := layout (↑Cᶜ : Set V) (↑Dᶜ : Set V)

private theorem not_guard_iff {C D : Finset V} {x : A} : x ∉ guard C D ↔ below x (outside C D) := by
  constructor
  · intro no k hk
    change Fin (13+13) at k
    cases k using Fin.addCases with
    | left p => exact (layout_pt ..).mpr (Finset.mem_compl.mpr (fun hp => no (Or.inl ⟨p,hp,hk⟩)))
    | right l => exact (layout_ln ..).mpr (Finset.mem_compl.mpr (fun hl => no (Or.inr ⟨l,hl,hk⟩)))
  · intro le hit
    rcases hit with ⟨p,hp,on⟩ | ⟨l,hl,on⟩
    · exact Finset.mem_compl.mp ((layout_pt ..).mp (le (pt p) on)) hp
    · exact Finset.mem_compl.mp ((layout_ln ..).mp (le (ln l) on)) hl

private theorem outside_not_target {C D : Finset V} {B : Set A} (eqn : guard C D ∩ B = target) :
    outside C D ∉ target := by
  intro h
  rw [← eqn] at h
  exact (not_guard_iff.mpr (fun _ hk => hk)) h.1

noncomputable def boundaryGuard (s : Set V) : Set A :=
  guard (points (negative s))ᶜ (lines (negative s))ᶜ

private theorem barrier {s : Set V} {x : A} : x ∉ boundaryGuard s ↔ below x (negative s) := by
  rw [boundaryGuard,not_guard_iff]
  have eqn : outside (points (negative s))ᶜ (lines (negative s))ᶜ = negative s := by
    unfold outside
    rw [compl_compl,compl_compl]
    funext k
    change Fin (13+13) at k
    cases k using Fin.addCases with
    | left p => exact Bool.eq_iff_iff.mpr ((layout_pt ..).trans mem_points)
    | right l => exact Bool.eq_iff_iff.mpr ((layout_ln ..).trans mem_lines)
  rw [eqn]

private theorem guard_up (C D : Finset V) : upward (guard C D) := by
  intro x y sub h
  rcases h with ⟨p,pc,on⟩ | ⟨l,ld,on⟩
  · exact Or.inl ⟨p,pc,sub _ on⟩
  · exact Or.inr ⟨l,ld,sub _ on⟩

/-- If the terminal raw clause changes the monotone partner, its complement is a maximal
    negative mask and the partner accepts exactly that one maximal negative. -/
theorem unique_exception {C D : Finset V} {B : Set A} (up : upward B) (eqn : guard C D ∩ B = target)
    (essential : B ≠ target) : ∃ s : Set V, closeP s=s ∧ outside C D=negative s ∧
      C=(points (negative s))ᶜ ∧ D=(lines (negative s))ᶜ ∧ negative s ∈ B ∧
      ∀ t : Set V, closeP t=t → (negative t ∈ B ↔ t=s) := by
  classical
  have sub : target ⊆ B := by rw [← eqn]; exact Set.inter_subset_right
  obtain ⟨x,yes,miss⟩ := Set.not_subset.mp (show ¬ B ⊆ target from fun h => essential (Set.Subset.antisymm h sub))
  obtain ⟨s,closed,le⟩ := negative_above miss
  have active := up le yes
  have noGuard (t : Set V) (ht : negative t ∈ B) : negative t ∉ guard C D :=
    fun hg => negative_out t (eqn ▸ (show negative t ∈ guard C D ∩ B from ⟨hg,ht⟩))
  have same := maximal closed (not_guard_iff.mp (noGuard s active)) (outside_not_target eqn)
  refine ⟨s,closed,same,?_,?_,active,?_⟩
  · rw [← same]
    ext p
    simp [outside, mem_points, layout_pt]
  · rw [← same]
    ext l
    simp [outside, mem_lines, layout_ln]
  · intro t ht
    constructor
    · intro accepted
      have h := not_guard_iff.mp (noGuard t accepted)
      rw [same] at h
      exact closed_antichain ht closed h
    · rintro rfl
      exact active

/-- Conversely one raw clause repairs an arbitrary monotone partner on the omitted
    maximal negative whenever the partner meets all other boundary tests. -/
theorem repair_iff (s : Set V) (closed : closeP s=s) {B : Set A} (up : upward B) :
    boundaryGuard s ∩ B = target ↔ (∀ i j, Inc i j → edgeTest i j ∈ B) ∧
      ∀ t : Set V, closeP t=t → t≠s → negative t ∉ B := by
  classical
  have guardUp : upward (boundaryGuard s) := guard_up _ _
  have pos {i j} (inc : Inc i j) : edgeTest i j ∈ boundaryGuard s := by
    by_contra ng
    have h := barrier.mp ng
    have jp : edgeTest i j (pt i) = true := (layout_pt ..).mpr rfl
    have jl : edgeTest i j (ln j) = true := (layout_ln ..).mpr rfl
    exact negative_out s ⟨i,j,inc,h _ jp,h _ jl⟩
  have except (t : Set V) (ht : closeP t=t) : negative t ∉ boundaryGuard s ↔ t=s := by
    rw [barrier]
    exact ⟨closed_antichain ht closed, by rintro rfl; exact fun _ hk => hk⟩
  rw [boundary_iff guardUp up]
  constructor
  · rintro ⟨hit,miss⟩
    refine ⟨fun i j e => (hit i j e).2,?_⟩
    intro t ht ne
    exact (miss t ht).resolve_left (fun h => ne ((except t ht).mp h))
  · rintro ⟨hit,miss⟩
    refine ⟨fun i j e => ⟨pos e,hit i j e⟩,?_⟩
    intro t ht
    by_cases eqn : t=s
    · exact Or.inl ((except t ht).mpr eqn)
    · exact Or.inr (miss t ht eqn)

/-- Exact reduction for an essential terminal raw clause in the posted straight-line prefix.
    Both operands are required to be present in that very same prefix. -/
theorem posted_or_terminal_iff (xs : List (Set A)) (ok : legal xs) :
    let pool := inputs ∪ (↑xs.toFinset : Set (Set A))
    (∃ (C D : Finset V), guard C D ∈ pool ∧ ∃ B ∈ pool, B≠target ∧ guard C D ∩ B=target) ↔
      ∃ s : Set V, closeP s=s ∧ boundaryGuard s ∈ pool ∧ ∃ B ∈ pool, negative s ∈ B ∧
        (∀ i j, Inc i j → edgeTest i j ∈ B) ∧
        (∀ t : Set V, closeP t=t → t≠s → negative t ∉ B) := by
  classical
  intro pool
  constructor
  · rintro ⟨C,D,installed,B,wire,ne,eqn⟩
    have up := pool_up xs ok wire
    obtain ⟨s,closed,_,rawP,rawL,active,_⟩ := unique_exception up eqn ne
    have form : guard C D = boundaryGuard s := by rw [rawP,rawL]; rfl
    rw [form] at eqn installed
    exact ⟨s,closed,installed,B,wire,active,(repair_iff s closed up).mp eqn⟩
  · rintro ⟨s,closed,installed,B,wire,active,good⟩
    refine ⟨(points (negative s))ᶜ,(lines (negative s))ᶜ,installed,B,wire,?_,
      (repair_iff s closed (pool_up xs ok wire)).mpr good⟩
    exact fun eqn => negative_out s (eqn ▸ active)

end Boundary18862.OrFactor
