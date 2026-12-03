import Boundary
import GuardGeometry

namespace Boundary18862.OrFactor

open GuardGeometry18862 (neighbors star cover independent)

/-- A single disjunction of raw point and line indicators. -/
def guard (C D : Finset V) : Set A :=
  {x | (∃ p ∈ C, x (pt p) = true) ∨ ∃ l ∈ D, x (ln l) = true}

def points (x : A) : Finset V := Finset.univ.filter (fun p => x (pt p) = true)
def lines (x : A) : Finset V := Finset.univ.filter (fun l => x (ln l) = true)

@[simp] theorem mem_points {x : A} {p : V} : p ∈ points x ↔ x (pt p) = true := by simp [points]
@[simp] theorem mem_lines {x : A} {l : V} : l ∈ lines x ↔ x (ln l) = true := by simp [lines]

private theorem layout_self (x : A) : layout ↑(points x) ↑(lines x) = x := by
  funext i
  change Fin (13+13) at i
  cases i using Fin.addCases with
  | left p => exact Bool.eq_iff_iff.mpr ((layout_pt ..).trans mem_points)
  | right l => exact Bool.eq_iff_iff.mpr ((layout_ln ..).trans mem_lines)

private theorem layout_mono {P L P' L' : Finset V} (hp : P ⊆ P') (hl : L ⊆ L') :
    below (layout ↑P ↑L) (layout ↑P' ↑L') := by
  intro i hi
  change Fin (13+13) at i
  cases i using Fin.addCases with
  | left p => exact (layout_pt ..).mpr (hp ((layout_pt ..).mp hi))
  | right l => exact (layout_ln ..).mpr (hl ((layout_ln ..).mp hi))

private theorem covered {C D : Finset V} {B : Set A} (eqn : guard C D ∩ B = target) : cover C D := by
  intro p l edge
  have high := edge_in (show Inc p l from edge)
  rw [←eqn] at high
  rcases high.1 with ⟨i,hi,lit⟩ | ⟨j,hj,lit⟩
  · have id : i=p := (layout_pt ..).mp lit
    exact Or.inl (id ▸ hi)
  · have id : j=l := (layout_ln ..).mp lit
    exact Or.inr (id ▸ hj)

private theorem independent_of_false {x : A} (miss : x ∉ target) : independent (points x) (lines x) :=
  fun i hi j hj edge => miss ⟨i,j,edge,mem_points.mp hi,mem_lines.mp hj⟩

/-- At each false positive of the other operand, its support has the guard's raw vertices
    as its exact open neighborhood on the opposite shores. -/
theorem neighborhood {C D : Finset V} {B : Set A} (up : upward B) (eqn : guard C D ∩ B = target)
    {x : A} (hit : x ∈ B) (miss : x ∉ target) :
    C = neighbors (lines x) ∧ D = neighbors (points x) := by
  have vc := covered eqn
  have no : x ∉ guard C D := fun hg => miss (eqn ▸ (show x ∈ guard C D ∩ B from ⟨hg,hit⟩))
  have edgeTruth : ∀ ⦃w⦄, w ∈ guard C D → w ∈ B → w ∈ target := by
    intro w hw hb
    rw [← eqn]
    exact ⟨hw,hb⟩
  have active : layout ↑(points x) ↑(lines x) ∈ B := by rwa [layout_self]
  constructor
  · ext p
    constructor
    · intro hp
      let y := layout (↑(insert p (points x)) : Set V) ↑(lines x)
      have yB : y ∈ B := up (layout_mono (Finset.subset_insert p _) (Finset.Subset.rfl : lines x ⊆ lines x)) active
      have yG : y ∈ guard C D := Or.inl ⟨p,hp,(layout_pt ..).mpr (Finset.mem_insert_self ..)⟩
      obtain ⟨i,l,il,hi,hl⟩ := edgeTruth yG yB
      have hl' : l ∈ lines x := (layout_ln ..).mp hl
      obtain rfl | was := Finset.mem_insert.mp ((layout_pt ..).mp hi)
      · exact GuardGeometry18862.mem_neighbors.mpr ⟨l,hl',(GuardGeometry18862.inc_symm _ _).mp il⟩
      · exact (miss ⟨i,l,il,mem_points.mp was,mem_lines.mp hl'⟩).elim
    · intro h
      obtain ⟨l,hl,lp⟩ := GuardGeometry18862.mem_neighbors.mp h
      exact (vc p l ((GuardGeometry18862.inc_symm l p).mp lp)).resolve_right
        (fun hd => no (Or.inr ⟨l,hd,mem_lines.mp hl⟩))
  · ext l
    constructor
    · intro hl
      let y := layout ↑(points x) (↑(insert l (lines x)) : Set V)
      have yB : y ∈ B := up (layout_mono (Finset.Subset.rfl : points x ⊆ points x) (Finset.subset_insert l _)) active
      have yG : y ∈ guard C D := Or.inr ⟨l,hl,(layout_ln ..).mpr (Finset.mem_insert_self ..)⟩
      obtain ⟨p,j,pj,hp,hj⟩ := edgeTruth yG yB
      have hp' : p ∈ points x := (layout_pt ..).mp hp
      obtain rfl | was := Finset.mem_insert.mp ((layout_ln ..).mp hj)
      · exact GuardGeometry18862.mem_neighbors.mpr ⟨p,hp',pj⟩
      · exact (miss ⟨p,j,pj,mem_points.mp hp',mem_lines.mp was⟩).elim
    · intro h
      obtain ⟨p,hp,pl⟩ := GuardGeometry18862.mem_neighbors.mp h
      exact (vc p l pl).resolve_left (fun hc => no (Or.inl ⟨p,hc,mem_points.mp hp⟩))

/-- A mixed raw OR guard forces every false positive of its partner to contain at least six
    active wires, including both points and lines. -/
theorem mixed_six {C D : Finset V} {B : Set A} (up : upward B) (eqn : guard C D ∩ B = target)
    (c : C.Nonempty) (d : D.Nonempty) {x : A} (hit : x ∈ B) (miss : x ∉ target) :
    (points x).Nonempty ∧ (lines x).Nonempty ∧ 6 ≤ (points x).card + (lines x).card := by
  obtain ⟨ec,ed⟩ := neighborhood up eqn hit miss
  have p : (points x).Nonempty := by
    obtain ⟨l,hl⟩ := d
    rw [ed] at hl
    obtain ⟨i,hi,_⟩ := GuardGeometry18862.mem_neighbors.mp hl
    exact ⟨i,hi⟩
  have l : (lines x).Nonempty := by
    obtain ⟨i,hi⟩ := c
    rw [ec] at hi
    obtain ⟨j,hj,_⟩ := GuardGeometry18862.mem_neighbors.mp hi
    exact ⟨j,hj⟩
  have dom := covered eqn
  rw [ec,ed] at dom
  exact ⟨p,l,GuardGeometry18862.mixed_size p l (independent_of_false miss) dom⟩

private theorem pure_univ {D : Finset V} (vc : cover ∅ D) : D = Finset.univ := by
  apply Finset.eq_univ_of_forall
  intro l
  let p : V := ⟨(13-l.val)%13, Nat.mod_lt _ (by decide)⟩
  have edge : GuardGeometry18862.inc p l := by
    change (((13-l.val)%13+l.val)%13 : ℕ) ∈ [0,1,3,9]
    have hl := l.isLt
    have : ((13-l.val)%13+l.val)%13=0 := by omega
    simp [this]
  exact (vc p l edge).resolve_left (Finset.notMem_empty _)

/-- A pure line guard must include all lines. False positives of the partner use points
    only and at cardinality four form a full projective line. -/
theorem pure_lines {D : Finset V} {B : Set A} (up : upward B) (eqn : guard ∅ D ∩ B = target)
    {x : A} (hit : x ∈ B) (miss : x ∉ target) :
    D = Finset.univ ∧ lines x = ∅ ∧ 4 ≤ (points x).card ∧
      ((points x).card = 4 → ∃ l, points x = star l) := by
  have all := pure_univ (covered eqn)
  have empty : lines x = ∅ := by
    apply Finset.eq_empty_iff_forall_notMem.mpr
    intro l hl
    have hg : x ∈ guard ∅ D := Or.inr ⟨l,all ▸ Finset.mem_univ _,mem_lines.mp hl⟩
    exact miss (eqn ▸ (show x ∈ guard ∅ D ∩ B from ⟨hg,hit⟩))
  obtain ⟨_,ed⟩ := neighborhood up eqn hit miss
  exact ⟨all,empty,GuardGeometry18862.blocking (ed.symm.trans all)⟩

theorem pure_points {C : Finset V} {B : Set A} (up : upward B) (eqn : guard C ∅ ∩ B = target)
    {x : A} (hit : x ∈ B) (miss : x ∉ target) :
    C = Finset.univ ∧ points x = ∅ ∧ 4 ≤ (lines x).card ∧
      ((lines x).card = 4 → ∃ p, lines x = star p) := by
  have all := pure_univ (GuardGeometry18862.cover_comm (covered eqn))
  have empty : points x = ∅ := by
    apply Finset.eq_empty_iff_forall_notMem.mpr
    intro p hp
    have hg : x ∈ guard C ∅ := Or.inl ⟨p,all ▸ Finset.mem_univ _,mem_points.mp hp⟩
    exact miss (eqn ▸ (show x ∈ guard C ∅ ∩ B from ⟨hg,hit⟩))
  obtain ⟨ec,_⟩ := neighborhood up eqn hit miss
  exact ⟨all,empty,GuardGeometry18862.blocking (ec.symm.trans all)⟩

/-- For a negative mask, the neighborhood and cover conditions characterize the existence of
    some monotone partner admitting that mask. This statement places no size bound on the partner. -/
theorem partner_iff {C D : Finset V} {x : A} (miss : x ∉ target) :
    (∃ B : Set A, upward B ∧ guard C D ∩ B = target ∧ x ∈ B) ↔
      cover C D ∧ C = neighbors (lines x) ∧ D = neighbors (points x) := by
  constructor
  · rintro ⟨B,up,eqn,hit⟩
    exact ⟨covered eqn, neighborhood up eqn hit miss⟩
  · rintro ⟨vc,hc,hd⟩
    let B : Set A := target ∪ {y | below x y}
    refine ⟨B,?_,?_,Or.inr (fun _ hx => hx)⟩
    · intro y z yz h
      rcases h with ⟨p,l,inc,yp,yl⟩ | xy
      · exact Or.inl ⟨p,l,inc,yz _ yp,yz _ yl⟩
      · exact Or.inr (fun k hk => yz k (xy k hk))
    · ext y
      constructor
      · rintro ⟨yes,inB⟩
        rcases inB with targetY | xy
        · exact targetY
        · rcases yes with ⟨p,pc,yp⟩ | ⟨l,ld,yl⟩
          · obtain ⟨l,lx,ip⟩ := GuardGeometry18862.mem_neighbors.mp (hc ▸ pc)
            exact ⟨p,l,(GuardGeometry18862.inc_symm l p).mp ip,yp,xy _ (mem_lines.mp lx)⟩
          · obtain ⟨p,px,pl⟩ := GuardGeometry18862.mem_neighbors.mp (hd ▸ ld)
            exact ⟨p,l,pl,xy _ (mem_points.mp px),yl⟩
      · rintro targetY
        obtain ⟨p,l,pl,yp,yl⟩ := targetY
        refine ⟨?_,Or.inl ⟨p,l,pl,yp,yl⟩⟩
        rcases vc p l pl with pc | ld
        · exact Or.inl ⟨p,pc,yp⟩
        · exact Or.inr ⟨l,ld,yl⟩

/-- Specialization to any wire in the literal posted prefix. -/
theorem posted_mixed {xs : List (Set A)} (legalXs : legal xs) {B : Set A}
    (wire : B ∈ inputs ∪ (↑xs.toFinset : Set (Set A))) {C D : Finset V}
    (c : C.Nonempty) (d : D.Nonempty) (eqn : guard C D ∩ B = target) {x : A}
    (hit : x ∈ B) (miss : x ∉ target) :
    C = neighbors (lines x) ∧ D = neighbors (points x) ∧ 6 ≤ (points x).card + (lines x).card := by
  have up := pool_up xs legalXs wire
  obtain ⟨hc,hd⟩ := neighborhood up eqn hit miss
  exact ⟨hc,hd,(mixed_six up eqn c d hit miss).2.2⟩

/-- When a mixed guard is essential, it involves at least sixteen distinct raw inputs. -/
theorem mixed_guard_size {C D : Finset V} {B : Set A} (up : upward B)
    (eqn : guard C D ∩ B = target) (c : C.Nonempty) (d : D.Nonempty) {x : A}
    (hit : x ∈ B) (miss : x ∉ target) : 16 ≤ C.card + D.card := by
  obtain ⟨hp,hl,_⟩ := mixed_six up eqn c d hit miss
  have no : x ∉ guard C D := fun hg => miss (eqn ▸ (show x ∈ guard C D ∩ B from ⟨hg,hit⟩))
  obtain ⟨p,onP⟩ := hp
  obtain ⟨l,onL⟩ := hl
  have pin : p ∈ Cᶜ := Finset.mem_compl.mpr (fun pc => no (Or.inl ⟨p,pc,mem_points.mp onP⟩))
  have lin : l ∈ Dᶜ := Finset.mem_compl.mpr (fun ld => no (Or.inr ⟨l,ld,mem_lines.mp onL⟩))
  have sep : independent Cᶜ Dᶜ := fun a ha b hb ab =>
    (covered eqn a b ab).elim (Finset.mem_compl.mp ha) (Finset.mem_compl.mp hb)
  have lim := GuardGeometry18862.mixed_independent_card ⟨p,pin⟩ ⟨l,lin⟩ sep
  rw [Finset.card_compl,Finset.card_compl,Fintype.card_fin] at lim
  omega

/-- Under a small certificate bound on the partner, the mixed terminal AND can be dropped. -/
theorem mixed_redundant {C D : Finset V} {B : Set A} (up : upward B)
    (eqn : guard C D ∩ B = target) (c : C.Nonempty) (d : D.Nonempty)
    (small : ∀ x ∈ B, ∃ y ∈ B, below y x ∧ (points y).card+(lines y).card ≤ 5) : B = target := by
  ext x
  constructor
  · intro hx
    obtain ⟨y,hy,sub,sz⟩ := small x hx
    by_cases yes : y ∈ target
    · obtain ⟨p,l,pl,yp,yl⟩ := yes
      exact ⟨p,l,pl,sub _ yp,sub _ yl⟩
    · have large := (mixed_six up eqn c d hy yes).2.2
      omega
  · intro hx
    rw [←eqn] at hx
    exact hx.2

end Boundary18862.OrFactor
