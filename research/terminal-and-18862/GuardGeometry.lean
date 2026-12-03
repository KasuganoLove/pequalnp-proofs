import Mathlib

namespace GuardGeometry18862

abbrev V := Fin 13
abbrev inc (i j : V) : Prop := (i.val+j.val)%13 ∈ [0,1,3,9]

def star (i : V) := Finset.univ.filter (fun j : V => inc i j)
def neighbors (S : Finset V) := S.biUnion star

def cover (C D : Finset V) := ∀ p l, inc p l → p ∈ C ∨ l ∈ D
def independent (S T : Finset V) := ∀ p ∈ S, ∀ l ∈ T, ¬inc p l

theorem inc_symm (i j : V) : inc i j ↔ inc j i := by simp [inc,Nat.add_comm]
@[simp] theorem mem_star {i j : V} : j ∈ star i ↔ inc i j := by simp [star]
@[simp] theorem mem_neighbors {S : Finset V} {j : V} : j ∈ neighbors S ↔ ∃ i ∈ S, inc i j := by
  simp [neighbors]

theorem cover_comm {C D : Finset V} (h : cover C D) : cover D C :=
  fun p l hi => (h l p ((inc_symm p l).mp hi)).symm
theorem indep_comm {S T : Finset V} (h : independent S T) : independent T S :=
  fun p hp l hl hi => h l hl p hp ((inc_symm p l).mp hi)

private theorem degrees : ∀ i : V,(star i).card = 4 := by decide +kernel
private theorem common : ∀ i j : V, i ≠ j → (star i ∩ star j).card = 1 := by decide +kernel

theorem neighbor_card (S : Finset V) : (neighbors S).card ≤ S.card * 4 :=
  Finset.card_biUnion_le_card_mul S star 4 (fun i _ => (degrees i).le)

set_option maxHeartbeats 0 in
set_option maxRecDepth 20000 in
private theorem four_profile : ∀ S : Finset V, S.card = 4 →
    (neighbors S).card ≠ 12 ∧ ((neighbors S).card = 13 → ∃ v : V, S = star v) := by
  decide +kernel

/-- Unless four points are available, they cannot cover the pencil of an unselected point. -/
private theorem pencil {S : Finset V} {x : V} (absent : x ∉ S) (sub : star x ⊆ neighbors S) :
    4 ≤ S.card := by
  have unionEq : star x = S.biUnion (fun i => star x ∩ star i) := by
    rw [← Finset.inter_biUnion]
    exact (Finset.inter_eq_left.mpr sub).symm
  have bound : (S.biUnion (fun i => star x ∩ star i)).card ≤ S.card*1 :=
    Finset.card_biUnion_le_card_mul S _ 1 (fun i hi => (common x i (fun eqn => absent (eqn ▸ hi))).le)
  simpa only [←unionEq,degrees,Nat.mul_one] using bound

private theorem complement_neighborhood {S T : Finset V} (small : S.card < 4)
    (sep : independent S T) (dom : cover (neighbors T) (neighbors S)) : (neighbors T)ᶜ = S := by
  ext x
  constructor
  · intro hx
    by_contra missing
    have allLines : star x ⊆ neighbors S := by
      intro l hl
      exact (dom x l (mem_star.mp hl)).resolve_left (Finset.mem_compl.mp hx)
    exact (Nat.not_le_of_gt small) (pencil missing allLines)
  · intro hx
    apply Finset.mem_compl.mpr
    rintro h
    obtain ⟨l,hl,incL⟩ := mem_neighbors.mp h
    exact sep x hx l hl ((inc_symm l x).mp incL)

private theorem small_shore {S T : Finset V} (pos : 0 < S.card) (small : S.card ≤ 2)
    (sep : independent S T) (dom : cover (neighbors T) (neighbors S)) : 6 ≤ S.card + T.card := by
  by_contra! short
  by_cases tSmall : T.card < 4
  · have eq := congrArg Finset.card (complement_neighborhood tSmall (indep_comm sep) (cover_comm dom))
    rw [Finset.card_compl,Fintype.card_fin] at eq
    have := neighbor_card S
    omega
  · have tFour : T.card = 4 := by omega
    have eq := congrArg Finset.card (complement_neighborhood (by omega : S.card<4) sep dom)
    rw [Finset.card_compl,Fintype.card_fin] at eq
    have bound : (neighbors T).card ≤ 13 := (neighbors T).card_le_univ.trans_eq (Fintype.card_fin _)
    exact (four_profile T tFour).1 (by omega)

theorem mixed_size {S T : Finset V} (hs : S.Nonempty) (ht : T.Nonempty) (sep : independent S T)
    (dom : cover (neighbors T) (neighbors S)) : 6 ≤ S.card + T.card := by
  by_cases small : S.card ≤ 2
  · exact small_shore hs.card_pos small sep dom
  · by_cases other : T.card ≤ 2
    · simpa [Nat.add_comm] using small_shore ht.card_pos other (indep_comm sep) (cover_comm dom)
    · omega

/-- A point or line blocking set needs four vertices. At equality it is exactly a full pencil
    on the dual shore, or exactly a full line on the point shore. -/
theorem blocking {S : Finset V} (h : neighbors S = Finset.univ) :
    4 ≤ S.card ∧ (S.card = 4 → ∃ v : V, S = star v) := by
  have count : (neighbors S).card = 13 := by rw [h,Finset.card_univ,Fintype.card_fin]
  have bound := neighbor_card S
  exact ⟨by omega,fun hf => (four_profile S hf).2 count⟩

theorem mixed_sharp :
    independent ({1,3,9} : Finset V) {1,3,9} ∧
    cover (neighbors ({1,3,9} : Finset V)) (neighbors ({1,3,9} : Finset V)) := by
  constructor
  · simp [independent,inc]
  · change ∀ p l : Fin 13, (_ % 13 ∈ ([0,1,3,9] : List ℕ)) → _
    decide +kernel

set_option maxHeartbeats 0 in
set_option maxRecDepth 20000 in
/-- With points and lines both present, an independent set has at most ten vertices. -/
theorem mixed_independent_card {S T : Finset V} (spos : S.Nonempty) (tpos : T.Nonempty)
    (sep : independent S T) : S.card+T.card ≤ 10 := by
  have sub : T ⊆ (neighbors S)ᶜ := by
    intro l hl
    exact Finset.mem_compl.mpr (fun h => by obtain ⟨p,hp,hit⟩ := mem_neighbors.mp h; exact sep p hp l hl hit)
  have tpos' : 0 < ((neighbors S)ᶜ).card := Finset.card_pos.mpr (tpos.mono sub)
  have table : ∀ A : Finset V, 0 < A.card → 0 < ((neighbors A)ᶜ).card →
      A.card + ((neighbors A)ᶜ).card ≤ 10 := by decide +kernel
  exact (Nat.add_le_add_left (Finset.card_le_card sub) _).trans (table S spos.card_pos tpos')

end GuardGeometry18862
