import ColdFlag

namespace PlaneCoordinates2082
open ColdFlag2082

def reflect (k : Fin 26) : Fin 26 :=
  Fin.addCases (fun i : V => P i) (fun j : V => L (-j)) k

theorem reflect_point (i : V) : reflect (P i) = P i := by simp only [reflect,P,Fin.addCases_left]
theorem reflect_line (j : V) : reflect (L j) = L (-j) := by simp only [reflect,L,Fin.addCases_right]

def sigma : Equiv.Perm (Fin 26) := {
  toFun := reflect
  invFun := reflect
  left_inv := by
    intro k
    change Fin (13+13) at k
    cases k using Fin.addCases with
    | left i => change reflect (reflect (P i)) = P i; rw [reflect_point,reflect_point]
    | right j => change reflect (reflect (L j)) = L j; rw [reflect_line,reflect_line,neg_neg]
  right_inv := by
    intro k
    change Fin (13+13) at k
    cases k using Fin.addCases with
    | left i => change reflect (reflect (P i)) = P i; rw [reflect_point,reflect_point]
    | right j => change reflect (reflect (L j)) = L j; rw [reflect_line,reflect_line,neg_neg]
}

def sumTarget : Set Mask := {x | ∃ p l : V, (p.val+l.val)%13 ∈ [0,1,3,9] ∧
  x (P p) = true ∧ x (L l) = true}

theorem labels : ∀ p l : V, (p.val+l.val)%13 ∈ [0,1,3,9] ↔ incidence p (-l) := by
  unfold incidence
  decide +kernel

theorem transport_target (x : Mask) :
    (fun i => x (sigma i)) ∈ sumTarget ↔ x ∈ target := by
  constructor
  · rintro ⟨p,l,hi,hp,hl⟩
    exact ⟨p,-l,(labels p l).mp hi,by simpa [sigma,reflect_point] using hp,by simpa [sigma,reflect_line] using hl⟩
  · rintro ⟨p,l,hi,hp,hl⟩
    refine ⟨p,-l,(labels p (-l)).mpr (by simpa using hi),?_,?_⟩
    · simpa [sigma,reflect_point] using hp
    · simpa [sigma,reflect_line] using hl

end PlaneCoordinates2082
