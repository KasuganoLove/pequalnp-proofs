import OrFactor

namespace Boundary18862.OrFactor

open GuardGeometry18862 (neighbors star independent)

private theorem supported (S T : Finset V) : points (layout ↑S ↑T) = S ∧ lines (layout ↑S ↑T) = T := by
  constructor
  · ext p
    exact mem_points.trans (layout_pt ..)
  · ext l
    exact mem_lines.trans (layout_ln ..)

private theorem misses {S T : Finset V} (ind : independent S T) : layout ↑S ↑T ∉ target := by
  rintro ⟨p,l,pl,hp,hl⟩
  exact ind p ((layout_pt ..).mp hp) l ((layout_ln ..).mp hl) pl

/-- In the unrestricted monotone factor model, a mixed raw clause and a six-vertex independent
    false positive can coexist. This witness specifies semantic factors only. -/
theorem six_attained : ∃ (C D : Finset V) (B : Set A) (x : A),
    C.Nonempty ∧ D.Nonempty ∧ upward B ∧ guard C D ∩ B = target ∧
    x ∈ B ∧ x ∉ target ∧ (points x).card = 3 ∧ (lines x).card = 3 := by
  let S : Finset V := {1,3,9}
  let N := neighbors S
  let x := layout ↑S ↑S
  have ind : independent S S := GuardGeometry18862.mixed_sharp.1
  have vc : GuardGeometry18862.cover N N := GuardGeometry18862.mixed_sharp.2
  have bad : x ∉ target := misses ind
  have h := supported S S
  have P : points x = S := h.1
  have L : lines x = S := h.2
  obtain ⟨B,up,eqn,ok⟩ := (partner_iff (C:=N) (D:=N) bad).mpr ⟨vc, by rw [L], by rw [P]⟩
  have npos : N.Nonempty := by decide +kernel
  have three : S.card=3 := by decide
  exact ⟨N,N,B,x,npos,npos,up,eqn,ok,bad,P ▸ three,L ▸ three⟩

/-- A full line of points attains the four-point threshold with the guard of all line inputs. -/
theorem four_attained : ∃ (B : Set A) (x : A), upward B ∧ guard ∅ Finset.univ ∩ B = target ∧
    x ∈ B ∧ x ∉ target ∧ (points x).card=4 ∧ lines x=∅ := by
  let S := star (0 : V)
  let x := layout (↑S : Set V) (↑(∅ : Finset V) : Set V)
  have hp : points x = S := (supported S ∅).1
  have hl : lines x = ∅ := (supported S ∅).2
  have bad : x ∉ target := misses (by intro _ _ l hl'; exact (Finset.notMem_empty l hl').elim : independent S ∅)
  have all : neighbors S = Finset.univ := by decide +kernel
  have factor := (partner_iff (C:=∅) (D:=Finset.univ) bad).mpr
    ⟨fun _ l _ => Or.inr (Finset.mem_univ l), by rw [hl]; rfl, by rw [hp,all]⟩
  obtain ⟨B,up,eqn,hit⟩ := factor
  have four : S.card=4 := by decide +kernel
  exact ⟨B,x,up,eqn,hit,bad,hp ▸ four,hl⟩

end Boundary18862.OrFactor
