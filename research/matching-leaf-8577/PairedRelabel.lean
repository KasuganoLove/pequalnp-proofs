import PairedCycle

namespace Pendant8577

open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity PEqualNP.TopForm
open PEqualNP.Outside.L_meta_10438

/-- Independently permute the two shores. -/
def renamed {n} (E : Edges n) (r c : Equiv.Perm (Fin n)) : Edges n :=
  E.image (fun e => (r e.1,c e.2))

@[simp] theorem renamed_card {n} (E : Edges n) (r c : Equiv.Perm (Fin n)) :
    (renamed E r c).card = E.card := Finset.card_image_of_injective _
      (fun _ _ h => Prod.ext (r.injective (congrArg Prod.fst h)) (c.injective (congrArg Prod.snd h)))

theorem unrename {n} (E : Edges n) (r c : Equiv.Perm (Fin n)) (s : ℕ)
    (small : HasCircuitSize (n+n) (graph (renamed E r c)) s) : HasCircuitSize (n+n) (graph E) s := by
  let π : Fin (n+n) → Fin (n+n) := Fin.addCases (fun i => (r.symm i).castAdd n) (fun j => Fin.natAdd n (c.symm j))
  have physical := Path.relabel_size π _ _ small
  have agree : (fun x => graph (renamed E r c) (x ∘ π)) = graph E := by
    funext x
    apply Bool.eq_iff_iff.mpr
    simp only [graph,value,decide_eq_true_eq,Function.comp_apply,π,Fin.addCases_left,Fin.addCases_right]
    constructor
    · rintro ⟨i,j,he,pi,lj⟩
      obtain ⟨⟨a,b⟩,ab,e⟩ := Finset.mem_image.mp he
      obtain ⟨rfl,rfl⟩ := Prod.mk.inj e
      exact ⟨a,b,ab,by simpa only [Equiv.symm_apply_apply] using pi,by simpa only [Equiv.symm_apply_apply] using lj⟩
    · rintro ⟨i,j,he,pi,lj⟩
      exact ⟨r i,c j,Finset.mem_image.mpr ⟨(i,j),he,rfl⟩,by simpa only [Equiv.symm_apply_apply] using pi,
        by simpa only [Equiv.symm_apply_apply] using lj⟩
  rw [agree] at physical
  exact physical

theorem arbitrary_labels {n : ℕ} {E : Edges n} (member : Family n E) (r c : Equiv.Perm (Fin n))
    (s : ℕ) (small : HasCircuitSize (n+n) (graph (renamed E r c)) s) :
    (renamed E r c).card+n ≤ s+1 := by
  simpa only [renamed_card] using family_budget member s (unrename E r c s small)

/-- A graph on the literal 8577 input ordering may use any two bijections for its row and
    column names. An AO2 circuit is sufficient, with no extra condition on its output. -/
theorem posted_any_label {n : ℕ} {F : Edges n} (iso : ∃ E, Family n E ∧
    ∃ r c : Equiv.Perm (Fin n), F=renamed E r c) (C : Circuit) (ao : IsAO2 (n+n) C)
    (comp : ∀ x : Fin (n+n) → Bool, circuitFun (n+n) C x = decide (∃ i j, (i,j)∈F ∧
        x (Fin.castAdd n i)=true ∧ x (Fin.natAdd n j)=true)) : F.card+n ≤ C.size+1 := by
  obtain ⟨E,member,r,c,rfl⟩ := iso
  apply arbitrary_labels member r c C.size
  refine ⟨C,?_,le_rfl,comp⟩
  intro g hg
  refine ⟨?_,(ao.2.2 g hg).le⟩
  rcases ao.1 g hg with hand|hor
  · simp [hand]
  · simp [hor]

end Pendant8577
