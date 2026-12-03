import PairedRelabel

namespace Pendant8577
open PEqualNP.MetaComplexity

def cut {n : ℕ} (F : Edges (n+1)) (r c : Equiv.Perm (Fin (n+1))) : Edges n :=
  Finset.univ.filter fun e => (r e.1.castSucc,c e.2.castSucc) ∈ F

private theorem internal {n} {E : Edges n} (rev : Bool) (v i j : Fin n) :
    (i.castSucc,j.castSucc) ∈ grow E rev v ↔ (i,j) ∈ E := by
  have embedded : (i.castSucc,j.castSucc) ∈ E.image embed ↔ (i,j) ∈ E := by
    constructor
    · intro h
      obtain ⟨⟨a,b⟩,mem,eqn⟩ := Finset.mem_image.mp h
      have eq : (a,b)=(i,j) := Prod.ext (Fin.castSucc_injective _ (congrArg Prod.fst eqn))
        (Fin.castSucc_injective _ (congrArg Prod.snd eqn))
      exact eq ▸ mem
    · exact Finset.mem_image_of_mem embed
  cases rev <;> simpa [grow,fresh,link,Prod.mk.injEq,Fin.castSucc_ne_last] using embedded

private theorem in_row_arm {n} (E : Edges n) (rev : Bool) (v i : Fin n) :
    (i.castSucc,Fin.last n) ∈ grow E rev v ↔ rev=false ∧ i=v := by
  have missing : (i.castSucc,Fin.last n) ∉ E.image embed := by
    intro h
    obtain ⟨e,_,eqn⟩ := Finset.mem_image.mp h
    exact Fin.castSucc_ne_last _ (congrArg Prod.snd eqn)
  cases rev <;> simp [grow,fresh,link,Prod.mk.injEq,missing,Fin.castSucc_ne_last]

private theorem in_col_arm {n} (E : Edges n) (rev : Bool) (v j : Fin n) :
    (Fin.last n,j.castSucc) ∈ grow E rev v ↔ rev=true ∧ j=v := by
  have missing : (Fin.last n,j.castSucc) ∉ E.image embed := by
    intro h
    obtain ⟨e,_,eqn⟩ := Finset.mem_image.mp h
    exact Fin.castSucc_ne_last _ (congrArg Prod.fst eqn)
  cases rev <;> simp [grow,fresh,link,Prod.mk.injEq,missing,Fin.castSucc_ne_last,(Fin.castSucc_ne_last v).symm]

/-- Delete an existing pendant pair, with arbitrary names on the input banks. The two chosen
    permutations name the deleted row and column last. Besides their matching edge, exactly
    one old vertex is adjacent to the pair, on the side determined by `rev`. -/
theorem peel_existing {n} (F : Edges (n+1)) (r c : Equiv.Perm (Fin (n+1))) (rev : Bool) (v : Fin n)
    (survives : (cut F r c).Nonempty) (paired : (r (Fin.last n),c (Fin.last n)) ∈ F)
    (rowArm : ∀ i : Fin n, (r i.castSucc,c (Fin.last n))∈F ↔ rev=false ∧ i=v)
    (colArm : ∀ j : Fin n, (r (Fin.last n),c j.castSucc)∈F ↔ rev=true ∧ j=v)
    (s : ℕ) (small : HasCircuitSize ((n+1)+(n+1)) (graph F) s) :
    ∃ t, t+3 ≤ s ∧ HasCircuitSize (n+n) (graph (cut F r c)) t := by
  let E := cut F r c
  have eqCells : ∀ i j : Fin (n+1), (r i,c j)∈F ↔ (i,j)∈grow E rev v := by
    intro i j
    cases i using Fin.lastCases with
    | last =>
      cases j using Fin.lastCases with
      | last => exact iff_of_true paired (Finset.mem_insert_self ..)
      | cast j => exact (colArm j).trans (in_col_arm E rev v j).symm
    | cast i =>
      cases j using Fin.lastCases with
      | last => exact (rowArm i).trans (in_row_arm E rev v i).symm
      | cast j =>
        rw [internal]
        simp [E,cut]
  have eqF : renamed (grow E rev v) r c = F := by
    ext ⟨a,b⟩
    constructor
    · intro h
      obtain ⟨⟨i,j⟩,hi,eqn⟩ := Finset.mem_image.mp h
      exact eqn ▸ (eqCells i j).mpr hi
    · intro h
      refine Finset.mem_image.mpr ⟨(r.symm a,c.symm b),(eqCells _ _).mp (by simpa using h),?_⟩
      simp
  rw [←eqF] at small
  exact refund E survives rev v s (unrename _ r c s small)

end Pendant8577
