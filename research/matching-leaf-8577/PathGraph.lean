import GraphPadding

namespace Padding8577
abbrev newer (n : ℕ) : Fin (n+2) := (0 : Fin (n+1)).succ

def pathGraph {n : ℕ} (E : Finset (Edge n)) : Finset (Edge (n+2)) :=
  insert (0,newer n) (padded (padded E))

@[simp] theorem path_zero_zero {n : ℕ} (E : Finset (Edge n)) : ((0,0) : Edge (n+2)) ∈ pathGraph E := by
  simp [pathGraph]
@[simp] theorem path_zero_succ {n : ℕ} (E : Finset (Edge n)) (j : Fin (n+1)) :
    (0,j.succ)∈pathGraph E ↔ j=0 := by
  simp [pathGraph]
  change j.succ = (0 : Fin (n+1)).succ ↔ j=0
  exact Fin.succ_inj
@[simp] theorem path_succ_zero {n : ℕ} (E : Finset (Edge n)) (i : Fin (n+1)) :
    (i.succ,0)∉pathGraph E := by simp [pathGraph]
@[simp] theorem path_succ_succ {n : ℕ} (E : Finset (Edge n)) (i j : Fin (n+1)) :
    (i.succ,j.succ)∈pathGraph E ↔ (i,j)∈padded E := by simp [pathGraph]

@[simp] theorem path_card {n : ℕ} (E : Finset (Edge n)) : (pathGraph E).card=E.card+3 := by
  simp [pathGraph]

theorem path_squareFree {n : ℕ} {E : Finset (Edge n)} (h : SquareFree E) : SquareFree (pathGraph E) := by
  have core := padded_squareFree h
  intro a b c d hab hcd edges
  obtain ⟨hac,had,hbc,hbd⟩ := edges
  cases a using Fin.cases <;> cases b using Fin.cases <;>
    cases c using Fin.cases <;> cases d using Fin.cases <;>
    (try simp only [path_zero_succ,path_succ_succ] at *) <;>
    (try first | contradiction | (exfalso; solve_by_elim [path_succ_zero]) | (exfalso; solve_by_elim))
  all_goals first | (subst_vars; contradiction) | exact core _ _ _ _ (fun e => hab (congrArg _ e)) (fun e => hcd (congrArg _ e)) ⟨hac,had,hbc,hbd⟩

theorem path_match {n : ℕ} {E : Finset (Edge n)} {π : Equiv.Perm (Fin n)} (h : ∀i,(i,π i)∈E) :
    ∀i,(i,paddedPerm (paddedPerm π) i)∈pathGraph E := fun i =>
  Finset.mem_insert_of_mem (padded_match (padded_match h) i)

theorem path_leaf {n : ℕ} (E : Finset (Edge n)) (π : Equiv.Perm (Fin n)) :
    ∀i, (i,0)∈pathGraph E → paddedPerm (paddedPerm π) i=0 := by
  intro i; cases i using Fin.cases <;> simp [paddedPerm]

theorem restrict_point {n : ℕ} (x : Fin ((n+1)+(n+1)) → Bool) (i : Fin n) :
    restrictInput x (Fin.castAdd n i)=x (Fin.castAdd (n+1) i.succ) := by
  unfold restrictInput; apply congrArg x; ext; simp [src,i.isLt]

theorem restrict_line {n : ℕ} (x : Fin ((n+1)+(n+1)) → Bool) (i : Fin n) :
    restrictInput x (Fin.natAdd n i)=x (Fin.natAdd (n+1) i.succ) := by
  unfold restrictInput; apply congrArg x; ext; simp [src]; omega

theorem path_flag {n : ℕ} (E : Finset (Edge n)) (x : Fin ((n+2)+(n+2)) → Bool) :
    flag (pathGraph E) x ↔ flag E (restrictInput (restrictInput x)) ∨
      (x (Fin.castAdd (n+2) 0)=true ∧ (x (Fin.natAdd (n+2) 0)=true ∨ x (Fin.natAdd (n+2) (newer n))=true)) ∨
      (x (Fin.castAdd (n+2) (newer n))=true ∧ x (Fin.natAdd (n+2) (newer n))=true) := by
  have eqn : flag (pathGraph E) x ↔
      (x (Fin.castAdd _ 0)=true ∧ x (Fin.natAdd _ (newer n))=true) ∨ flag (padded (padded E)) x := by
    constructor
    · rintro ⟨a,b,mem,ha,hb⟩
      rcases Finset.mem_insert.mp mem with h|h
      · rcases Prod.mk.inj h with ⟨rfl,rfl⟩
        exact Or.inl ⟨ha,hb⟩
      · exact Or.inr ⟨a,b,h,ha,hb⟩
    · rintro (⟨ha,hb⟩ | ⟨a,b,h,ha,hb⟩)
      · exact ⟨0,newer n,Finset.mem_insert_self ..,ha,hb⟩
      · exact ⟨a,b,Finset.mem_insert_of_mem h,ha,hb⟩
  rw [eqn,padded_flag,padded_flag,restrict_point,restrict_line]
  tauto

end Padding8577
