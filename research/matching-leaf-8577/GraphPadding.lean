import PEqualNP.Defs

namespace Padding8577

abbrev Edge (n : ℕ) := Fin n × Fin n

def SquareFree {n : ℕ} (E : Finset (Edge n)) : Prop :=
  ∀ p q l k, p≠q → l≠k → ¬((p,l) ∈ E ∧ (p,k) ∈ E ∧ (q,l) ∈ E ∧ (q,k) ∈ E)
def flag {n : ℕ} (E : Finset (Edge n)) (x : Fin (n+n) → Bool) : Prop :=
  ∃ p l, (p,l)∈E ∧ x (Fin.castAdd n p)=true ∧ x (Fin.natAdd n l)=true

private def emb (n : ℕ) : Edge n ↪ Edge (n+1) :=
  Function.Embedding.prodMap (Fin.succEmb n) (Fin.succEmb n)
def padded {n : ℕ} (E : Finset (Edge n)) : Finset (Edge (n+1)) :=
  insert (0,0) (E.map (emb n))

@[simp] theorem mem_padded {n : ℕ} (E : Finset (Edge n)) (a b : Fin (n+1)) :
    (a,b)∈padded E ↔ (a=0 ∧ b=0) ∨ ∃ p l, (p,l)∈E ∧ p.succ=a ∧ l.succ=b := by
  simp [padded,emb,Prod.ext_iff,Finset.mem_map]

@[simp] theorem mem_succ {n : ℕ} (E : Finset (Edge n)) (p l : Fin n) :
    (p.succ,l.succ)∈padded E ↔ (p,l)∈E := by simp

@[simp] theorem padded_card {n : ℕ} (E : Finset (Edge n)) :
    (padded E).card=E.card+1 := by
  have hole : ((0,0) : Edge (n+1)) ∉ E.map (emb n) := by
    simp [emb,Finset.mem_map,Prod.ext_iff]
  simp [padded,hole]

theorem padded_leaf {n : ℕ} (E : Finset (Edge n)) :
    ∀ j, ((0 : Fin (n+1)),j) ∈ padded E → j=0 := by simp

theorem padded_squareFree {n : ℕ} {E : Finset (Edge n)} (no : SquareFree E) : SquareFree (padded E) := by
  intro a b c d hab hcd edges
  obtain ⟨hac,had,hbc,hbd⟩ := edges
  cases a using Fin.cases <;> cases b using Fin.cases <;>
    cases c using Fin.cases <;> cases d using Fin.cases <;> simp_all
  exact no _ _ _ _ hab hcd ⟨hac,had,hbc,hbd⟩

def paddedPerm {n : ℕ} (π : Equiv.Perm (Fin n)) : Equiv.Perm (Fin (n+1)) where
  toFun := Fin.cases 0 (fun p => (π p).succ)
  invFun := Fin.cases 0 (fun p => (π.symm p).succ)
  left_inv := by intro i; cases i using Fin.cases <;> simp
  right_inv := by intro i; cases i using Fin.cases <;> simp

theorem padded_match {n : ℕ} {E : Finset (Edge n)} {π : Equiv.Perm (Fin n)}
    (h : ∀i, (i,π i)∈E) : ∀i, (i,paddedPerm π i)∈padded E := by
  intro i
  cases i using Fin.cases <;> simp [paddedPerm,h]

def src (n w : ℕ) : ℕ := if w<n then w+1 else w+2

def restrictInput {n : ℕ} (x : Fin ((n+1)+(n+1)) → Bool) (i : Fin (n+n)) : Bool :=
  x ⟨src n i.val,by have := i.isLt; unfold src; split <;> omega⟩

theorem padded_flag {n : ℕ} (E : Finset (Edge n)) (x : Fin ((n+1)+(n+1)) → Bool) :
    flag (padded E) x ↔ flag E (restrictInput x) ∨
      (x (Fin.castAdd (n+1) 0)=true ∧ x (Fin.natAdd (n+1) 0)=true) := by
  have point (p : Fin n) : restrictInput x (Fin.castAdd n p)= x (Fin.castAdd (n+1) p.succ) := by
    unfold restrictInput; apply congrArg x; ext; simp [src,p.isLt]
  have line (l : Fin n) : restrictInput x (Fin.natAdd n l)=x (Fin.natAdd (n+1) l.succ) := by
    unfold restrictInput; apply congrArg x; ext; simp [src]; omega
  constructor
  · rintro ⟨a,b,h,ha,hb⟩
    rcases (mem_padded _ _ _).mp h with ⟨rfl,rfl⟩ | ⟨p,l,hp,rfl,rfl⟩
    · exact Or.inr ⟨ha,hb⟩
    · exact Or.inl ⟨p,l,hp,(point p).trans ha,(line l).trans hb⟩
  · rintro (⟨p,l,hp,ha,hb⟩ | ⟨ha,hb⟩)
    · exact ⟨p.succ,l.succ,(mem_succ _ _ _).mpr hp,(point p).symm.trans ha,(line l).symm.trans hb⟩
    · exact ⟨0,0,by simp,ha,hb⟩
end Padding8577
