import PendantPair

namespace Pendant8577

open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity PEqualNP.TopForm
open PEqualNP.Outside.L_meta_10438

private def succV {n : ℕ} (hn : 0<n) (i : Fin n) : Fin n := ⟨(i.val+1)%n,Nat.mod_lt _ hn⟩

def cycle (n : ℕ) (hn : 0<n) : Edges n :=
  Finset.univ.image (fun i : Fin n => (i,i)) ∪ Finset.univ.image (fun i : Fin n => (succV hn i,i))

private theorem succ_val {n} (hn : 0<n) (i : Fin n) : (succV hn i).val = if i.val+1=n then 0 else i.val+1 := by
  by_cases h : i.val+1=n
  · simp [succV,h]
  · simp [succV,h,Nat.mod_eq_of_lt (by omega : i.val+1<n)]

theorem cycle_card {n} (hn : 3≤n) : (cycle n (by omega)).card = n+n := by
  have dis : Disjoint (Finset.univ.image (fun i : Fin n => (i,i)))
      (Finset.univ.image (fun i : Fin n => (succV (by omega) i,i))) := by
    apply Finset.disjoint_left.mpr
    rintro _ hi hj
    obtain ⟨i,_,rfl⟩ := Finset.mem_image.mp hi
    obtain ⟨j,_,eqn⟩ := Finset.mem_image.mp hj
    obtain ⟨eq,rfl⟩ := Prod.mk.inj eqn
    have hv := congrArg Fin.val eq
    rw [succ_val] at hv
    split at hv <;> omega
  rw [cycle,Finset.card_union_of_disjoint dis,Finset.card_image_of_injective _ (fun i j h => (Prod.mk.inj h).1),
    Finset.card_image_of_injective _ (fun i j h => (Prod.mk.inj h).2),Finset.card_univ,Fintype.card_fin]

private def evenV {n} (i : Fin n) : Fin (n+n) := ⟨2*i.val,by omega⟩
private def oddV {n} (i : Fin n) : Fin (n+n) := ⟨2*i.val+1,by omega⟩

private theorem even_next {n} (i : Fin n) : ((evenV i).val+1)%(n+n)=(oddV i).val :=
  Nat.mod_eq_of_lt (oddV i).isLt

private theorem odd_next {n} (hn : 0<n) (i : Fin n) :
    ((oddV i).val+1)%(n+n)=(evenV (succV hn i)).val := by
  change (2*i.val+1+1)%(n+n)=2*(succV hn i).val
  rw [succ_val]
  split
  · rename_i eqn
    rw [show 2*i.val+1+1=n+n by omega,Nat.mod_self]
  · rename_i ne
    rw [Nat.mod_eq_of_lt (by omega : 2*i.val+1+1<n+n)]
    omega

private theorem cycle_relabel {n} (hn:0<n) (x : Fin (n+n)→Bool) :
    graph (cycle n hn) (x ∘ (Fin.addCases evenV oddV)) =
      decide (∃ a b : Fin (n+n), (a.val+1)%(n+n)=b.val ∧ x a=true ∧ x b=true) := by
  apply Bool.eq_iff_iff.mpr
  simp only [graph,value,decide_eq_true_eq,Function.comp_apply,Fin.addCases_left,Fin.addCases_right]
  constructor
  · rintro ⟨i,j,he,hi,hj⟩
    rcases Finset.mem_union.mp he with diag|step
    · obtain ⟨a,_,eqn⟩ := Finset.mem_image.mp diag
      obtain ⟨rfl,rfl⟩ := Prod.mk.inj eqn
      exact ⟨evenV a,oddV a,even_next a,hi,hj⟩
    · obtain ⟨a,_,eqn⟩ := Finset.mem_image.mp step
      obtain ⟨rfl,rfl⟩ := Prod.mk.inj eqn
      exact ⟨oddV a,evenV (succV hn a),odd_next hn a,hj,hi⟩
  · rintro ⟨a,b,h,ha,hb⟩
    let i : Fin n := ⟨a.val/2,by have := a.isLt;omega⟩
    by_cases parity : a.val%2=0
    · have eq : a=evenV i := Fin.ext (by change a.val=2*(a.val/2);omega)
      rw [eq,even_next] at h
      have eqb : oddV i=b := Fin.ext h
      exact ⟨i,i,Finset.mem_union_left _ (Finset.mem_image.mpr ⟨i,Finset.mem_univ _,rfl⟩),eq ▸ ha,eqb ▸ hb⟩
    · have eq : a=oddV i := Fin.ext (by change a.val=2*(a.val/2)+1;omega)
      rw [eq,odd_next hn] at h
      have eqb : evenV (succV hn i)=b := Fin.ext h
      exact ⟨succV hn i,i,Finset.mem_union_right _ (Finset.mem_image.mpr ⟨i,Finset.mem_univ _,rfl⟩),eqb ▸ hb,eq ▸ ha⟩

theorem cycle_budget {n} (hn : 3≤n) (s : ℕ) (small : HasCircuitSize (n+n) (graph (cycle n (by omega))) s) :
    (cycle n (by omega)).card+n ≤ s+1 := by
  have perm := Path.relabel_size (Fin.addCases evenV oddV) _ _ small
  have eqn := funext (cycle_relabel (by omega : 0<n))
  rw [eqn] at perm
  have bound := (PEqualNP.MetaComplexity.L106 (n+n) s (by omega)).mp perm
  rw [cycle_card hn]
  omega

/-- Even cycles of length at least six, closed under adjoining a length-two pendant path
    at any existing vertex on either shore. -/
inductive Family : (n : ℕ) → Edges n → Prop where
  | ring {n} (hn : 3≤n) : Family n (cycle n (by omega))
  | attach {n E} (old : Family n E) (rev : Bool) (v : Fin n) : Family (n+1) (grow E rev v)

private theorem nonempty {n E} (member : Family n E) : E.Nonempty := by
  cases member with
  | ring hn => exact Finset.card_pos.mp (by rw [cycle_card hn]; omega)
  | attach old rev v => exact ⟨_,Finset.mem_insert_self ..⟩

theorem family_budget {n E} (member : Family n E) : ∀ s : ℕ,
    HasCircuitSize (n+n) (graph E) s → E.card+n ≤ s+1 := by
  induction member with
  | ring hn => exact cycle_budget hn
  | attach old rev v ih => exact preserve_budget _ (nonempty old) ih rev v

theorem posted_family {n : ℕ} {E : Edges n} (member : Family n E) (C : Circuit)
    (ao : IsAO2 (n+n) C) (computes : ∀ x : Fin (n+n) → Bool, circuitFun (n+n) C x =
      decide (∃ i j, (i,j)∈E ∧ x (Fin.castAdd n i)=true ∧ x (Fin.natAdd n j)=true)) :
    E.card+n ≤ C.size+1 := by
  apply family_budget member C.size
  refine ⟨C,?_,le_rfl,computes⟩
  intro g hg
  refine ⟨?_,(ao.2.2 g hg).le⟩
  rcases ao.1 g hg with hand|hor
  · simp [hand]
  · simp [hor]

end Pendant8577
