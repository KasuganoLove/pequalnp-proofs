import Restriction
import Mathlib.Combinatorics.SimpleGraph.Matching

namespace Sparse8577
open Plane2872.Restriction PEqualNP.CircuitLowerBounds PEqualNP.TopForm PEqualNP.MetaComplexity

abbrev Row {n : Nat} (i : Fin n) : Fin (n+n) := Fin.castAdd n i
abbrev Col {n : Nat} (j : Fin n) : Fin (n+n) := Fin.natAdd n j
abbrev Edges (n : Nat) := Finset (Fin n × Fin n)
def noSquare {n} (E : Edges n) := ∀ p q l m, p ≠ q → l ≠ m →
  ¬ ((p,l)∈E ∧ (p,m)∈E ∧ (q,l)∈E ∧ (q,m)∈E)
def branching {n} (E : Edges n) : Finset (Fin n) := Finset.univ.filter (fun p =>
  ∃ l m : Fin n, l ≠ m ∧ (p,l)∈E ∧ (p,m)∈E)

private theorem row_ne_col {n} (i j : Fin n) : Row i ≠ Col j := by
  intro h
  have hz := congrArg Fin.val h
  simp [Row,Col] at hz
  omega

private theorem from_row {n} {E : Edges n} {G : SimpleGraph (Fin (n+n))}
    (e : represents G E) {p v} (h : G.Adj (Row p) v) :
    ∃ l : Fin n, v = Col l ∧ (p,l)∈E := by
  obtain ⟨⟨q,l⟩,mem,a|b⟩ := (e _ _).mp h
  · have hp : p=q := Fin.ext (congrArg (fun k : Fin (n+n) => k.val) a.1)
    exact ⟨l,a.2,hp ▸ mem⟩
  · exact (row_ne_col _ _ b.2).elim

private theorem from_col {n} {E : Edges n} {G : SimpleGraph (Fin (n+n))}
    (e : represents G E) {l v} (h : G.Adj v (Col l)) :
    ∃ p : Fin n, v = Row p ∧ (p,l)∈E := by
  obtain ⟨⟨p,m⟩,mem,a|b⟩ := (e _ _).mp h
  · have hl : l=m := by
      apply Fin.ext
      have hh := congrArg Fin.val a.2
      simpa [Col] using hh
    exact ⟨p,a.1,hl ▸ mem⟩
  · exact (row_ne_col _ _ b.1.symm).elim

private theorem edge_of_h {n} {E : Edges n} {G H : SimpleGraph (Fin (n+n))}
    (e : represents G E) (sub : H ≤ G) {p l} (h : H.Adj (Row p) (Col l)) : (p,l) ∈ E := by
  obtain ⟨m,hm,mem⟩ := from_row e (sub h)
  have eqn : l=m := by
    apply Fin.ext; have hh := congrArg Fin.val hm; simpa [Col] using hh
  exact eqn ▸ mem

private theorem row_alt {n} {E : Edges n} {G H : SimpleGraph (Fin (n+n))}
    (e : represents G E) (sub : H ≤ G) (cycle : H.IsCycles) {p l} (h : H.Adj (Row p) (Col l)) :
    ∃ m, l ≠ m ∧ H.Adj (Row p) (Col m) := by
  obtain ⟨v,ne,hv⟩ := cycle.other_adj_of_adj h
  obtain ⟨m,eqn,_⟩ := from_row e (sub hv)
  subst v; exact ⟨m,fun eq => ne (congrArg Col eq),hv⟩

private theorem col_alt {n} {E : Edges n} {G H : SimpleGraph (Fin (n+n))}
    (e : represents G E) (sub : H ≤ G) (cycle : H.IsCycles) {p l} (h : H.Adj (Row p) (Col l)) :
    ∃ q, p ≠ q ∧ H.Adj (Row q) (Col l) := by
  obtain ⟨v,ne,hv⟩ := cycle.other_adj_of_adj h.symm
  obtain ⟨q,eqn,_⟩ := from_col e (sub hv.symm)
  subst v; exact ⟨q,fun eq => ne (congrArg Row eq),hv.symm⟩

def transpose {n} (E : Edges n) := E.image Prod.swap

@[simp] theorem mem_transpose {n} (E : Edges n) (i j : Fin n) : (i,j) ∈ transpose E ↔ (j,i) ∈ E := by
  simp [transpose,Finset.mem_image]

private theorem three_rows {n} {E : Edges n} (R : Fin n → Fin n → Prop)
    (sub : ∀ p l, R p l → (p,l)∈E) (sq : noSquare E)
    (row : ∀ p l, R p l → ∃ m, l ≠ m ∧ R p m)
    (col : ∀ p l, R p l → ∃ q, p ≠ q ∧ R q l)
    {p l} (hpl : R p l) : 3 ≤ (branching E).card := by
  obtain ⟨m,hlm,hpm⟩ := row _ _ hpl
  obtain ⟨q,hpq,hql⟩ := col _ _ hpl
  obtain ⟨r,hpr,hrm⟩ := col _ _ hpm
  have hqr : q ≠ r := by
    rintro rfl
    exact sq p q l m hpq hlm ⟨sub _ _ hpl,sub _ _ hpm,sub _ _ hql,sub _ _ hrm⟩
  have bmem {a b : Fin n} (h : R a b) : a ∈ branching E := by
    obtain ⟨c,hbc,hac⟩ := row _ _ h
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,b,c,hbc,sub _ _ h,sub _ _ hac⟩
  have bound := Finset.card_le_card (show ({p,q,r} : Finset (Fin n)) ⊆ branching E by
    intro d hd; simp only [Finset.mem_insert, Finset.mem_singleton] at hd
    rcases hd with rfl|rfl|rfl
    · exact bmem hpl
    · exact bmem hql
    · exact bmem hrm)
  simpa [hpq,hpr,hqr] using bound

theorem cycle_forces_three {n} {E : Edges n} {G : SimpleGraph (Fin (n+n))}
    (rep : represents G E) (sq : noSquare E) (notTree : ¬ G.IsAcyclic) : 3 ≤ (branching E).card ∧ 3 ≤ (branching (transpose E)).card := by
  classical
  obtain ⟨v,w,hw⟩ := SimpleGraph.not_isAcyclic_iff_exists_isCycle.mp notTree
  let H := w.toSubgraph.spanningCoe
  have reg : H.IsCycles := hw.isCycles_spanningCoe_toSubgraph
  have sub : H ≤ G := w.toSubgraph.spanningCoe_le
  have nn := hw.ncard_neighborSet_toSubgraph_eq_two (v:=v) (w.start_mem_support)
  obtain ⟨u,hu⟩ := Set.nonempty_of_ncard_ne_zero (s:=w.toSubgraph.neighborSet v) (by omega)
  have huv : H.Adj v u := hu
  obtain ⟨p,l,hpl⟩ : ∃ p l, H.Adj (Row p) (Col l) := by
    obtain ⟨⟨p,l⟩,_,he|he⟩ := (rep v u).mp (sub huv)
    · exact ⟨p,l,(congrArg₂ H.Adj he.1 he.2).mp huv⟩
    · exact ⟨p,l,(congrArg₂ H.Adj he.1 he.2).mp huv.symm⟩
  let R (p l : Fin n) := H.Adj (Row p) (Col l)
  constructor
  · exact three_rows R (fun _ _ => edge_of_h rep sub) sq (fun _ _ => row_alt rep sub reg)
      (fun _ _ => col_alt rep sub reg) hpl
  · apply three_rows (fun l p => R p l) (fun l p h => (mem_transpose _ _ _).2 (edge_of_h rep sub h)) _
      (fun _ _ => col_alt rep sub reg) (fun _ _ => row_alt rep sub reg) hpl
    intro l m p q hlm hpq e
    exact sq p q l m hpq hlm ⟨by simpa using e.1,by simpa using e.2.2.1,
      by simpa using e.2.1,by simpa using e.2.2.2⟩

end Sparse8577
