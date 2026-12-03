import PairedRelabel
import IsolatedEdge
import GraphPadding

namespace Pendant8577

open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity PEqualNP.TopForm
open PEqualNP.Outside.L_meta_10438

private def isoMap (n : ℕ) : Fin ((n+1)+(n+1)) → Fin ((n+n)+2) := Fin.addCases
  (Fin.cases (Fin.natAdd (n+n) (0 : Fin 2)) (fun i : Fin n => (i.castAdd n).castAdd 2))
  (Fin.cases (Fin.natAdd (n+n) (1 : Fin 2)) (fun j : Fin n => (Fin.natAdd n j).castAdd 2))

private theorem pad_function {n} (E : Edges n) (x : Fin ((n+n)+2) → Bool) :
    graph (Padding8577.padded E) (x ∘ isoMap n) = Isolated8577.disjointEdge (graph E) x := by
  apply Bool.eq_iff_iff.mpr
  simp only [graph,value,Isolated8577.disjointEdge, decide_eq_true_eq,Bool.or_eq_true,Bool.and_eq_true,
    isoMap,Function.comp_apply,Fin.addCases_left,Fin.addCases_right]
  constructor
  · rintro ⟨a,b,edge,pa,lb⟩
    rcases (Padding8577.mem_padded _ _ _).mp edge with ⟨rfl,rfl⟩|⟨p,l,he,rfl,rfl⟩
    · exact Or.inr ⟨pa,lb⟩
    · exact Or.inl ⟨p,l,he,pa,lb⟩
  · rintro (⟨p,l,he,pa,lb⟩|⟨x0,x1⟩)
    · exact ⟨p.succ,l.succ,(Padding8577.mem_succ ..).mpr he,pa,lb⟩
    · exact ⟨0,0,by simp,x0,x1⟩

/-- In the original row/column ordering, deleting a disjoint matched edge saves two
    gates for every full-basis circuit once an edge remains. -/
theorem isolate_refund {n} (E : Edges n) (nonempty : E.Nonempty) (s : ℕ)
    (small : HasCircuitSize ((n+1)+(n+1)) (graph (Padding8577.padded E)) s) :
    ∃ t, t+2 ≤ s ∧ HasCircuitSize (n+n) (graph E) t := by
  obtain ⟨⟨p,l⟩,edge⟩ := nonempty
  have renamed := Path.relabel_size (isoMap n) _ _ small
  rw [funext (pad_function E)] at renamed
  let rows : Fin (n+n) → Bool := Fin.addCases (fun _ : Fin n => true) (fun _ : Fin n => false)
  have off : graph E rows=false := by simp only [graph,value,rows,Fin.addCases_left,Fin.addCases_right];simp
  have zero : graph E (fun _ => false) = false := by simp [graph,value]
  exact Isolated8577.refund (graph E) (p.castAdd n) ⟨fun _ => true,decide_eq_true ⟨p,l,edge,rfl,rfl⟩⟩
    ⟨rows,Fin.addCases_left ..,off⟩ ⟨fun _ => false,rfl,zero⟩ renamed

/-- Start with one graph on equally sized shores. Either shore may receive each pendant
    path. Isolated edges and independent row/column permutations may occur at any stage. -/
inductive Extensions {n₀ : ℕ} (seed : Edges n₀) : (n : ℕ) → Edges n → Prop where
  | start : Extensions seed n₀ seed
  | attach {n E} (old : Extensions seed n E) (rev : Bool) (v : Fin n) :
      Extensions seed (n+1) (grow E rev v)
  | isolate {n E} (old : Extensions seed n E) : Extensions seed (n+1) (Padding8577.padded E)
  | relabel {n E} (old : Extensions seed n E) (r c : Equiv.Perm (Fin n)) : Extensions seed n (renamed E r c)

private theorem stays_nonempty {n₀ n} {seed : Edges n₀} {E : Edges n} (hn : seed.Nonempty)
    (made : Extensions seed n E) : E.Nonempty := by
  induction made with
  | start => exact hn
  | attach old rev v _ => exact ⟨_,Finset.mem_insert_self ..⟩
  | isolate old _ => exact ⟨(0,0),by simp⟩
  | relabel old r c ih => exact Finset.card_pos.mp (by rw [renamed_card];exact ih.card_pos)

theorem closed_budget {n₀ n} {seed : Edges n₀} {E : Edges n}
    (nonempty : seed.Nonempty) (base : ∀ s, HasCircuitSize (n₀+n₀) (graph seed) s → seed.card+n₀ ≤ s+1)
    (made : Extensions seed n E) : ∀ s, HasCircuitSize (n+n) (graph E) s → E.card+n ≤ s+1 := by
  induction made with
  | start => exact base
  | attach old rev v ih => exact preserve_budget _ (stays_nonempty nonempty old) ih rev v
  | @isolate m H old ih =>
    intro s h
    obtain ⟨t,cost,cofactor⟩ := isolate_refund H (stays_nonempty nonempty old) s h
    have floor := ih t cofactor
    rw [Padding8577.padded_card];omega
  | relabel old r c ih =>
    intro s h
    simpa only [renamed_card] using ih s (unrename _ r c s h)

theorem cycle_extensions {m n : ℕ} (hm : 3 ≤ m) {E : Edges n}
    (made : Extensions (cycle m (by omega)) n E) (s : ℕ) (low : HasCircuitSize (n+n) (graph E) s) :
    E.card+n ≤ s+1 := closed_budget (Finset.card_pos.mp (by rw [cycle_card hm];omega)) (cycle_budget hm) made s low

/-- Exact lower-bound expression of the posted problem on this cycle class, for its
    given physical circuit and its original row and column indices. -/
theorem posted_cycle_extensions {m n : ℕ} (hm : 3 ≤ m) {E : Edges n}
    (made : Extensions (cycle m (by omega)) n E) (C : Circuit) (ao : IsAO2 (n+n) C)
    (comp : ∀ x : Fin (n+n) → Bool, circuitFun (n+n) C x = decide (∃ i j, (i,j)∈E ∧
        x (Fin.castAdd n i)=true ∧ x (Fin.natAdd n j)=true)) : E.card+n ≤ C.size+1 := by
  apply cycle_extensions hm made C.size
  refine ⟨C,?_,le_rfl,comp⟩
  intro g hg
  refine ⟨?_,(ao.2.2 g hg).le⟩
  rcases ao.1 g hg with hand|hor
  · simp [hand]
  · simp [hor]

end Pendant8577
