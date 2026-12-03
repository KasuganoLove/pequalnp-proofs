import PendantLib
import PEqualNP.MetaComplexity.L106

namespace Pendant8577

open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity PEqualNP.TopForm
open PEqualNP.Outside.L_meta_10438

abbrev Edges (n : ℕ) := Finset (Fin n × Fin n)

def value {n : ℕ} (E : Edges n) (p l : Fin n → Bool) : Bool :=
  decide (∃ u v, (u,v) ∈ E ∧ p u = true ∧ l v = true)

def graph {n : ℕ} (E : Edges n) (x : Fin (n+n) → Bool) : Bool :=
  value E (fun u => x (u.castAdd n)) (fun v => x (Fin.natAdd n v))

def embed {n : ℕ} (e : Fin n × Fin n) : Fin (n+1) × Fin (n+1) := (e.1.castSucc,e.2.castSucc)

def fresh (n : ℕ) := (Fin.last n, Fin.last n)

def link {n : ℕ} (rev : Bool) (v : Fin n) : Fin (n+1) × Fin (n+1) :=
  if rev then (Fin.last n,v.castSucc) else (v.castSucc,Fin.last n)

/-- Add a length-two pendant path rooted at row v (rev=false) or column v (rev=true).
    The two new vertices form one new matched edge. -/
def grow {n : ℕ} (E : Edges n) (rev : Bool) (v : Fin n) : Edges (n+1) :=
  insert (fresh n) (insert (link rev v) (E.image embed))

private theorem emb_inj (n : ℕ) : Function.Injective (@embed n) := fun a b eqn =>
  Prod.ext (Fin.castSucc_injective _ (congrArg Prod.fst eqn)) (Fin.castSucc_injective _ (congrArg Prod.snd eqn))

theorem grow_card {n} (E : Edges n) (rev : Bool) (v : Fin n) : (grow E rev v).card = E.card+2 := by
  have distinct : fresh n ≠ link rev v := by cases rev <;> simp [fresh,link,Prod.mk.injEq,(Fin.castSucc_ne_last v).symm]
  have neqF : fresh n ∉ E.image embed := by
    rintro h; obtain ⟨e,_,eqn⟩ := Finset.mem_image.mp h
    exact Fin.castSucc_ne_last _ (congrArg Prod.fst eqn)
  have neqL : link rev v ∉ E.image embed := by
    rintro h; obtain ⟨e,_,eqn⟩ := Finset.mem_image.mp h
    cases rev
    · exact Fin.castSucc_ne_last _ (congrArg Prod.snd eqn)
    · exact Fin.castSucc_ne_last _ (congrArg Prod.fst eqn)
  rw [grow, Finset.card_insert_of_notMem (by simpa only [Finset.mem_insert,not_or] using And.intro distinct neqF),
    Finset.card_insert_of_notMem neqL,Finset.card_image_of_injective _ (emb_inj n)]

private theorem value_grow {n} (E : Edges n) (rev : Bool) (v : Fin n) (P L : Fin (n+1) → Bool) :
    value (grow E rev v) P L = (value E (P ∘ Fin.castSucc) (L ∘ Fin.castSucc) ||
      (if rev then P (Fin.last n) && (L v.castSucc || L (Fin.last n))
        else L (Fin.last n) && (P v.castSucc || P (Fin.last n)))) := by
  apply Bool.eq_iff_iff.mpr
  simp only [value,decide_eq_true_eq,Bool.or_eq_true]
  have eqCases : (∃ u w,(u,w) ∈ grow E rev v ∧ P u=true ∧ L w=true) ↔
      (∃ u w,(u,w)∈E ∧ P u.castSucc=true ∧ L w.castSucc=true) ∨
        (P (fresh n).1=true ∧ L (fresh n).2=true) ∨
        (P (link rev v).1=true ∧ L (link rev v).2=true) := by
    constructor
    · rintro ⟨u,w,mem,hP,hL⟩
      simp only [grow,Finset.mem_insert,Finset.mem_image] at mem
      rcases mem with e|e|⟨⟨i,j⟩,old,e⟩
      · exact Or.inr (Or.inl (e ▸ And.intro hP hL))
      · exact Or.inr (Or.inr (e ▸ And.intro hP hL))
      · obtain ⟨rfl,rfl⟩ := Prod.mk.inj e
        exact Or.inl ⟨_,_,old,hP,hL⟩
    · rintro (⟨i,j,he,pi,lj⟩|⟨pi,lj⟩|⟨pi,lj⟩)
      · exact ⟨i.castSucc,j.castSucc,Finset.mem_insert_of_mem (Finset.mem_insert_of_mem
          (Finset.mem_image_of_mem embed he)),pi,lj⟩
      · exact ⟨_,_,Finset.mem_insert_self ..,pi,lj⟩
      · exact ⟨_,_,Finset.mem_insert_of_mem (Finset.mem_insert_self ..),pi,lj⟩
  rw [eqCases]
  cases rev <;> simp only [fresh,link,ite_true,ite_false,Bool.false_eq_true,
    Bool.and_eq_true,Bool.or_eq_true,Function.comp_apply] <;> grind only


private def oldRow {n} (i : Fin n) : Fin (n+n) := i.castAdd n
private def oldCol {n} (i : Fin n) : Fin (n+n) := Fin.natAdd n i
private def rootWire {n} (rev : Bool) (v : Fin n) : Fin (n+n) := if rev then oldCol v else oldRow v
private def new0 (n) : Fin ((n+n)+2) := Fin.natAdd (n+n) (0 : Fin 2)
private def new1 (n) : Fin ((n+n)+2) := Fin.natAdd (n+n) (1 : Fin 2)

private def rowMap {n} (rev : Bool) : Fin (n+1) → Fin ((n+n)+2) :=
  Fin.lastCases (if rev then new0 n else new1 n) (fun i => (oldRow i).castAdd 2)
private def colMap {n} (rev : Bool) : Fin (n+1) → Fin ((n+n)+2) :=
  Fin.lastCases (if rev then new1 n else new0 n) (fun i => (oldCol i).castAdd 2)
private def ren {n} (rev : Bool) : Fin ((n+1)+(n+1)) → Fin ((n+n)+2) :=
  Fin.addCases (rowMap rev) (colMap rev)

/-- Deleting a matched leaf and its degree-two mate saves at least three gates in the full basis.
    `E` may otherwise be arbitrary, and the remaining graph must contain an edge. -/
theorem refund {n} (E : Edges n) (nonempty : E.Nonempty) (rev : Bool) (v : Fin n) (s : ℕ)
    (compute : HasCircuitSize ((n+1)+(n+1)) (graph (grow E rev v)) s) :
    ∃ t, t+3 ≤ s ∧ HasCircuitSize (n+n) (graph E) t := by
  let π := ren (n:=n) rev
  obtain ⟨edge,he⟩ := nonempty
  have actual := Path.relabel_size π _ _ compute
  have form : (fun x => graph (grow E rev v) (x ∘ π)) =
      fun x : Fin ((n+n)+2) → Bool => graph E (fun i => x (i.castAdd 2)) ||
        (x (new0 n) && (x ((rootWire rev v).castAdd 2) || x (new1 n))) := by
    funext x
    unfold graph
    rw [value_grow]
    cases rev <;> simp only [π,ren,rootWire,oldCol,oldRow,rowMap,colMap,Function.comp_def,
      Fin.addCases_left,Fin.addCases_right,Fin.lastCases_last,Fin.lastCases_castSucc,
      ite_true,ite_false,Bool.false_eq_true,eq_self]
  rw [form] at actual
  have full : graph E (fun _ => true) = true := by
    exact decide_eq_true ⟨edge.1,edge.2,he,rfl,rfl⟩
  have zero : graph E (fun _ => false) = false := by simp [graph,value]
  have single (w : Fin (n+n)) : graph E (fun i => decide (i=w)) = false := by
    simp only [graph,value,decide_eq_false_iff_not]
    rintro ⟨i,j,_,hi,hj⟩
    have iw := of_decide_eq_true hi
    have jw := of_decide_eq_true hj
    have eqn := congrArg Fin.val (iw.trans jw.symm)
    change i.val = n+j.val at eqn
    omega
  exact Path.pendant (n+n) s (graph E) (rootWire rev v) ⟨_,full⟩
    ⟨fun i => decide (i=rootWire rev v),by simp,single _⟩ ⟨fun _ => false,rfl,zero⟩ actual

theorem preserve_budget {n} (E : Edges n) (nonempty : E.Nonempty)
    (core : ∀ s, HasCircuitSize (n+n) (graph E) s → E.card+n ≤ s+1)
    (rev : Bool) (v : Fin n) (s : ℕ) (compute : HasCircuitSize ((n+1)+(n+1)) (graph (grow E rev v)) s) :
    (grow E rev v).card+(n+1) ≤ s+1 := by
  obtain ⟨t,paid,small⟩ := refund E nonempty rev v s compute
  rw [grow_card]; have := core t small; omega

end Pendant8577
