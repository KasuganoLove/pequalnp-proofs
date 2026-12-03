import ColdPhysical
import Boundary

namespace SetList2082

open PEqualNP.CircuitLowerBounds PEqualNP.TopForm PEqualNP.EdgeOwnership
open PEqualNP.MetaComplexity.NestedCover PEqualNP.BlindGate
open ColdPhysical2082 (wireSet)
open Boundary18862 (inputs legal)

abbrev X := Fin 26 → Bool

def remap (σ : Fin 26 ≃ Fin 26) (S : Set X) : Set X := {x | (x ∘ σ) ∈ S}

def Good (C : Circuit) : Prop := IsAO2 26 C ∧ ∀ g ∈ C.gates, g.inputs.Nodup
def Available (C : Circuit) (S : Set X) : Prop :=
  S=∅ ∨ S=Set.univ ∨ ∃ w, w<26+C.size ∧ wireSet C w=S

private theorem bot (C : Circuit) : Available C ∅ := Or.inl rfl
private theorem top (C : Circuit) : Available C Set.univ := Or.inr (Or.inl rfl)
private theorem raw (C : Circuit) (σ : Fin 26 ≃ Fin 26) (i : Fin 26) :
    Available C (remap σ {x | x i = true}) := by
  refine Or.inr (Or.inr ⟨(σ i).val, by omega, ?_⟩)
  ext x
  change (C.wires (List.ofFn x)).getD (σ i).val false = true ↔ x (σ i) = true
  change (ColdPhysical2082.evalGates C.gates (List.ofFn x)).getD (σ i).val false = true ↔ _
  rw [ColdPhysical2082.evalGates_getD_lt _ _ _ (by simp)]
  simp only [List.getD_eq_getElem?_getD, List.getElem?_ofFn, (σ i).isLt, dite_true, Option.getD_some]

private theorem seed (C : Circuit) (σ : Fin 26 ≃ Fin 26) {S : Set X} (h : S ∈ inputs) :
    Available C (remap σ S) := by
  rcases h with (h|h)|⟨i,rfl⟩
  · change S = ∅ at h; subst S; exact bot C
  · change S = Set.univ at h; subst S; exact top C
  · exact raw C σ i

private def mix (meet : Bool) (A B : Set X) := if meet then A ∩ B else A ∪ B
private def op (meet : Bool) : GateOp := if meet then .and else .or
private def pinGate (meet : Bool) (u v : ℕ) : Gate := ⟨op meet,[u,v]⟩
private def push (C : Circuit) (meet : Bool) (u v : ℕ) : Circuit :=
  ⟨C.gates ++ [pinGate meet u v],26+C.size⟩

private theorem good_push (C : Circuit) (h : Good C) (b : Bool) {u v : ℕ}
    (hu : u<26+C.size) (hv : v<26+C.size) (hne : u≠v) : Good (push C b u v) := by
  rcases h with ⟨⟨ops,back,arity⟩,distinct⟩
  refine ⟨⟨?_,?_,?_⟩,?_⟩
  · intro g hg
    rcases List.mem_append.mp hg with hg|hg
    · exact ops g hg
    · obtain rfl := List.mem_singleton.mp hg
      cases b <;> simp [pinGate,op]
  · intro j hj i hi
    by_cases old : j<C.gates.length
    · apply back j old
      simpa only [gateAt,push,List.getD_eq_getElem?_getD,List.getElem?_append_left old] using hi
    · have atEnd : j=C.gates.length := by
        change j<(C.gates++[_]).length at hj
        simp at hj
        omega
      subst j
      have gate : gateAt (push C b u v) C.gates.length = pinGate b u v := by
        simp [gateAt,push,List.getD_eq_getElem?_getD]
      rw [gate] at hi
      change i∈[u,v] at hi
      simp only [List.mem_cons,List.not_mem_nil,or_false] at hi
      rcases hi with rfl|rfl <;> assumption
  · intro g hg
    rcases List.mem_append.mp hg with hg|hg
    · exact arity g hg
    · obtain rfl := List.mem_singleton.mp hg; rfl
  · intro g hg
    rcases List.mem_append.mp hg with hg|hg
    · exact distinct g hg
    · obtain rfl := List.mem_singleton.mp hg
      simp [pinGate,hne]

private theorem push_stream (C : Circuit) (b : Bool) (u v : ℕ) (x : X) :
    (push C b u v).wires (List.ofFn x) = C.wires (List.ofFn x) ++
      [(op b).eval (([u,v] : List ℕ).map fun i => (C.wires (List.ofFn x)).getD i false)] := by
  simp [push,pinGate,Circuit.wires,List.foldl_append]

private theorem stream_len (C : Circuit) (x : X) : (C.wires (List.ofFn x)).length=26+C.size := by
  change (ColdPhysical2082.evalGates C.gates (List.ofFn x)).length=_
  rw [ColdPhysical2082.evalGates_length]
  simp [Circuit.size]

private theorem old_wire (C : Circuit) (b : Bool) (u v w : ℕ) (h : w<26+C.size) :
    wireSet (push C b u v) w=wireSet C w := by
  ext x
  change ((push C b u v).wires (List.ofFn x)).getD w false = true ↔ _
  rw [push_stream, List.getD_append _ _ _ _ (by rw [stream_len]; exact h)]
  rfl

private theorem new_wire (C : Circuit) (b : Bool) (u v : ℕ) : wireSet (push C b u v) (26+C.size) =
    mix b (wireSet C u) (wireSet C v) := by
  ext x
  change ((push C b u v).wires (List.ofFn x)).getD (26+C.size) false = true ↔ _
  rw [push_stream, ← stream_len C x]
  cases b <;> simp [op,mix,wireSet,PEqualNP.BlindGate.wireValue,GateOp.eval,List.getD_eq_getElem?_getD]

private theorem old_available (C : Circuit) (b : Bool) (u v : ℕ) {S}
    (h : Available C S) : Available (push C b u v) S := by
  rcases h with rfl|rfl|⟨w,hw,rfl⟩
  · exact bot _
  · exact top _
  · exact Or.inr (Or.inr ⟨w,by simp [push,Circuit.size] at hw ⊢; omega,old_wire C b u v w hw⟩)

private theorem classify (C : Circuit) (b : Bool) (A B : Set X)
    (ha : Available C A) (hb : Available C B) :
    Available C (mix b A B) ∨ ∃ u v, u<26+C.size ∧ v<26+C.size ∧ u≠v ∧
      A=wireSet C u ∧ B=wireSet C v := by
  rcases ha with rfl | rfl | ⟨u,hu,rfl⟩
  · left; cases b <;> simp [mix,bot,hb]
  · left; cases b <;> simp [mix,top,hb]
  have hau : Available C (wireSet C u) := Or.inr (Or.inr ⟨u,hu,rfl⟩)
  rcases hb with rfl | rfl | ⟨v,hv,rfl⟩
  · left; cases b <;> simp [mix,bot,hau]
  · left; cases b <;> simp [mix,top,hau]
  by_cases eq : u=v
  · subst v; left; cases b <;> simpa [mix] using hau
  · exact Or.inr ⟨u,v,hu,hv,eq,rfl,rfl⟩

private theorem add_set (C : Circuit) (good : Good C) (b : Bool) (A B : Set X)
    (ha : Available C A) (hb : Available C B) :
    ∃ D, Good D ∧ D.size ≤ C.size+1 ∧ (∀ S, Available C S → Available D S) ∧
      Available D (mix b A B) := by
  rcases classify C b A B ha hb with no|⟨u,v,hu,hv,hn,rfl,rfl⟩
  · exact ⟨C,good,by omega,fun _ h => h,no⟩
  · refine ⟨push C b u v,good_push C good b hu hv hn,by simp [push,Circuit.size],
      fun _ h => old_available C b u v h, Or.inr (Or.inr ⟨26+C.size,?_,new_wire ..⟩)⟩
    simp [push,Circuit.size]

private theorem build_prefix (σ : Fin 26 ≃ Fin 26) (xs : List (Set X)) (valid : legal xs) :
    ∃ C : Circuit, Good C ∧ C.size ≤ xs.length ∧
      ∀ S ∈ xs, Available C (remap σ S) := by
  classical
  induction xs using List.reverseRecOn with
  | nil =>
    exact ⟨⟨[],0⟩,by simp [Good,IsAO2,AndOrOnly,ReadsBack],Nat.le_refl 0,by simp⟩
  | append_singleton ls g ih =>
    have goodPrefix : legal ls := by
      intro k S h
      have lt : k<ls.length := List.getElem?_eq_some_iff.mp h |>.1
      have hg : (ls++[g])[k]?=some S := by simpa only [List.getElem?_append_left lt] using h
      simpa only [List.take_append_of_le_length lt.le] using valid _ _ hg
    obtain ⟨C,hgood,hs,hrep⟩ := ih goodPrefix
    obtain ⟨A,hA,B,hB,operation⟩ :=
      valid ls.length g (by simp)
    have avail (S : Set X) (h : S∈inputs ∪ (↑((ls++[g]).take ls.length).toFinset : Set (Set X))) :
        Available C (remap σ S) := by
      rcases h with h|h
      · exact seed C σ h
      · exact hrep S (by simpa using h)
    obtain ⟨b,hm⟩ : ∃ b : Bool, remap σ g = mix b (remap σ A) (remap σ B) := by
      rcases operation with rfl|rfl
      · exact ⟨true,rfl⟩
      · exact ⟨false,rfl⟩
    obtain ⟨D,hd,size,old,new⟩ := add_set C hgood b _ _ (avail A hA) (avail B hB)
    refine ⟨D,hd,by simp; omega,?_⟩
    intro S h
    rcases List.mem_append.mp h with earlier | last
    · exact old _ (hrep S earlier)
    · obtain rfl := List.mem_singleton.mp last
      exact hm ▸ new

/-- Compile the posted set list with relabeled seed coordinates. An intersection
that simplifies selects an earlier wire. Otherwise it produces the last AND. -/
theorem compile_terminal (σ : Fin 26 ≃ Fin 26) (xs : List (Set X)) (hsize : xs.length ≤ 62)
    (valid : legal xs) {a b F : Set X}
    (ha : a∈inputs ∪ (↑xs.toFinset : Set (Set X))) (hb : b∈inputs ∪ (↑xs.toFinset : Set (Set X)))
    (eqn : a ∩ b = F) (ne0 : F.Nonempty) (ne1 : Fᶜ.Nonempty) :
    ∃ C : Circuit, IsAO2 26 C ∧ (∀ g ∈ C.gates, g.inputs.Nodup) ∧
      C.output < 26+C.size ∧ (∀ x : X, C.eval (List.ofFn x)=true ↔ (x ∘ σ) ∈ F) ∧
      (C.size ≤ 62 ∨ (C.size ≤ 63 ∧ ∃ j : ℕ, ∃ hj : j<C.gates.length,
        C.output=26+j ∧ C.gates[j].op=.and)) := by
  classical
  obtain ⟨C,hc,sz,rep⟩ := build_prefix σ xs valid
  have av {s : Set X} (hs : s∈inputs ∪ (↑xs.toFinset : Set (Set X))) : Available C (remap σ s) := by
    rcases hs with hs|hs
    · exact seed C σ hs
    · exact rep s (by simpa using hs)
  have sem : mix true (remap σ a) (remap σ b) = remap σ F := by rw [←eqn]; rfl
  rcases classify C true _ _ (av ha) (av hb) with simple|⟨u,v,hu,hv,hne,e1,e2⟩
  · rw [sem] at simple
    obtain ⟨y,hy⟩ := ne0
    obtain ⟨z,hz⟩ := ne1
    have sur (x : X) : (x ∘ σ.symm) ∘ σ=x := by funext i; simp
    rcases simple with botEq|topEq|⟨w,hw,wire⟩
    · have belongs : (y ∘ σ.symm) ∈ remap σ F := by change _ ∈ F; rwa [sur]
      rw [botEq] at belongs
      exact belongs.elim
    · have belongs : (z ∘ σ.symm) ∈ remap σ F := topEq ▸ Set.mem_univ _
      change (z ∘ σ.symm) ∘ σ ∈ F at belongs
      exact (hz (sur z ▸ belongs)).elim
    · let D : Circuit := ⟨C.gates,w⟩
      refine ⟨D,hc.1,hc.2,hw,fun x => ?_,Or.inl (sz.trans hsize)⟩
      exact Set.ext_iff.mp wire x
  · let D := push C true u v
    have gd : Good D := good_push C hc true hu hv hne
    have lastGate : D.gates[C.gates.length]?=some (pinGate true u v) := List.getElem?_concat_length
    have lastIdx : C.gates.length<D.gates.length := by simp [D,push]
    have hs : D.size=C.size+1 := by simp [D,push,Circuit.size]
    have finalSem : wireSet D D.output=remap σ F := by
      change wireSet (push C true u v) (26+C.size)=_
      rw [new_wire,←e1,←e2,sem]
    refine ⟨D,gd.1,gd.2,?_,fun x => Set.ext_iff.mp finalSem x,Or.inr ⟨by omega,
        C.gates.length,lastIdx,rfl,?_⟩⟩
    · change 26+C.size<26+D.size
      omega
    · rw [List.getElem?_eq_getElem lastIdx] at lastGate
      rw [Option.some.inj lastGate]
      rfl

end SetList2082
