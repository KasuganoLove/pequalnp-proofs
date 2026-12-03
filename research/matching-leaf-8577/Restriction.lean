import PEqualNP.Outside.L_meta_4747
import PEqualNP.Outside.L_meta_5148
import PEqualNP.Outside.L_meta_3523
import PEqualNP.Outside.L_meta_3525

namespace Plane2872.Restriction

open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity PEqualNP.MetaComplexity.NestedCover
open PEqualNP.Outside.L_meta_4747 PEqualNP.TopForm

/-- A missing wire always reads false. This substitution is used only
    in intermediate FanInTwo witnesses, which permit such reads. -/
def zeroPin {n : ℕ} (C : Circuit) (v : Fin n) (i : ℕ) :=
  if i = v.val then n+C.size else i

def clamp {n : ℕ} (C : Circuit) (v : Fin n) : Circuit :=
  ⟨C.gates.map (fun g => ⟨g.op,g.inputs.map (zeroPin C v)⟩),zeroPin C v C.output⟩

theorem clamp_size {n : ℕ} (C : Circuit) (v : Fin n) : (clamp C v).size = C.size := by
  simp [clamp,Circuit.size]

theorem clamp_fan {n : ℕ} (C : Circuit) (v : Fin n) (h : FanInTwo C) : FanInTwo (clamp C v) := by
  intro g hg
  obtain ⟨s,hs,rfl⟩ := List.mem_map.mp hg
  refine ⟨(h s hs).1,?_⟩
  simpa only [List.length_map] using (h s hs).2

private theorem clampAt {n : ℕ} {C : Circuit} {v : Fin n} {j : ℕ} (hj : j < C.gates.length) :
    gateAt (clamp C v) j = ⟨(gateAt C j).op,(gateAt C j).inputs.map (zeroPin C v)⟩ := by
  rw [gateAt_eq (C := clamp C v) (by simpa [clamp] using hj),gateAt_eq hj]
  simp [clamp]

theorem clamp_eval {n : ℕ} (C : Circuit) (v : Fin n) (x : Fin n → Bool) :
    circuitFun n (clamp C v) x = circuitFun n C (Function.update x v false) := by
  let y := Function.update x v false
  have sim (i : ℕ) : val (clamp C v) (List.ofFn x) (zeroPin C v i) = val C (List.ofFn y) i := by
    induction i using Nat.strong_induction_on with
    | _ i ih =>
      by_cases raw : i < n
      · let w : Fin n := ⟨i,raw⟩
        rw [show val C (List.ofFn y) i = y w from val_ofFn C y w]
        by_cases pin : i = v.val
        · have eq : w = v := Fin.ext pin
          simp only [zeroPin,ite_eq_left pin,eq,y,Function.update_self]
          exact val_ge (n := n) (by simp) (by simp [clamp,Circuit.size])
        · have ne : w ≠ v := fun h => pin (congrArg Fin.val h)
          rw [show zeroPin C v i = i by simp [zeroPin,pin],show val (clamp C v) (List.ofFn x) i = x w from val_ofFn _ _ w]
          simp [y,Function.update_of_ne ne]
      have keep : zeroPin C v i = i := by simp [zeroPin,show i ≠ v.val by omega]
      rw [keep]
      by_cases out : n + C.gates.length ≤ i
      · rw [val_ge (C := clamp C v) (n := n) (by simp) (by simpa [clamp] using out),
            val_ge (C := C) (by simp) out]
      obtain ⟨j,rfl⟩ : ∃ j, i = n+j := ⟨i-n,by omega⟩
      have hj : j < C.gates.length := by omega
      rw [val_gate (C := clamp C v) (n := n) (by simp) (by simpa [clamp] using hj),
          val_gate (C := C) (by simp) hj,clampAt hj]
      simp only [List.map_map]
      congr 1
      apply List.map_congr_left
      intro a _
      by_cases av : a = v.val
      · subst a
        have atV : val C (List.ofFn y) v.val = false := (val_ofFn C y v).trans (Function.update_self ..)
        simp [zeroPin,show ¬n+C.size < n+j by simp [Circuit.size]; omega,show v.val < n+j by omega,atV]
      · by_cases early : a < n+j
        · simpa [zeroPin,av,early] using ih a early
        · simp [zeroPin,av,early]
  exact sim C.output

def inc {n m : ℕ} (E : Finset (Fin n × Fin m)) (x : Fin (n+m) → Bool) :=
  decide (∃ p l, (p,l) ∈ E ∧ x (Fin.castAdd m p) = true ∧ x (Fin.natAdd n l) = true)

def removeVertex {n m : ℕ} (E : Finset (Fin n × Fin m)) (v : Fin (n+m)) :=
  E.filter fun (p,l) => Fin.castAdd m p ≠ v ∧ Fin.natAdd n l ≠ v

theorem restricted {n m : ℕ} (E : Finset (Fin n × Fin m)) (v : Fin (n+m)) (x : Fin (n+m) → Bool) :
    inc E (Function.update x v false) = inc (removeVertex E v) x := by
  apply Bool.eq_iff_iff.mpr
  simp only [inc,decide_eq_true_eq]
  constructor
  · rintro ⟨p,l,pl,px,lx⟩
    have pNe : Fin.castAdd m p ≠ v := by rintro eq; rw [eq,Function.update_self] at px; contradiction
    have lNe : Fin.natAdd n l ≠ v := by rintro eq; rw [eq,Function.update_self] at lx; contradiction
    rw [Function.update_of_ne pNe] at px
    rw [Function.update_of_ne lNe] at lx
    exact ⟨p,l,Finset.mem_filter.mpr ⟨pl,pNe,lNe⟩,px,lx⟩
  · rintro ⟨p,l,pl,px,lx⟩
    obtain ⟨edge,pNe,lNe⟩ := Finset.mem_filter.mp pl
    exact ⟨p,l,edge,(Function.update_of_ne pNe ..).trans px,(Function.update_of_ne lNe ..).trans lx⟩

def readers {d : ℕ} (C : Circuit) (v : Fin d) : Finset ℕ :=
  (Finset.range C.gates.length).filter fun j => v.val ∈ (gateAt C j).inputs

/-- Quantitative cofactor against arbitrary fan-in-two competitors: each
    distinct gate that directly reads v saves one gate. -/
theorem cofactorOfAgreement {n m : ℕ} {C : Circuit} (ao : IsAO2 (n+m) C) {E : Finset (Fin n × Fin m)}
    (v : Fin (n+m)) (computes : ∀ x, x v = false → circuitFun (n+m) C x = inc E x)
    (live : (removeVertex E v).Nonempty) :
    ∃ D : Circuit, FanInTwo D ∧ D.size + (readers C v).card ≤ C.size ∧
      ∀ x, circuitFun (n+m) D x = inc (removeVertex E v) x := by
  classical
  have legal : FanInTwo C := by
    intro g hg
    obtain andGate | orGate := ao.1 g hg
    · exact ⟨.inl andGate,(ao.2.2 g hg).le⟩
    · exact ⟨.inr (.inl orGate),(ao.2.2 g hg).le⟩
  have slots (t) (ht : t ∈ readers C v) : ∃ g, C.gates[t]? = some g ∧
      v.val ∈ g.inputs ∧ (g.op = GateOp.not → g.inputs.head? = some v.val) := by
    obtain ⟨mem,pin⟩ := Finset.mem_filter.mp ht
    have valid := Finset.mem_range.mp mem
    refine ⟨C.gates[t],List.getElem?_eq_getElem valid,?_,?_⟩
    · rwa [gateAt_eq valid] at pin
    · intro op
      rcases ao.1 _ (List.getElem_mem valid) with hand | hor <;> rw [op] at * <;> contradiction
  rcases PEqualNP.Outside.L_meta_5148 _ C v (readers C v) legal slots with const | result
  · obtain ⟨b,h⟩ := const
    have base (x : Fin (n+m) → Bool) : inc (removeVertex E v) x = b := by
      rw [←restricted,←computes _ (Function.update_self ..)]
      exact h _ (Function.update_self ..)
    obtain ⟨⟨p,l⟩,pl⟩ := live
    have z := base (fun _ => false)
    have o := base (fun _ => true)
    have hi : inc (removeVertex E v) (fun _ => true) = true :=
      decide_eq_true ⟨p,l,pl,rfl,rfl⟩
    simp [inc] at z
    rw [hi,z] at o; contradiction
  · obtain ⟨D,fan,count,eq⟩ := result
    refine ⟨clamp D v,clamp_fan D v fan,(clamp_size D v) ▸ count,?_⟩
    intro x
    rw [clamp_eval,←restricted,←computes _ (Function.update_self ..)]
    exact eq _ (Function.update_self ..)

/-- Quantitative cofactor against arbitrary fan-in-two competitors: each
    distinct gate that directly reads v saves one gate. -/
theorem cofactor {n m : ℕ} {C : Circuit} (ao : IsAO2 (n+m) C) {E : Finset (Fin n × Fin m)}
    (computes : ∀ x, circuitFun (n+m) C x = inc E x) (v : Fin (n+m))
    (live : (removeVertex E v).Nonempty) :
    ∃ D : Circuit, FanInTwo D ∧ D.size + (readers C v).card ≤ C.size ∧
      ∀ x, circuitFun (n+m) D x = inc (removeVertex E v) x := cofactorOfAgreement ao v (fun x _ => computes x) live

def represents {n m : ℕ} (G : SimpleGraph (Fin (n+m))) (E : Finset (Fin n × Fin m)) : Prop :=
  ∀ u v, G.Adj u v ↔ ∃ e ∈ E,
    (u = Fin.castAdd m e.1 ∧ v = Fin.natAdd n e.2) ∨
    (v = Fin.castAdd m e.1 ∧ u = Fin.natAdd n e.2)

def matching {n m : ℕ} (M : Finset (Fin n × Fin m)) : Prop :=
  (∀ e ∈ M, ∀ d ∈ M, e.1 = d.1 → e = d) ∧
  (∀ e ∈ M, ∀ d ∈ M, e.2 = d.2 → e = d)

theorem graphFacts {n m : ℕ} {G : SimpleGraph (Fin (n+m))} {E M : Finset (Fin n × Fin m)}
    (rep : represents G E) (sub : M ⊆ E) (mate : matching M) :
    G.edgeSet.ncard = E.card ∧ ∀ T : Finset (Fin (n+m)), CoverPromise.IsVertexCover G T → M.card ≤ T.card := by
  obtain ⟨H,adj,num,cov⟩ := PEqualNP.Outside.L_meta_3523 n m E M sub mate.1 mate.2
  have same : G = H := by ext a b; exact (rep a b).trans (adj a b).symm
  exact same ▸ ⟨num,cov⟩

theorem incGraph {n m : ℕ} {G : SimpleGraph (Fin (n+m))} {E : Finset (Fin n × Fin m)}
    (rep : represents G E) (x : Fin (n+m) → Bool) :
    inc E x = true ↔ ∃ u v, G.Adj u v ∧ x u = true ∧ x v = true := by
  rw [inc,decide_eq_true_eq]
  constructor
  · rintro ⟨p,l,pl,px,lx⟩
    exact ⟨_,_,(rep _ _).mpr ⟨(p,l),pl,.inl ⟨rfl,rfl⟩⟩,px,lx⟩
  · rintro ⟨u,v,uv,ux,vx⟩
    obtain ⟨p,mem,h | h⟩ := (rep u v).mp uv
    · obtain ⟨rfl,rfl⟩ := h; exact ⟨p.1,p.2,mem,ux,vx⟩
    · obtain ⟨rfl,rfl⟩ := h; exact ⟨p.1,p.2,mem,vx,ux⟩

theorem forestBound {n m : ℕ} {D : Circuit} (fan : FanInTwo D) {E M : Finset (Fin n × Fin m)}
    (eq : ∀ x, circuitFun (n+m) D x = inc E x) (sub : M ⊆ E) (mate : matching M) (live : E.Nonempty)
    (G : SimpleGraph (Fin (n+m))) (rep : represents G E) (forest : G.IsAcyclic) :
    E.card + M.card ≤ D.size + 1 := by
  classical
  obtain ⟨edges,covers⟩ := graphFacts rep sub mate
  obtain ⟨⟨p,l⟩,pl⟩ := live
  have nonempty : ∃ u w, G.Adj u w := ⟨_,_,(rep _ _).mpr ⟨(p,l),pl,.inl ⟨rfl,rfl⟩⟩⟩
  have small : HasCircuitSize (n+m) (PEqualNP.Outside.L_meta_3525.F G ∅) D.size := by
    refine ⟨D,fan,le_refl _,?_⟩
    intro x
    rw [Bool.eq_iff_iff,PEqualNP.Outside.L_meta_3525.F_true]
    change (circuitFun (n+m) D x = true) ↔ _
    rw [eq,incGraph rep]
    simp
  have bound := PEqualNP.Outside.L_meta_3525.claimQ _ _ G ∅ _ _ rfl forest
    (fun _ _ _ => Finset.notMem_empty _) covers (.inr nonempty) small
  rw [edges,Finset.card_empty,Nat.zero_add] at bound
  exact bound

/-- Any feedback vertex whose deletion leaves a nonempty forest yields
    a lower bound with a refund equal to the number of distinct raw readers. -/
theorem feedbackForest {n m : ℕ} {C : Circuit} (ao : IsAO2 (n+m) C) {E M : Finset (Fin n × Fin m)}
    (computes : ∀ x, circuitFun (n+m) C x = inc E x) (sub : M ⊆ E) (mate : matching M)
    (v : Fin (n+m)) (live : (removeVertex E v).Nonempty)
    (G : SimpleGraph (Fin (n+m))) (rep : represents G (removeVertex E v)) (forest : G.IsAcyclic) :
    (removeVertex E v).card + (removeVertex M v).card + (readers C v).card ≤ C.size + 1 := by
  classical
  have sub' : removeVertex M v ⊆ removeVertex E v :=
    fun _ h => Finset.mem_filter.mpr ⟨sub (Finset.mem_filter.mp h).1,(Finset.mem_filter.mp h).2⟩
  have mate' : matching (removeVertex M v) :=
    ⟨fun e he d hd => mate.1 e (Finset.mem_filter.mp he).1 d (Finset.mem_filter.mp hd).1,
     fun e he d hd => mate.2 e (Finset.mem_filter.mp he).1 d (Finset.mem_filter.mp hd).1⟩
  obtain ⟨D,fan,drop,eq⟩ := cofactor ao computes v live
  have bound := forestBound fan eq sub' mate' live G rep forest
  omega

end Plane2872.Restriction
