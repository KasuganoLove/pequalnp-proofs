import Physical33641
import TreeCertificate

namespace AdaptiveLeaf33669

open PEqualNP.Outside.L_meta_33641

theorem classified_bad_leaf {k : ℕ} {c : Bool} (hk : 2 ≤ k) (hc : c = true → 7 ≤ k)
    (hard : List (S.Obs k c)) (soft : List (S.Obs k c × Bool))
    (tree : List (List Bool × S.E k)) (unique : (tree.map Prod.fst).Nodup)
    (bad : ¬ ∀ a, ∃ (b : ℤ) (w : S.E k → ℤ), ∀ f : S.Fn k c,
      S.fits hard f → walk tree (S.probe k c f) [] (List.range tree.length) = a →
      S.scoreP soft f = b + (S.probe k c f).sum w) :
    ∃ (a : List Bool) (P T : Finset (S.E k)) (cube : Finset (S.E k) → S.Fn k c),
      P = ((tree.filter (fun t => (t.1 ++ [true]).isPrefixOf a)).map Prod.snd).toFinset ∧
      Disjoint P T ∧ 2 ≤ T.card ∧
      (∀ U ⊆ T, S.fits hard (cube U) ∧
        walk tree (S.probe k c (cube U)) [] (List.range tree.length) = a ∧
        S.probe k c (cube U) = P ∪ U) ∧
      T.powerset.sum (fun U => (-1 : ℤ) ^ (T.card-U.card) * S.scoreP soft (cube U)) ≠ 0 := by
  apply tree_cube tree unique (List.range tree.length) (S.fits hard) (S.probe k c) (S.scoreP soft)
  · intro s t sub real
    exact S.fits_down hk hc hard sub real
  · intro f g hf hg same
    rw [S.tracks_score hk hc soft hf.1,S.tracks_score hk hc soft hg.1,same]
  · exact bad

set_option maxRecDepth 12000 in
/-- The certificate-existence portion of the desk statement, with its physical
    circuit bounds, hard and soft samples, and adaptive route. -/
theorem posted_bad_leaf :
let pairs := fun n : Nat => (List.finRange n).flatMap (fun i =>
  ((List.finRange n).filter (fun j => decide (i < j))).map (fun j => (i,j)))
∀ (k : Nat) (crown : Bool), 2 ≤ k → (crown = true → 7 ≤ k) →
  let nr := if crown then k+2 else k
  let nc := if crown then k+1 else k
  let A := fun (i : Fin nr) (j : Fin nc) => if crown then
    decide (i.val ≠ k+1 ∧ ¬ (i.val < k ∧ i.val = j.val)) else decide (i.val = j.val)
  let Fn := (Fin nr → Bool) → (Fin nc → Bool) → Bool
  let eligible := fun f : Fn => ∃ C : PEqualNP.CircuitLowerBounds.Circuit,
    (if crown then PEqualNP.MetaComplexity.FanInTwo C ∧ C.size ≤ 2*k+1 else PEqualNP.MetaComplexity.Monotone2 C ∧ C.size+1 ≤ 2*k) ∧
    PEqualNP.Represents.Represents A C ∧ ∀ x y, f x y = C.eval (List.ofFn x ++ List.ofFn y)
  ∀ (hard : List ((Fin nr → Bool) × (Fin nc → Bool)))
    (soft : List (((Fin nr → Bool) × (Fin nc → Bool)) × Bool)),
  let fits := fun f : Fn => eligible f ∧ ∀ h ∈ hard, f h.1 h.2 = crown
  let score := fun f : Fn => (soft.filter (fun t => decide (f t.1.1 t.1.2 = t.2))).length
  let probe := fun f : Fn => (pairs k).toFinset.filter (fun e =>
    f (fun i => decide (i.val = e.1.val ∨ i.val = e.2.val)) (fun _ => false) = !crown)
  let vs := (pairs k).toFinset
  ∀ tree : List (List Bool × (Fin k × Fin k)),
  let keys := tree.map Prod.fst
  keys.Nodup → (∀ a e, (a,e) ∈ tree → e ∈ vs) →
  (∀ a bit, a ++ [bit] ∈ keys → a ∈ keys) →
  let atNode := fun (a : List Bool) => (tree.find? (fun r => decide (r.1 = a))).map Prod.snd
  let route := fun f : Fn => (List.range tree.length).foldl (fun a _ =>
    (atNode a).elim a (fun e => a ++ [decide (e ∈ probe f)])) ([] : List Bool)
  let good := ∀ a : List Bool, ∃ (b : Int) (w : Fin k × Fin k → Int), ∀ f : Fn,
    fits f → route f = a → (score f : Int) = b + (probe f).sum w
  ¬good → ∃ (a : List Bool) (P T : Finset (Fin k × Fin k)) (cube : Finset (Fin k × Fin k) → Fn),
    P = ((tree.filter (fun t => (t.1 ++ [true]).isPrefixOf a)).map Prod.snd).toFinset ∧
    Disjoint P T ∧ 2 ≤ T.card ∧
    (∀ U ⊆ T, fits (cube U) ∧ route (cube U) = a ∧ probe (cube U) = P ∪ U) ∧
    T.powerset.sum (fun U => (-1 : Int)^(T.card-U.card)*(score (cube U) : Int)) ≠ 0 := by
  intro pairs k crown hk hc nr nc A Fn eligible hard soft fits score probe vs tree
    keys unique _ _ atNode route good bad
  exact classified_bad_leaf hk hc hard soft tree unique bad

end AdaptiveLeaf33669
