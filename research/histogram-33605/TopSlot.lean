import Physical33641
import Permanent32063

namespace Histogram33605.TopSlot

open PEqualNP.Outside.L_meta_33641
open PEqualNP.Outside.L_meta_32063
open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity PEqualNP.Represents

abbrev Edge (k : ℕ) := Fin k × Fin k
abbrev Sample (k : ℕ) := Finset (Fin k) × Finset (Fin k)
abbrev Fn (k : ℕ) := (Fin k → Bool) → (Fin k → Bool) → Bool

def tag {k : ℕ} (e : Edge k) : ℕ × ℕ := (e.1.val,e.2.val)

theorem tag_injective (k : ℕ) : Function.Injective (@tag k) :=
  fun _ _ h => Prod.ext (Fin.ext (congrArg Prod.fst h)) (Fin.ext (congrArg Prod.snd h))

def negative {k : ℕ} (G : Finset (ℕ × ℕ)) : List (Sample k) :=
  ((S.Vlist k).filter (fun e => decide (tag e ∉ G))).map (fun e => (Circ.ends e,∅))

def obs {k : ℕ} (f : Fn k) (R T : Finset (Fin k)) : Bool :=
  f (fun i => decide (i ∈ R)) (fun i => decide (i ∈ T))

def eligible (k : ℕ) (f : Fn k) := ∃ C : Circuit, Monotone2 C ∧ C.size+1 ≤ 2*k ∧
  Represents (fun i j : Fin k => decide (i=j)) C ∧ ∀ x y, f x y=C.eval (List.ofFn x ++ List.ofFn y)

def size {k : ℕ} (f : Fn k) := (Finset.univ.filter fun e : Edge k =>
  e.1 < e.2 ∧ obs f (Circ.ends e) ∅ = true).card

def fits {k : ℕ} (G : Finset (ℕ × ℕ)) (f : Fn k) :=
  eligible k f ∧ ∀ z ∈ negative (k:=k) G, obs f z.1 z.2 = false

private theorem eligible_eq {k} {f : Fn k} : eligible k f ↔ S.eligible k false f := by
  simp [eligible, S.eligible, S.X, S.Y, S.nr, S.nc, Fin.val_inj, and_assoc]

private theorem pair_mem {k} (f : Fn k) (e : Edge k) (ord : e.1 < e.2) :
    e ∈ S.probe k false f ↔ obs f (Circ.ends e) ∅ = true := by
  simp [S.probe, S.ord, ord, obs, Circ.ends, S.nr, S.nc, Fin.val_inj]

private theorem size_eq {k} (f : Fn k) : size f = (S.probe k false f).card := by
  unfold size
  congr 1
  ext e
  by_cases ord : e.1 < e.2
  · simp [pair_mem f e ord, ord]
  · simp [S.probe, S.ord, ord]

private theorem fits_iff {k} (G : Finset (ℕ × ℕ)) (f : Fn k) : fits G f ↔
    S.eligible k false f ∧ ∀ e ∈ S.probe k false f, tag e ∈ G := by
  constructor
  · rintro ⟨elig, no⟩
    refine ⟨eligible_eq.mp elig, ?_⟩
    intro e he
    by_contra ng
    have ord := S.ord.mp ((Finset.mem_filter.mp he).1)
    have negativeMem : (Circ.ends e,∅) ∈ negative (k:=k) G := by
      apply List.mem_map.mpr
      exact ⟨e,List.mem_filter.mpr ⟨List.mem_toFinset.mp (S.ord.mpr ord), decide_eq_true ng⟩, rfl⟩
    exact Bool.noConfusion (((pair_mem f e ord).mp he).symm.trans (no _ negativeMem))
  · rintro ⟨elig, allowed⟩
    refine ⟨eligible_eq.mpr elig, ?_⟩
    intro z hz
    obtain ⟨e, hm, rfl⟩ := List.mem_map.mp hz
    obtain ⟨inV, forbidden⟩ := List.mem_filter.mp hm
    have ord := S.ord.mp (List.mem_toFinset.mpr inV)
    apply Bool.eq_false_iff.mpr
    intro high
    exact of_decide_eq_true forbidden (allowed e ((pair_mem f e ord).mpr high))

private theorem disjoint_iff {k} (e f : Edge k) : Disjoint (Circ.ends e) (Circ.ends f) ↔
    Disjoint (L924.verts (tag e)) (L924.verts (tag f)) := by
  simp [Circ.ends, L924.verts, tag, Fin.val_inj]

private theorem valid_iff {k} (M : Finset (Edge k)) (ord : M ⊆ S.V k) :
    S.Valid M ↔ L924.IsMatch (M.image tag) := by
  constructor
  · intro h e he f hf ne
    obtain ⟨a,ha,rfl⟩ := Finset.mem_image.mp he
    obtain ⟨b,hb,rfl⟩ := Finset.mem_image.mp hf
    exact (disjoint_iff a b).mp (h.2.2 _ (Finset.mem_image_of_mem _ ha) _ (Finset.mem_image_of_mem _ hb)
      (fun eqn => ne (congrArg tag (Circ.ends_injective a b (S.ord.mp (ord ha)) (S.ord.mp (ord hb)) eqn))))
  · intro h
    refine ⟨ord, ?_, ?_⟩
    · intro e he
      obtain ⟨a,ha,rfl⟩ := Finset.mem_image.mp he
      simp [Circ.ends, (S.ord.mp (ord ha)).ne]
    · intro e he f hf ne
      obtain ⟨a,ha,rfl⟩ := Finset.mem_image.mp he
      obtain ⟨b,hb,rfl⟩ := Finset.mem_image.mp hf
      exact (disjoint_iff a b).mpr (h _ (Finset.mem_image_of_mem _ ha) _ (Finset.mem_image_of_mem _ hb)
        (fun eqn => ne (congrArg Circ.ends (tag_injective k eqn))))

private theorem probe_injective {k : ℕ} (hk : 2 ≤ k) {f g : Fn k} (hf : S.eligible k false f)
    (hg : S.eligible k false g) (eq : S.probe k false f = S.probe k false g) : f=g := by
  funext x y
  have fLaw := (S.classifies hk (by simp) hf).2 (x,y)
  have gLaw := (S.classifies hk (by simp) hg).2 (x,y)
  rw [eq] at fLaw
  exact Bool.eq_iff_iff.mpr (fLaw.trans gLaw.symm)

/-- For negative two-name tests forbidding exactly the nonedges, the complete physical
    histogram agrees with the size distribution of matchings of the allowed graph. -/
theorem negative_histogram {k : ℕ} (hk : 2 ≤ k) (G : Finset (ℕ × ℕ))
    (bounded : ∀ e ∈ G, e.1 < e.2 ∧ e.2 < k) (s : ℕ) :
    Nat.card {f : Fn k // fits G f ∧ size f = s} =
      ((G.powerset.filter L924.IsMatch).filter (fun M => M.card = s)).card := by
  classical
  rw [Nat.card_eq_fintype_card, Fintype.card_subtype]
  refine Finset.card_bij (fun f _ => (S.probe k false f).image tag) ?_ ?_ ?_
  · intro f hf
    obtain ⟨fit,sz⟩ := (Finset.mem_filter.mp hf).2
    obtain ⟨elig,sub⟩ := (fits_iff G f).mp fit
    have valid := (S.classifies hk (by simp) elig).1
    refine Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr ?_,
      (valid_iff _ valid.1).mp valid⟩,?_⟩
    · rintro e he
      obtain ⟨a,ha,rfl⟩ := Finset.mem_image.mp he
      exact sub a ha
    · simpa [Finset.card_image_of_injective _ (tag_injective k),size_eq] using sz
  · intro f hf g hg eq
    refine probe_injective hk ((fits_iff G f).mp (Finset.mem_filter.mp hf).2.1).1
      ((fits_iff G g).mp (Finset.mem_filter.mp hg).2.1).1 ?_
    exact Finset.image_injective (tag_injective k) eq
  · intro T ht
    obtain ⟨ht, cardT⟩ := Finset.mem_filter.mp ht
    obtain ⟨sub,matchT⟩ := Finset.mem_filter.mp ht
    have inG := Finset.mem_powerset.mp sub
    let M := (S.V k).filter (fun e => tag e ∈ T)
    have within : M ⊆ S.V k := Finset.filter_subset _ _
    have back : M.image tag = T := by
      ext t
      constructor
      · intro hit
        obtain ⟨e,he,rfl⟩ := Finset.mem_image.mp hit
        exact (Finset.mem_filter.mp he).2
      · intro hit
        obtain ⟨a,b⟩ := t
        obtain ⟨lt,bd⟩ := bounded (a,b) (inG hit)
        let e : Edge k := (⟨a,by dsimp at *; omega⟩,⟨b,bd⟩)
        exact Finset.mem_image.mpr ⟨e,Finset.mem_filter.mpr ⟨S.ord.mpr lt,hit⟩,rfl⟩
    have valid := (valid_iff M within).mpr (back ▸ matchT)
    obtain ⟨f,eligible,images,_⟩ := S.realizes hk (c:=false) (by simp) valid
    refine ⟨f,Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_,?_⟩,?_⟩
    · refine (fits_iff G f).mpr ⟨eligible,?_⟩
      intro e he
      have hm : e ∈ M := images ▸ he
      have ht : tag e ∈ M.image tag := Finset.mem_image_of_mem _ hm
      exact inG (back ▸ ht)
    · exact (size_eq (k:=k) f).trans ((congrArg Finset.card images).trans
        ((Finset.card_image_of_injective M (tag_injective k)).symm.trans ((congrArg Finset.card back).trans cardT)))
    · rw [images,back]

/-- The last physical slot on 2n names is precisely the 0/1 permanent. -/
theorem top_slot (n : ℕ) (hn : 0 < n) (A : Fin n → Fin n → Bool) :
    Nat.card {f : Fn (2*n) // fits (Bridge.edgeSet A) f ∧ size f = n} =
      Matrix.permanent (fun i j => (A i j).toNat) :=
  (negative_histogram (by omega : 2 ≤ 2*n) (Bridge.edgeSet A) (Bridge.edgeSet_lt A) n).trans
    (Bridge.m_n_eq_permanent n A)

end Histogram33605.TopSlot
