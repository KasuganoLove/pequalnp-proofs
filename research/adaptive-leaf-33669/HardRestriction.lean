import Mathlib

namespace AdaptiveLeaf33669.HardRestriction

abbrev Edge (k : ℕ) := Fin k × Fin k

def ends {k : ℕ} (e : Edge k) : Finset (Fin k) := {e.1, e.2}

def matching {k : ℕ} (M : Finset (Edge k)) : Prop :=
  ∀ e ∈ M, ∀ f ∈ M, e ≠ f → Disjoint (ends e) (ends f)

/-- The canonical function on one sample, after indexing by transposition pairs.
    For equality, `base` is the diagonal hit. For crown it also includes the last row. -/
def answer {k : ℕ} (crown base : Bool) (hits M : Finset (Edge k)) : Bool :=
  let active := base || decide ((M ∩ hits).Nonempty)
  if crown then !active else active

theorem answer_eq_crown_iff {k : ℕ} (crown base : Bool) (hits M : Finset (Edge k)) :
    answer crown base hits M = crown ↔ base = false ∧ Disjoint M hits := by
  have nohit : ¬(M ∩ hits).Nonempty ↔ Disjoint M hits := by
    rw [Finset.not_nonempty_iff_eq_empty, Finset.disjoint_iff_inter_eq_empty]
  cases crown <;> cases base <;> simp [answer, ← nohit]

variable {k : ℕ} {τ : Type*}

def hardFits (crown : Bool) (base : τ → Bool) (hits : τ → Finset (Edge k))
    (hard : List τ) (M : Finset (Edge k)) : Prop :=
  ∀ z ∈ hard, answer crown (base z) (hits z) M = crown

theorem hardFits_iff (crown : Bool) (base : τ → Bool) (hits : τ → Finset (Edge k))
    (hard : List τ) (M : Finset (Edge k)) :
    hardFits crown base hits hard M ↔
      (∀ z ∈ hard, base z = false) ∧ (∀ e ∈ M, ∀ z ∈ hard, e ∉ hits z) := by
  constructor
  · intro fit
    refine ⟨fun z hz => ((answer_eq_crown_iff _ _ _ _).mp (fit z hz)).1, ?_⟩
    intro e he z hz
    exact Finset.disjoint_left.mp ((answer_eq_crown_iff _ _ _ _).mp (fit z hz)).2 he
  · rintro ⟨empty, allowed⟩ z hz
    exact (answer_eq_crown_iff _ _ _ _).mpr ⟨empty z hz, Finset.disjoint_left.mpr
      (fun e he => allowed e he z hz)⟩

theorem hardFits_subset (crown : Bool) (base : τ → Bool) (hits : τ → Finset (Edge k))
    (hard : List τ) {S T : Finset (Edge k)} (hST : S ⊆ T)
    (fit : hardFits crown base hits hard T) : hardFits crown base hits hard S := by
  have h := (hardFits_iff _ _ _ _ _).mp fit
  exact (hardFits_iff _ _ _ _ _).mpr ⟨h.1,fun e he => h.2 e (hST he)⟩

/-- `E` is the original pair set, `P` the true path queries, and `B` the false ones. -/
noncomputable def residual (E P B : Finset (Edge k)) (hits : τ → Finset (Edge k))
    (hard : List τ) : Finset (Edge k) := by
  classical
  exact E.filter fun e => e ∉ P ∧ e ∉ B ∧ (∀ p ∈ P, Disjoint (ends e) (ends p)) ∧
    ∀ z ∈ hard, e ∉ hits z

private theorem mem_residual {E P B : Finset (Edge k)} {hits : τ → Finset (Edge k)}
    {hard : List τ} {e : Edge k} : e ∈ residual E P B hits hard ↔
    e ∈ E ∧ e ∉ P ∧ e ∉ B ∧ (∀ p ∈ P, Disjoint (ends e) (ends p)) ∧
      ∀ z ∈ hard, e ∉ hits z := by classical simp [residual]

/-- A full matching compatible with the observations and the signed path.
    Repeated queries are represented by `P` and `B` without multiplicity. -/
def admissible (E P B : Finset (Edge k)) (crown : Bool) (base : τ → Bool)
    (hits : τ → Finset (Edge k)) (hard : List τ) (M : Finset (Edge k)) : Prop :=
  M ⊆ E ∧ matching M ∧ P ⊆ M ∧ Disjoint M B ∧ hardFits crown base hits hard M

theorem forced_admissible {E P B M : Finset (Edge k)} {crown : Bool} {base : τ → Bool}
    {hits : τ → Finset (Edge k)} {hard : List τ}
    (h : admissible E P B crown base hits hard M) : admissible E P B crown base hits hard P := by
  obtain ⟨allowed, matchM, sub, ban, fit⟩ := h
  exact ⟨sub.trans allowed, fun e he f hf => matchM e (sub he) f (sub hf), Finset.Subset.rfl,
    Finset.disjoint_left.mpr (fun e he => Finset.disjoint_left.mp ban (sub he)),
    hardFits_subset _ _ _ _ sub fit⟩

theorem subtract {E P B M : Finset (Edge k)} {crown : Bool} {base : τ → Bool}
    {hits : τ → Finset (Edge k)} {hard : List τ}
    (h : admissible E P B crown base hits hard M) :
    M = P ∪ (M \ P) ∧ (M \ P ⊆ residual E P B hits hard) ∧ matching (M \ P) := by
  obtain ⟨allowed, matchM, sub, ban, fit⟩ := h
  have nonhit := ((hardFits_iff _ _ _ _ _).mp fit).2
  refine ⟨?_, ?_, fun e he f hf => matchM e (Finset.mem_sdiff.mp he).1 f (Finset.mem_sdiff.mp hf).1⟩
  · exact (Finset.union_sdiff_of_subset sub).symm
  · intro e he
    obtain ⟨hm,hp⟩ := Finset.mem_sdiff.mp he
    exact mem_residual.mpr ⟨allowed hm, hp, Finset.disjoint_left.mp ban hm,
      fun p hmem => matchM e hm p (sub hmem) (fun eqn => hp (eqn ▸ hmem)), nonhit e hm⟩

theorem extend {E P B U : Finset (Edge k)} {crown : Bool} {base : τ → Bool}
    {hits : τ → Finset (Edge k)} {hard : List τ}
    (feasible : admissible E P B crown base hits hard P)
    (allowed : U ⊆ residual E P B hits hard) (matchU : matching U) :
    admissible E P B crown base hits hard (P ∪ U) := by
  obtain ⟨within,matchP,_,ban,fit⟩ := feasible
  have hu {e : Edge k} (he : e ∈ U) := mem_residual.mp (allowed he)
  refine ⟨Finset.union_subset within (fun e he => (hu he).1), ?_, Finset.subset_union_left,
    Finset.disjoint_left.mpr ?_, ?_⟩
  · intro e he f hf ne
    rcases Finset.mem_union.mp he with he | he <;> rcases Finset.mem_union.mp hf with hf | hf
    · exact matchP e he f hf ne
    · exact ((hu hf).2.2.2.1 e he).symm
    · exact (hu he).2.2.2.1 f hf
    · exact matchU e he f hf ne
  · intro e he
    rcases Finset.mem_union.mp he with hp | hx
    · exact Finset.disjoint_left.mp ban hp
    · exact (hu hx).2.2.1
  · obtain ⟨silent, ph⟩ := (hardFits_iff _ _ _ _ _).mp fit
    apply (hardFits_iff _ _ _ _ _).mpr
    refine ⟨silent,?_⟩
    intro e he
    rcases Finset.mem_union.mp he with hp | hx
    · exact ph e hp
    · exact (hu hx).2.2.2.2

/-- Every submatching in the residual coordinates of a reachable leaf is physically feasible
    once canonical matching realizability is supplied. -/
theorem restricted_cube {E P B M : Finset (Edge k)} {crown : Bool} {base : τ → Bool}
    {hits : τ → Finset (Edge k)} {hard : List τ}
    (h : admissible E P B crown base hits hard M) (U : Finset (Edge k)) (sub : U ⊆ M \ P) :
    admissible E P B crown base hits hard (P ∪ U) := by
  obtain ⟨_, allowed, m⟩ := subtract h
  exact extend (forced_admissible h) (sub.trans allowed)
    (fun e he f hf => m e (sub he) f (sub hf))

/-- This form applies directly to the downward closure of the physically realized probe sets
    (the checked `S.fits_down` lemma in L-meta-33641). It needs no canonical evaluation formula. -/
theorem realized_subcube {α F : Type*} [DecidableEq α] (fits : F → Prop) (probe : F → Finset α)
    (down : ∀ (s t : Finset α), s ⊆ t → (∃ f, fits f ∧ probe f = t) → ∃ f, fits f ∧ probe f = s)
    {f : F} (hf : fits f) (P B : Finset α) (selected : P ⊆ probe f) (banned : Disjoint (probe f) B)
    (U : Finset α) (sub : U ⊆ probe f \ P) :
    ∃ g, fits g ∧ probe g = P ∪ U ∧ P ⊆ probe g ∧ Disjoint (probe g) B := by
  have within : P ∪ U ⊆ probe f := Finset.union_subset selected (sub.trans Finset.sdiff_subset)
  obtain ⟨g, yes, eqn⟩ := down (P ∪ U) (probe f) within ⟨f,hf,rfl⟩
  refine ⟨g, yes, eqn, ?_, ?_⟩
  · rw [eqn]
    exact Finset.subset_union_left
  · rw [eqn]
    exact Finset.disjoint_left.mpr (fun _ he => Finset.disjoint_left.mp banned (within he))

end AdaptiveLeaf33669.HardRestriction
