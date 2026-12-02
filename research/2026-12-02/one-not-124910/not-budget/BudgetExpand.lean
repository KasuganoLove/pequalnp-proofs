import BudgetSearch

namespace PEqualNP.Research.NotBudgetSoundness

open PEqualNP.Outside.V_meta_125422__k13_aux
open PEqualNP.Research.NotBudgetCompute

/- Each state carries its remaining NOT budget.  Expanding a list of states
preserves the exact child lists used by stepN, including the decremented budget
of unary children. -/
theorem expand_refuteN (strongZero : Bool) (cell target ngoal m60 guard k : Nat)
    (L : List (Nat × St))
    (h1 : L.all (fun s => !isGoalW target s.2.ws) = true)
    (h2 : (L.flatMap (fun s => kidsN strongZero cell m60 guard (k + 2) s.1 s.2)).all
      (fun s => !noptN strongZero cell target ngoal m60 guard
        (k + 2) s.1 s.2.ls s.2.pz s.2.ws) = true) :
    L.all (fun s => !noptN strongZero cell target ngoal m60 guard
      (k + 3) s.1 s.2.ls s.2.pz s.2.ws) = true := by
  rw [List.all_eq_true]
  intro s hs
  change !stepN strongZero cell target m60 guard (k + 2) s.1
    (noptN strongZero cell target ngoal m60 guard (k + 2))
    s.2.ls s.2.pz s.2.ws = true
  rw [stepN_eq]
  have hng : isGoalW target s.2.ws = false := by
    simpa using List.all_eq_true.mp h1 s hs
  rw [hng, Bool.false_or, Bool.not_eq_true']
  cases h : (kidsN strongZero cell m60 guard (k + 2) s.1 s.2).any
      (fun c => noptN strongZero cell target ngoal m60 guard
        (k + 2) c.1 c.2.ls c.2.pz c.2.ws)
  · rfl
  · exfalso
    obtain ⟨c, hc, hnc⟩ := List.any_eq_true.mp h
    have hm : c ∈ L.flatMap
        (fun s => kidsN strongZero cell m60 guard (k + 2) s.1 s.2) :=
      List.mem_flatMap.mpr ⟨s, hs, hc⟩
    have hfalse := List.all_eq_true.mp h2 c hm
    simp [hnc] at hfalse

/- These interfaces assemble independently checked contiguous slices of the
actual Lean child list.  A numerical profile selects slice boundaries only;
it is not used to establish membership or exhaustive coverage. -/
theorem all_take_drop_merge {α : Type*} (L : List α) (p : α → Bool) (n : Nat)
    (ht : (L.take n).all p = true)
    (hd : (L.drop n).all p = true) : L.all p = true := by
  calc
    L.all p = (L.take n ++ L.drop n).all p :=
      congrArg (fun xs => xs.all p) (List.take_append_drop n L).symm
    _ = true := by simp only [List.all_append, ht, hd, Bool.and_self]

theorem all_drop_take_merge {α : Type*} (L : List α) (p : α → Bool)
    (start count : Nat)
    (ht : ((L.drop start).take count).all p = true)
    (hd : (L.drop (start + count)).all p = true) :
    (L.drop start).all p = true := by
  apply all_take_drop_merge (L.drop start) p count ht
  simpa only [List.drop_drop] using hd

theorem all_drop_of_length_le {α : Type*} (L : List α) (p : α → Bool) (n : Nat)
    (hlen : L.length ≤ n) : (L.drop n).all p = true := by
  simp only [List.drop_eq_nil_of_le hlen, List.all_nil]

end PEqualNP.Research.NotBudgetSoundness
