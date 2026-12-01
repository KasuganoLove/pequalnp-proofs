import Mathlib.Tactic.FinCases
import Mathlib.Data.Fintype.Fin
import PEqualNP.Defs.UniformTemplate

namespace PEqualNP.UniformTemplateResearch

open PEqualNP.UniformTemplate

def baseline11 : List Rule :=
  [.E 1 2, .eq 1 2, .or 1 2, .prev 10, .prev 4,
   .prev 5, .prev 6, .not 7, .ex 1 8, .and 3 9, .ex 2 9]

def ordered9 : List Rule :=
  [.E 1 2, .prev 7, .lt 2 1, .and 2 1, .not 4,
   .and 5 3, .ex 2 6, .ex 1 7, .or 5 8]

def unordered10 : List Rule :=
  [.E 1 2, .eq 1 2, .or 2 1, .prev 9, .ex 1 4,
   .ex 2 5, .and 3 5, .prev 7, .not 8, .or 1 6]

def rightExceptK2 (rules : List Rule) : Bool :=
  (List.range 4).all fun k =>
    let n := k + 1
    (List.range (2 ^ (n * (n - 1) / 2))).all fun m =>
      if n == 2 && m == 1 then true
      else answer n 2 m rules == threeCol n m

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem baseline11_each_graph
    (k : Fin 4)
    (m : Fin (2 ^ ((k.val + 1) * ((k.val + 1) - 1) / 2))) :
    (answer (k.val + 1) 2 m.val baseline11 == threeCol (k.val + 1) m.val) = true := by
  fin_cases k <;> fin_cases m <;> decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem baseline11_verified :
    baseline11.length = 11 ∧
    WellFormed 2 false baseline11 = true ∧
    rightTo 4 2 baseline11 = true := by
  refine ⟨by decide +kernel, by decide +kernel, ?_⟩
  unfold rightTo
  rw [List.all_eq_true]
  intro k hk
  rw [List.all_eq_true]
  intro m hm
  exact baseline11_each_graph ⟨k, List.mem_range.mp hk⟩ ⟨m, List.mem_range.mp hm⟩

theorem ordered9_grammar :
    ordered9.length = 9 ∧ WellFormed 2 true ordered9 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem ordered9_K2_counterexample :
    answer 2 2 1 ordered9 = false ∧ threeCol 2 1 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem ordered9_each_other_graph
    (k : Fin 4)
    (m : Fin (2 ^ ((k.val + 1) * ((k.val + 1) - 1) / 2))) :
    (if (k.val + 1) == 2 && m.val == 1 then true
     else answer (k.val + 1) 2 m.val ordered9 == threeCol (k.val + 1) m.val) = true := by
  fin_cases k <;> fin_cases m <;> decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem ordered9_other_graphs : rightExceptK2 ordered9 = true := by
  unfold rightExceptK2
  rw [List.all_eq_true]
  intro k hk
  rw [List.all_eq_true]
  intro m hm
  exact ordered9_each_other_graph ⟨k, List.mem_range.mp hk⟩ ⟨m, List.mem_range.mp hm⟩

theorem unordered10_grammar :
    unordered10.length = 10 ∧ WellFormed 2 false unordered10 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem unordered10_K2_counterexample :
    answer 2 2 1 unordered10 = false ∧ threeCol 2 1 = true := by
  decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem unordered10_each_other_graph
    (k : Fin 4)
    (m : Fin (2 ^ ((k.val + 1) * ((k.val + 1) - 1) / 2))) :
    (if (k.val + 1) == 2 && m.val == 1 then true
     else answer (k.val + 1) 2 m.val unordered10 == threeCol (k.val + 1) m.val) = true := by
  fin_cases k <;> fin_cases m <;> decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem unordered10_other_graphs : rightExceptK2 unordered10 = true := by
  unfold rightExceptK2
  rw [List.all_eq_true]
  intro k hk
  rw [List.all_eq_true]
  intro m hm
  exact unordered10_each_other_graph ⟨k, List.mem_range.mp hk⟩ ⟨m, List.mem_range.mp hm⟩

end PEqualNP.UniformTemplateResearch
