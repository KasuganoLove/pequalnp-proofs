import FinalProjectionCertificates
import Upper124910

namespace PEqualNP.Research.OneNot124910

theorem exact_minimum_fourteen :
(∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.FanInTwo C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 12 C ∧
  PEqualNP.NotBracket.notCount C ≤ 1 ∧
  C.size ≤ 14 ∧
  PEqualNP.Represents.Represents (fun (i j : Fin 6) => Nat.testBit 13341038215 (6 * i.val + j.val)) C) ∧
(∀ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.FanInTwo C →
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 12 C →
  PEqualNP.NotBracket.notCount C ≤ 1 →
  PEqualNP.Represents.Represents (fun (i j : Fin 6) => Nat.testBit 13341038215 (6 * i.val + j.val)) C →
  14 ≤ C.size) := by
  refine ⟨upper, ?_⟩
  intro C hF _hEarlier hNot hRep
  exact PEqualNP.Research.NotBudgetSoundness.oneNotLower14_of_refute
    PEqualNP.Research.RootProjection.no_thirteen_with_one_not C hF hNot hRep

end PEqualNP.Research.OneNot124910
