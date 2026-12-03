import ColdBridge
import SmallBudget
import SetList
import PlaneCoordinates
import Posted18862

namespace PostedImplication2082
open ColdFlag2082 PlaneCoordinates2082

private theorem positive : Boundary18862.target.Nonempty := ⟨fun _ => true,0,0,by unfold Boundary18862.Inc; decide,rfl,rfl⟩

private theorem negative : Boundary18862.targetᶜ.Nonempty := by
  refine ⟨fun _ => false,?_⟩
  rintro ⟨_,_,_,h,_⟩
  contradiction

/-- In the exact posted conventions, the negated double-read witness implies the
    62-step set-program terminal-intersection obstruction. -/
theorem posted_transfer (h2082 : ¬ FlagTransport2082.Posted) : Boundary18862.posted := by
  classical
  change ∀ xs : List (Set Mask), xs.length ≤ 62 → Boundary18862.legal xs →
    ∀ a ∈ Boundary18862.inputs ∪ (↑xs.toFinset : Set (Set Mask)),
    ∀ b ∈ Boundary18862.inputs ∪ (↑xs.toFinset : Set (Set Mask)), a ∩ b ≠ Boundary18862.target
  intro xs hs hv a ha b hb eqn
  obtain ⟨C,ao,nd,_,correct,price⟩ := SetList2082.compile_terminal sigma xs hs hv ha hb eqn positive negative
  have ev : ∀ x : Mask, C.eval (List.ofFn x) = true ↔ x ∈ ColdFlag2082.target := fun x =>
    (correct x).trans (transport_target x)
  apply h2082
  rcases price with small | ⟨sz,j,hj,ho,ha⟩
  · exact SmallBudget2082.any_at_most_62 C small ao nd ev
  · exact ColdBridge2082.witness_of_terminal_and C sz ao nd hj ho ha ev

end PostedImplication2082
