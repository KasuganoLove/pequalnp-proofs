import MixedInputRoots
import I2047CriticalTransports

namespace PEqualNP.Research.CriticalI2047
open PEqualNP.Outside.V_meta_125422__k13_aux
open PEqualNP.Research.NotBudgetCompute
open PEqualNP.Research.NotBudgetSoundness
open PEqualNP.Research.RootProjection

set_option maxRecDepth 100000
set_option maxHeartbeats 0

def inputs : List Nat := [63, 4032, 258048, 16515072, 1056964608, 67645734912, 1090785345, 2181570690, 4363141380, 8726282760, 17452565520]
def cell : Nat := 801045487
def target : Nat := TARGET_FULL &&& cell
def ngoal : Nat := cell ^^^ target
def gateCount : Nat := 11
def notBudget : Nat := 1
def lanes : List (Nat × Nat) := [(12516335,10),(732871403,10),(800852975,10),(801042479,10),(801045440,9),(10385895,8),(11983725,8),(654473703,8),(664537575,8),(664694823,8),(732695275,8),(732868651,8),(766774125,8),(766955565,8),(178923,7),(11274987,7),(12061614,7),(732868608,7),(754977645,7),(766955520,7),(783810606,7),(11448363,6),(587348195,6),(664537536,6),(721423083,6),(2929344,6),(596379875,5),(732695232,5),(145635,5),(11012778,5),(238608384,5),(587348160,5),(630456357,5),(647495718,5),(688036416,5),(698613801,5),(715653162,5),(749731884,5),(174762,4),(11184768,4),(596520960,4),(620759397,4),(637689894,4),(704815146,4)]
def m60 : Nat := 2 ^ (mkPairs cell target (List.range NM)).length - 1
def guard : Nat := packedGuard lanes.length

def allRoots : List St := rootsNI inputs cell target gateCount lanes
def allStates : List (Nat × St) := allRoots.map (fun s => (notBudget, s))
def projectedRoot (s : St) : Bool := projectedInputs.contains (s.ws.map W.tt)
def directRoots : List St := allRoots.filter (fun s => !projectedRoot s)
def directStates : List (Nat × St) := directRoots.map (fun s => (notBudget, s))
def selectedStates : List (Nat × St) :=
  (allStates.drop 2).take 1 ++ (allStates.drop 5).take 1

def taggedRefuted (s : Nat × St) : Bool :=
  !noptN true cell target ngoal m60 guard gateCount s.1 s.2.ls s.2.pz s.2.ws

theorem root_check : checkRootNodeI inputs cell gateCount lanes = true := by
  decide +kernel

theorem directStates_eq_selectedStates : directStates = selectedStates := by
  rfl

theorem directRoots_tagged :
    directRoots.all (rootSearchRefutedN true cell gateCount notBudget lanes) =
      directStates.all taggedRefuted := by
  simp only [directStates, List.all_map, Function.comp_def]
  rfl

theorem critical_refuted_of_direct
    (hL : ∀ p ∈ lanes, SubRefuteNI inputs p.1 (p.2 - 1) notBudget)
    (hSearch : selectedStates.all taggedRefuted = true) :
    SubRefuteNI inputs cell gateCount notBudget := by
  have hD : directRoots.all (rootSearchRefutedN true cell gateCount notBudget lanes) = true := by
    rw [directRoots_tagged, directStates_eq_selectedStates]
    exact hSearch
  apply buildNI_refuted_of_mixed_roots true inputs root_check hL
  intro s hs
  by_cases hp : projectedRoot s = true
  · left
    have hm : s.ws.map W.tt ∈ projectedInputs := by
      simpa only [projectedRoot, List.contains_iff_mem] using hp
    exact projectedInputs_refuted _ hm
  · right
    have hm : s ∈ directRoots := by
      apply List.mem_filter.mpr
      exact ⟨hs, by simpa only [Bool.not_eq_true'] using Bool.eq_false_iff.mpr hp⟩
    exact List.all_eq_true.mp hD s hm

end PEqualNP.Research.CriticalI2047
