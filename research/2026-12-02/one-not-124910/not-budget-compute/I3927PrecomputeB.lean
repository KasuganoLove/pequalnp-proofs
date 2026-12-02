import BudgetInputNode

namespace PEqualNP.Research.I3927PrecomputeB
open PEqualNP.Outside.V_meta_125422__k13_aux
open PEqualNP.Research.NotBudgetCompute
open PEqualNP.Research.NotBudgetSoundness
set_option maxRecDepth 100000
set_option maxHeartbeats 0

def inputs : List Nat := [63, 4032, 258048, 1056964608, 1090785345, 4363141380, 8726282760, 17452565520, 34905131040]
def cell : Nat := 16361780175
def gateCount : Nat := 11
def notBudget : Nat := 1
def lanes : List (Nat × Nat) := [(6442451334,5),(6543114246,5),(10905190410,5),(15036055566,5),(15036056448,5),(15270936576,5),(11811160779,6),(11811205824,6),(119275968,7),(119304192,7),(16110120975,8),(1864135,9),(2929355,9),(3994560,9)]

deriving instance DecidableEq for W
deriving instance DecidableEq for St

def target : Nat := TARGET_FULL &&& cell
def ngoal : Nat := cell ^^^ target
def dynamicM60 : Nat := 2 ^ (mkPairs cell target (List.range NM)).length - 1
def dynamicGuard : Nat := packedGuard lanes.length
def dynamicRoots : List St := rootsNI inputs cell target gateCount lanes

def fixedM60 : Nat := (Nat.shiftLeft (Nat.shiftLeft 32767 64 + 18446744073709551615) 64 + 18446744073709551615)
def fixedGuard : Nat := (Nat.shiftLeft 532610 64 + 585610922974906400)
def fixedRoots : List St := [⟨0,(Nat.shiftLeft 532610 64 + 1756837236781492386),[⟨15,8589934591,(Nat.shiftLeft (Nat.shiftLeft 16 64 + 144185591196557316) 64 + 36046397799139329),8585738238,(Nat.shiftLeft (Nat.shiftLeft 16 64 + 144185591196557316) 64 + 36046406380681214),(Nat.shiftLeft 16384 64 + 18300272623222784),0,(Nat.shiftLeft 16384 64 + 18300272623222784)⟩,⟨960,36028788429029376,(Nat.shiftLeft (Nat.shiftLeft 96 64 + 865113547179343896) 64 + 216278386794835974),35923183773155328,(Nat.shiftLeft (Nat.shiftLeft 96 64 + 865113547179343896) 64 + 252095965912117254),1170935904190337088,0,1170935904190337088⟩,⟨61440,(Nat.shiftLeft 3 64 + 18410715276690587648),(Nat.shiftLeft (Nat.shiftLeft 896 64 + 8074393107007209696) 64 + 2018598276751802424),(Nat.shiftLeft 3 64 + 16393102643628605440),(Nat.shiftLeft (Nat.shiftLeft 896 64 + 8074393107007209699) 64 + 16394088287318425656),281544786972737,0,281544786972737⟩,⟨251658240,(Nat.shiftLeft 144115188059078656 64 + 0),(Nat.shiftLeft (Nat.shiftLeft 4098 64 + 18023198899569664) 64 + 9227877836579668224),(Nat.shiftLeft 126091989161607168 64 + 0),(Nat.shiftLeft (Nat.shiftLeft 4098 64 + 126091989163705344) 64 + 9227877836579668224),(Nat.shiftLeft 16644 64 + 1152925971389874177),0,(Nat.shiftLeft 16644 64 + 1152925971389874177)⟩,⟨1090785345,(Nat.shiftLeft 34342961155 64 + 18410715276690589695),(Nat.shiftLeft (Nat.shiftLeft 9252 64 + 9552295416771922185) 64 + 2388073854192980546),(Nat.shiftLeft 24645730306 64 + 16032814673438967229),(Nat.shiftLeft (Nat.shiftLeft 9252 64 + 9552295431720421642) 64 + 16042987924380325309),1090785345,0,1090785345⟩,⟨4363141380,(Nat.shiftLeft (Nat.shiftLeft 15 64 + 18302628885633703932) 64 + 8585740288),(Nat.shiftLeft (Nat.shiftLeft 4418 64 + 2901735022830715984) 64 + 9948805792562454804),(Nat.shiftLeft (Nat.shiftLeft 13 64 + 15420325124116585388) 64 + 7428112384),(Nat.shiftLeft (Nat.shiftLeft 4429 64 + 15439756385430182828) 64 + 9948805798832939284),(Nat.shiftLeft 256 64 + 4466765991936),0,(Nat.shiftLeft 256 64 + 4466765991936)⟩,⟨8726282760,(Nat.shiftLeft (Nat.shiftLeft 32752 64 + 144044819348447232) 64 + 36011204832919552),(Nat.shiftLeft (Nat.shiftLeft 528 64 + 4758124509486391428) 64 + 1189531127371597857),(Nat.shiftLeft (Nat.shiftLeft 32224 64 + 141722650790313984) 64 + 35430662693453824),(Nat.shiftLeft (Nat.shiftLeft 32224 64 + 4897524991718572164) 64 + 1224381247925585953),(Nat.shiftLeft 4 64 + 18295873486192705),0,(Nat.shiftLeft 4 64 + 18295873486192705)⟩]⟩]

theorem m60_checked : dynamicM60 = fixedM60 := by decide +kernel
theorem guard_checked : dynamicGuard = fixedGuard := by decide +kernel
theorem roots_checked : dynamicRoots = fixedRoots := by decide +kernel

def dynamicRefuted (s : St) : Bool :=
  Bool.not (noptN true cell target ngoal dynamicM60 dynamicGuard
    gateCount notBudget s.ls s.pz s.ws)
def fixedRefuted (s : St) : Bool :=
  Bool.not (noptN true cell target ngoal fixedM60 fixedGuard
    gateCount notBudget s.ls s.pz s.ws)

theorem fixed_search : fixedRoots.all fixedRefuted = true := by
  decide +kernel

theorem predicate_checked : dynamicRefuted = fixedRefuted := by
  funext s
  exact congrArg₂
    (fun mc gd => Bool.not (noptN true cell target ngoal mc gd
      gateCount notBudget s.ls s.pz s.ws)) m60_checked guard_checked

theorem dynamic_search : dynamicRoots.all dynamicRefuted = true :=
  (congrArg₂ (fun rs f => List.all rs f) roots_checked predicate_checked).trans fixed_search

theorem runNodeNI_of_parts (I : List Nat) (M K b : Nat) (L : List (Nat × Nat))
    (hc : checkNodeI I M (TARGET_FULL &&& M) (M ^^^ (TARGET_FULL &&& M))
      (2 ^ (mkPairs M (TARGET_FULL &&& M) (List.range NM)).length - 1)
      (packedGuard L.length) (packedBInit K L) K L
      (mkInpwI I M (TARGET_FULL &&& M) L) = true)
    (hs : (rootsNI I M (TARGET_FULL &&& M) K L).all (fun s =>
      Bool.not (noptN true M (TARGET_FULL &&& M) (M ^^^ (TARGET_FULL &&& M))
        (2 ^ (mkPairs M (TARGET_FULL &&& M) (List.range NM)).length - 1)
        (packedGuard L.length) K b s.ls s.pz s.ws)) = true) :
    runNodeNI true I M K b L = true := by
  unfold runNodeNI
  simp only [Bool.and_eq_true]
  exact ⟨hc,hs⟩

theorem node_checked : checkNodeI inputs cell target ngoal dynamicM60 dynamicGuard
    (packedBInit gateCount lanes) gateCount lanes
    (mkInpwI inputs cell target lanes) = true := by
  decide +kernel

theorem refuted : runNodeNI true inputs cell gateCount notBudget lanes = true := by
  apply runNodeNI_of_parts inputs cell gateCount notBudget lanes node_checked
  exact dynamic_search

end PEqualNP.Research.I3927PrecomputeB
