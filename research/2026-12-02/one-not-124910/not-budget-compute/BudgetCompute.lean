import Baseline125422

/- Research-only executable search.  This file does not state any new lower-bound
theorem.  The imported unrestricted lower bounds supply the lane parameters;
the budget-aware completeness theorem is being developed separately. -/

namespace PEqualNP.Research.NotBudgetCompute

open PEqualNP.Outside.V_meta_125422__k13_aux

def reach1N (target ngoal budget : Nat) (ws : List W) : Bool :=
  match ws with
  | [a] => a.tt == target || (budget > 0 && a.tt == ngoal)
  | [a, b] => (a.tt &&& b.tt) == target || (a.tt ||| b.tt) == target
  | _ => false

def reach2N (cell target ngoal budget : Nat) (ws : List W) : Bool :=
  match ws with
  | [a] => a.tt == target || (budget > 0 && a.tt == ngoal)
  | [a, b] =>
      let ab := a.tt &&& b.tt
      let aob := a.tt ||| b.tt
      a.tt == target || b.tt == target || ab == target || aob == target ||
      (budget > 0 &&
        (ab == ngoal || aob == ngoal ||
         (((cell ^^^ a.tt) &&& b.tt) == target) ||
         (((cell ^^^ a.tt) ||| b.tt) == target) ||
         ((a.tt &&& (cell ^^^ b.tt)) == target) ||
         ((a.tt ||| (cell ^^^ b.tt)) == target)))
  | [a, b, c] =>
      let ab := a.tt &&& b.tt
      let aob := a.tt ||| b.tt
      a.tt == target || b.tt == target || c.tt == target ||
      (ab &&& c.tt) == target || (aob ||| c.tt) == target ||
      (ab ||| c.tt) == target || (aob &&& c.tt) == target ||
      ((a.tt &&& c.tt) ||| b.tt) == target ||
      ((a.tt ||| c.tt) &&& b.tt) == target ||
      ((b.tt &&& c.tt) ||| a.tt) == target ||
      ((b.tt ||| c.tt) &&& a.tt) == target
  | _ => false

/- `strongZero` only changes separation pruning after the NOT budget is spent.
Its necessity is monotonicity: every positive/negative pair must already be
separated in the positive direction by at least one live wire. -/
def stepN (strongZero : Bool) (cell target m60 guard nk budget : Nat)
    (next : Nat → Nat → Nat → List W → Bool)
    (ls pz : Nat) (ws : List W) : Bool :=
  let sz := lenW ws
  let maxNext := nk + 1
  let binary := next budget
  isGoalW target ws ||
  (if sz == maxNext + 1 || (strongZero && budget == 0) then
    ncuts false ws == m60 &&
      bOuter cell m60 guard false maxNext sz ls pz binary ws ws [] 0
   else
    bOuter cell m60 guard true maxNext sz ls pz binary ws ws [] 0 ||
      (budget > 0 &&
        uAux cell m60 guard true maxNext sz ls pz (next (budget - 1)) ws ws [] 0))

def noptN (strongZero : Bool) (cell target ngoal m60 guard : Nat) :
    Nat → Nat → Nat → Nat → List W → Bool :=
  Nat.rec
    (fun _ _ _ ws => isGoalW target ws)
    (fun k ih budget ls pz ws =>
      if k == 0 then reach1N target ngoal budget ws
      else if k == 1 then reach2N cell target ngoal budget ws
      else stepN strongZero cell target m60 guard k budget ih ls pz ws)

def rootsN (M target K : Nat) (lanes : List (Nat × Nat)) : List St :=
  let pairs := mkPairs M target (List.range NM)
  let m60 := 2 ^ pairs.length - 1
  let guard := packedGuard lanes.length
  let binit := packedBInit K lanes
  let inpw := mkInpw M target lanes
  (inpw.sublists.filter (okRoot m60 guard binit K)).map
    (fun l => ⟨0, binit - sumC l, l⟩)

def runNodeN (strongZero : Bool) (M K budget : Nat)
    (lanes : List (Nat × Nat)) : Bool :=
  let target := TARGET_FULL &&& M
  let ngoal := M ^^^ target
  let pairs := mkPairs M target (List.range NM)
  let m60 := 2 ^ pairs.length - 1
  let guard := packedGuard lanes.length
  let binit := packedBInit K lanes
  let inpw := mkInpw M target lanes
  checkNode M target ngoal m60 guard binit K lanes inpw &&
    (rootsN M target K lanes).all
      (fun s => !noptN strongZero M target ngoal m60 guard K budget s.ls s.pz s.ws)

def fullLanes : List (Nat × Nat) := [(68702961663, 12), (67662512127, 12)]

end PEqualNP.Research.NotBudgetCompute
