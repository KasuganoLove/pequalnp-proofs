import BudgetCompute

/- Exploratory evaluator only.  This is not a checked refutation theorem. -/
open PEqualNP.Outside.V_meta_125422__k13_aux
open PEqualNP.Research.NotBudgetCompute

def main (args : List String) : IO Unit := do
  if args.length < 4 then
    IO.println "usage: lean --run EvalBudget.lean M K BUDGET STRONG_ZERO [MASK:LOWER ...]"
    return
  let M := args[0]!.toNat!
  let K := args[1]!.toNat!
  let budget := args[2]!.toNat!
  let strongZero := args[3]! == "1"
  let lanes := (args.drop 4).map fun s =>
    let xs := s.splitOn ":"
    (xs[0]!.toNat!, xs[1]!.toNat!)
  let target := TARGET_FULL &&& M
  let roots := rootsN M target K lanes
  IO.println s!"roots={roots.length} binit={packedBInit K lanes} guard={packedGuard lanes.length}"
  let t0 ← IO.monoMsNow
  let refuted := runNodeN strongZero M K budget lanes
  IO.println s!"research-refuted={refuted}"
  let t1 ← IO.monoMsNow
  IO.println s!"milliseconds={t1 - t0}"
