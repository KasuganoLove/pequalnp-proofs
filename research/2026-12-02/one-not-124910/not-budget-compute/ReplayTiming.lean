import Lean

open Lean

unsafe def main (args : List String) : IO UInt32 := do
  let [moduleName] := args | throw (IO.userError "expected one module name")
  initSearchPath (← findSysroot)
  let mod := moduleName.toName
  let out ← IO.getStdout
  let (data, _) ← readModuleData (← findOLean mod)
  if data.isModule then
    throw (IO.userError "this benchmark expects a module without a module declaration")
  out.putStrLn s!"STAGE module-data constants={data.constants.size}"
  out.flush
  let base ← importModules data.imports {} (trustLevel := 0)
  out.putStrLn "STAGE base-imported"
  out.flush
  let mut constants : Std.HashMap Name ConstantInfo := {}
  for c in data.constants do
    if (base.find? c.name).isNone then
      constants := constants.insert c.name c
  let started ← IO.monoMsNow
  out.putStrLn s!"STAGE replay constants={constants.size}"
  out.flush
  discard <| base.toKernelEnv.replay constants
  let elapsed := (← IO.monoMsNow) - started
  IO.println s!"REPLAY module={moduleName} constants={constants.size} milliseconds={elapsed}"
  return 0
