import Lean
open Lean

@[extern "lean_environment_add"]
opaque kenvAdd (env : Kernel.Environment) (c : ConstantInfo) : Kernel.Environment

def main : IO Unit := do
  let env ← mkEmptyEnvironment
  let k := env.toKernelEnv
  let ci : ConstantInfo := .axiomInfo { name := `Foo, levelParams := [], type := .sort 1, isUnsafe := false }
  let k2 := kenvAdd k ci
  IO.println s!"{(k2.find? `Foo).isSome} {(k.find? `Foo).isSome}"
