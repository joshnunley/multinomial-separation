import All
import Lean
/-! Every constant of every module of this repository, copied modules included. Follow all references from them, through
Mathlib, and list the axioms that are reached. -/
open Lean

def outside : List Name := [`Mathlib, `Lean, `Init, `Std, `Batteries, `Aesop, `Qq, `Plausible, `ProofWidgets, `ImportGraph,
  `LeanSearchClient, `Cli, `Lake]
def allowed : List Name := [`propext, `Classical.choice, `Quot.sound]

set_option maxHeartbeats 100000000 in
run_cmd do
  let env ← getEnv
  let mods := env.header.moduleNames
  let mut count := 0
  let mut proofs := 0
  let mut files := 0
  let mut seen : Std.HashSet Name := {}
  let mut queue : Array Name := #[]
  for i in [:mods.size] do
    if outside.contains mods[i]!.getRoot then continue
    files := files + 1
    let entries := env.header.moduleData[i]!.constants
    IO.println s!"MODULE {mods[i]!} {entries.size}"
    for ci in entries do
      if let .axiomInfo _ := ci then throwError "Project axiom {ci.name}"
      count := count + 1
      if ci.isTheorem then proofs := proofs + 1
      unless seen.contains ci.name do
        seen := seen.insert ci.name
        queue := queue.push ci.name
  let mut i := 0
  let mut axs : Array Name := #[]
  while h : i < queue.size do
    let some ci := env.find? queue[i] | throwError "Missing constant {queue[i]}"
    i := i + 1
    if let .axiomInfo _ := ci then
      axs := axs.push ci.name
      unless allowed.contains ci.name do throwError "Unexpected axiom {ci.name}"
    let more := match ci with
      | .inductInfo v => v.ctors
      | _ => []
    for n in ci.getUsedConstantsAsSet.toList ++ more do
      unless seen.contains n do
        seen := seen.insert n
        queue := queue.push n
  IO.println s!"AXIOMS {" ".intercalate (axs.toList.map toString).mergeSort}"
  IO.println s!"PASS {files} modules, {count} constants, {proofs} theorems, {queue.size} constants reached"
