import Lean
import LangtonAnt

/-!
Print one JSON line for every declaration of the library that a person has written: name, kind,
module, lines, and the declarations that its statement and its proof use directly. Helpers that
Lean makes by itself are replaced by what they use.

    lake env lean reader/Deps.lean > reader/deps.jsonl
-/

open Lean

namespace Reader

/-- The module of a declaration. -/
def moduleOf (env : Environment) (n : Name) : Name :=
  match env.getModuleIdxFor? n with
  | some i => env.header.moduleNames[i.toNat]!
  | none => .anonymous

/-- A declaration of the library itself. -/
def isOurs (env : Environment) (n : Name) : Bool := (`LangtonAnt).isPrefixOf (moduleOf env n)

/-- A person has written this declaration: it has its own place in a file and an ordinary name. -/
def isWritten (n : Name) : CoreM Bool := do
  let env ← getEnv
  if (privateToUserName n).isInternalDetail || isAuxRecursor env n || isNoConfusion env n then return false
  if env.isProjectionFn n then return false
  match env.find? n with
  | some (.ctorInfo _) | some (.recInfo _) | none => return false
  | _ => return (← findDeclarationRanges? n).isSome

/-- The written declarations of the library, and all declarations of other libraries, that are
reached from `start` through helpers of the library. -/
partial def reach (start : Array Name) : CoreM (Array Name) := do
  let env ← getEnv
  let rec go (todo : List Name) (seen : NameSet) (out : Array Name) : CoreM (Array Name) := do
    match todo with
    | [] => return out
    | n :: rest =>
      if seen.contains n then go rest seen out else
      let seen := seen.insert n
      if !isOurs env n then go rest seen (out.push n) else
      -- a projection or a constructor stands for its structure
      let up := n.getPrefix
      if (env.isProjectionFn n || (env.find? n matches some (.ctorInfo _))) && isOurs env up then go (up :: rest) seen out
      else if ← isWritten n then go rest seen (out.push n)
      else match env.find? n with
        | some c => go ((c.type.getUsedConstants ++ ((c.value? (allowOpaque := true)).map (·.getUsedConstants)).getD #[]).toList ++ rest) seen out
        | none => go rest seen out
  go start.toList {} #[]

def kindOf (env : Environment) (n : Name) : String :=
  match env.find? n with
  | some (.thmInfo _) => "theorem"
  | some (.inductInfo _) => if isStructure env n then "structure" else "inductive type"
  | some (.defnInfo _) => "definition"
  | some (.axiomInfo _) => "axiom"
  | _ => "constant"

def place (n : Name) : CoreM (Nat × Nat) := do
  match ← findDeclarationRanges? n with
  | some r => return (r.range.pos.line, r.range.endPos.line)
  | none => return (0, 0)

def entry (n : Name) (ours : Bool) : CoreM Json := do
  let env ← getEnv
  let (b, e) ← place n
  let mut fields : List (String × Json) := [("name", toJson (toString (privateToUserName n))), ("private", toJson (isPrivateName n)),
    ("kind", toJson (kindOf env n)), ("module", toJson (toString (moduleOf env n))), ("from", toJson b), ("to", toJson e)]
  if ours then
    if let some c := env.find? n then
      let type ← reach c.type.getUsedConstants
      let value ← reach (((c.value? (allowOpaque := true)).map (·.getUsedConstants)).getD #[])
      let ctors := match c with | .inductInfo i => i.ctors.toArray.flatMap fun k => ((env.find? k).map (·.type.getUsedConstants)).getD #[] | _ => #[]
      let str (a : Array Name) : Json := toJson ((a.filter (· != n)).map toString)
      fields := fields ++ [("id", toJson (toString n)), ("statement", str type), ("proof", str (value ++ (← reach ctors))),
        ("axioms", toJson ((← collectAxioms n).map toString))]
  else fields := fields ++ [("id", toJson (toString n))]
  return Json.mkObj fields

end Reader

open Reader in
run_cmd Elab.Command.liftCoreM do
  let env ← getEnv
  let ours ← (env.constants.fold (init := #[]) fun a n _ => if isOurs env n then a.push n else a).filterM isWritten
  let mut others : NameSet := {}
  for n in ours.qsort Name.lt do
    let j ← entry n true
    IO.println j.compress
    if let some c := env.find? n then
      for m in ← reach (c.type.getUsedConstants ++ ((c.value? (allowOpaque := true)).map (·.getUsedConstants)).getD #[]) do
        if !isOurs env m then others := others.insert m
  for n in others.toArray do IO.println (← entry n false).compress
