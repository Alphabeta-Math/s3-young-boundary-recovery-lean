import Proofs.RowOnlyHolonomyEncodingHasWeightOneLogicalTranslation
import Lean
open Lean Elab Command
namespace ReadOnlyAudit
set_option maxRecDepth 20000
set_option maxHeartbeats 4000000
def moduleOf (env : Environment) (n : Name) : Name :=
  match env.getModuleIdxFor? n with
  | some i => env.allImportedModuleNames[i.toNat]!
  | none => .anonymous
partial def boundary (env : Environment) (own : Name) (todo : List Name)
    (seen : NameSet := {}) (refs : NameSet := {}) (locals : NameSet := {}) : NameSet × NameSet :=
  match todo with
  | [] => (refs,locals)
  | n :: ns =>
    if seen.contains n then boundary env own ns seen refs locals else
    let seen := seen.insert n
    if moduleOf env n == own then
      match env.find? n with
      | some ci =>
        let cs := (ci.value? (allowOpaque := true)).map Expr.getUsedConstants |>.getD #[]
        boundary env own (cs.toList ++ ns) seen refs (locals.insert n)
      | none => boundary env own ns seen refs locals
    else boundary env own ns seen (refs.insert n) locals
def namesJson (xs : NameSet) : Json := toJson (xs.toArray.map Name.toString)
def refsJson (env : Environment) (xs : NameSet) : Json :=
  toJson (xs.toArray.map fun n => Json.mkObj [("declaration",toJson n.toString), ("module",toJson (moduleOf env n).toString)])
run_elab do
  let env ← getEnv
  let n : Name := Name.mkSimple "RowOnlyHolonomyEncodingHasWeightOneLogicalTranslation"
  let some ci := env.find? n | throwError "missing {n}"
  let own := moduleOf env n
  let (pv,ls) := boundary env own ((ci.value? (allowOpaque := true)).map Expr.getUsedConstants |>.getD #[]).toList
  let (pt,_) := boundary env own ci.type.getUsedConstants.toList
  let j := Json.mkObj [("id",toJson n.toString),("module",toJson own.toString),
    ("hasValue",toJson ci.hasValue),("proofRefs",refsJson env pv),
    ("statementRefs",refsJson env pt),("locals",namesJson ls)]
  logInfo m!"AUDIT {j.compress}"
end ReadOnlyAudit
