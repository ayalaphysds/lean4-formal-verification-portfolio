import Lean

/-!
# Lean 4 Metaprogramming: Compile-Time Axiom Gate & Disciplined Tactics

Implements lightweight, zero-dependency Lean 4 metaprogramming utilities using
`Lean.Elab.Command` and `Lean.collectAxioms`:

1. **`#audit_axioms <id1> <id2> ...`** — A compile-time elaborator command that
   resolves one or more declarations, collects their transitive axiom dependencies
   from the `Environment`, and **fails compilation** (`throwError`) if any theorem
   depends on `sorryAx`, `Lean.ofReduceBool`, `Lean.trustCompiler`, or any custom
   non-standard axiom outside `{propext, Classical.choice, Quot.sound}`.
2. **`pure_decide`** — A disciplined tactic macro documenting and invoking pure
   kernel `decide` (never `native_decide`).
-/

namespace LeanPortfolio.AuditMeta

open Lean Elab Command

/-- Standard Lean 4 kernel axioms permitted by the strict TCB policy. -/
def allowedStandardAxioms : List Name :=
  [``propext, ``Classical.choice, ``Quot.sound]

/-- Format a list of axiom names concisely for diagnostic output. -/
private def formatAxioms (axs : List Name) : String :=
  if axs.isEmpty then
    "[] (purely constructive — zero axioms)"
  else
    "[" ++ String.intercalate ", " (axs.map (·.toString)) ++ "]"

/--
Compile-time command `#audit_axioms decl1 decl2 ...` that verifies every listed
declaration depends **only** on `{propext, Classical.choice, Quot.sound}` (or zero axioms).
Rejects `sorryAx`, `Lean.ofReduceBool`, `Lean.trustCompiler`, and custom axioms with a hard
elaboration error during `lake build`.
-/
syntax (name := auditAxiomsCmd) "#audit_axioms " ident+ : command

@[command_elab auditAxiomsCmd]
def elabAuditAxioms : CommandElab
  | `(#audit_axioms $ids:ident*) => do
    for id in ids do
      let declName ← liftCoreM <| realizeGlobalConstNoOverloadWithInfo id
      let axioms := (← Lean.collectAxioms declName).toList
      let disallowed := axioms.filter (fun ax => !allowedStandardAxioms.contains ax)
      if !disallowed.isEmpty then
        throwError m!"[AUDIT FAIL] '{declName}' depends on disallowed axiom(s): {formatAxioms disallowed} (all: {formatAxioms axioms})"
      else
        logInfo m!"[AUDIT PASS] '{declName}' axioms: {formatAxioms axioms}"
  | _ => throwUnsupportedSyntax

/-- Disciplined pure-kernel decision tactic (strictly kernel `decide`, never `native_decide`). -/
macro "pure_decide" : tactic => `(tactic| decide)

end LeanPortfolio.AuditMeta
