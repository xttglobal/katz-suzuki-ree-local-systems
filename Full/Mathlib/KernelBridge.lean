/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Lean

/-! # `kernel_bridge`: close a goal from a lemma whose statement differs only in instance paths

**The kernel cost this avoids.** Some maps in this library are defined through a cast along a
nontrivial equation, e.g. `gaussianScalarExtension f g hg := Eq.mp (congrArg _ hg) e`. Suppose the
kernel must decide `DFunLike.coe I f a =?= DFunLike.coe I' f' a'` and the two sides are not
syntactically identical. It then unfolds `coe` (an abbreviation) and reduces `f` fully. That reaches
the cast, and reducing it means deciding the phase equation by computation (polynomial `map` with
classical decidability), which does not finish in practice.

The same comparisons made *unapplied* are cheap, because they are decided by comparing arguments of
regular definitions: `I =?= I'`, `f =?= f'` (a definition against its body), and `a =?= a'`
(the same element under two instance paths). Measured on 2026-12-05
(`Full/ComponentModel/attempts/KernelProbes.lean.txt`).

**What the tactic does.** `kernel_bridge key` proves the goal from `key` when the two statements are
definitionally equal. It walks the key's statement and the goal in parallel, through every pair of
applications with the same head constant (or head variable) and the same number of arguments.

* When two arguments have different heads, it emits a leaf equality `x = x'` proved by `Eq.refl`.
  The kernel checks that equality on its own, unapplied.
* It transports the leaf by `congrArg`, along a motive that abstracts exactly that argument position
  of the current statement. So every motive instance is syntactically the statement it stands for.
* It skips arguments whose replacement would make the motive ill-typed: types, and the instance
  arguments they determine. These are compared once at the end, where they are arguments of regular
  definitions (compared argument-wise) or of `coe` (unfolded away).

No `sorry`, no axioms. The result is an ordinary proof term that the kernel checks.

**Limits (measured 2026-12-05).** Build the key from lemmas that are generic in the cast-containing
maps (the maps are variables there), then instantiate them. Rewriting a concrete key with
`rw … at key` before bridging can still time out in the kernel, even when every leaf and every
prefix of the chain checks on its own. `set_option kernelBridge.trace true` logs leaves and skipped
arguments. `set_option kernelBridge.diag true` checks each leaf, each prefix and the final
comparison in the kernel as separate auxiliary theorems. -/

namespace KernelBridge
open Lean Meta Elab Tactic

register_option kernelBridge.trace : Bool := {
  defValue := false
  descr := "log the leaves and skipped arguments of `kernel_bridge`" }

register_option kernelBridge.diag : Bool := {
  defValue := false
  descr := "send each leaf of `kernel_bridge` (and the final comparison) to the kernel as its own \
    auxiliary theorem, and log which one fails"}

/-- Diagnostic: check `value : type` in the kernel as an auxiliary theorem and log the outcome. -/
def diagCheck (label : MessageData) (type value : Expr) : MetaM Unit := do
  unless kernelBridge.diag.get (← getOptions) do return
  try
    discard <| mkAuxTheorem type value (zetaDelta := true)
    logInfo m!"kernel_bridge diag ok: {label}"
  catch e =>
    logInfo m!"kernel_bridge diag FAILED: {label}: {e.toMessageData}"

/-- One leaf step: `congrArg motive (Eq.refl cur : cur = tgt) : ctx cur = ctx tgt`. The kernel checks
`cur =?= tgt` on its own. -/
def leafStep (ctx : Expr → Expr) (motive cur tgt : Expr) : MetaM Expr := do
  unless ← isDefEq cur tgt do
    throwError "kernel_bridge: leaf not defeq:{indentExpr cur}\nvs{indentExpr tgt}"
  let ty ← inferType cur
  let leaf := mkApp2 (mkConst ``Eq.refl [← getLevel ty]) ty cur
  let leaf ← mkExpectedTypeHint leaf (← mkEq cur tgt)
  diagCheck m!"leaf {cur.getAppFn} vs {tgt.getAppFn}" (← mkEq cur tgt) leaf
  let step ← mkCongrArg motive leaf
  mkExpectedTypeHint step (← mkEq (ctx cur) (ctx tgt))

/-- Walk `cur` (a subterm of the statement, at the position described by `ctx`) towards `tgt`.
`ctx x` rebuilds the whole statement with `x` at this position. Each leaf replacement is one step
`congrArg (fun x => ctx x) (leaf : cur = tgt)`, so every motive is the whole statement (a `Prop`).
Returns the new subterm and appends the steps. -/
partial def walk (ctx : Expr → Expr) (cur tgt : Expr) (steps : Array Expr) :
    MetaM (Expr × Array Expr) := do
  let tgt := tgt.cleanupAnnotations.headBeta
  if cur == tgt then return (cur, steps)
  let tr := kernelBridge.trace.get (← getOptions)
  -- the motive abstracting this position, if it is type-correct
  let argTy ← inferType cur
  let motive ← withLocalDeclD `x argTy fun x => mkLambdaFVars #[x] (ctx x)
  unless ← isTypeCorrect motive do
    if tr then logInfo m!"kernel_bridge skip: {cur.getAppFn}"
    return (cur, steps)
  -- Never clean silently: the statement must stay syntactically what the steps say it is. If
  -- annotations or a head beta-redex are removed here, record that as its own (cheap) leaf.
  let mut steps := steps
  let curC := cur.cleanupAnnotations.headBeta
  if curC != cur then
    steps := steps.push (← leafStep ctx motive cur curC)
  let cur := curC
  if cur == tgt then return (cur, steps)
  let fc := cur.getAppFn
  let ft := tgt.getAppFn
  let sameHead := (fc.isConst && ft.isConst && fc.constName! == ft.constName!) ||
    (fc.isFVar && ft.isFVar && fc == ft)
  if sameHead && cur.getAppNumArgs == tgt.getAppNumArgs && cur.getAppNumArgs > 0 then
    let mut args := cur.getAppArgs
    for i in [0:args.size] do
      let argsNow := args
      let ctxI := fun (x : Expr) => ctx (mkAppN fc (argsNow.set! i x))
      let (ai, steps') ← walk ctxI args[i]! (tgt.getArg! i) steps
      args := args.set! i ai
      steps := steps'
    let cur' := mkAppN fc args
    -- Arguments that had to be skipped (types, dependent instances) may still differ. Under `coe`
    -- and `Eq` they are left for the final comparison, where they vanish or are compared
    -- argument-wise. Elsewhere (instances such as `AlgEquiv.instFunLike …`, simple tensors whose
    -- elements are already aligned) replace the whole subterm as one unapplied leaf.
    if cur' == tgt || fc.isConstOf `DFunLike.coe || fc.isConstOf ``Eq then
      return (cur', steps)
    return (tgt, steps.push (← leafStep ctx motive cur' tgt))
  if tr then logInfo m!"kernel_bridge leaf: {fc} vs {ft}"
  return (tgt, steps.push (← leafStep ctx motive cur tgt))

/-- `kernel_bridge key`: close the goal from `key`, moving between the two statements only along
unapplied leaf equalities (see the module docstring). -/
elab "kernel_bridge " key:term : tactic => withMainContext do
  let goal ← getMainGoal
  let gty := (← instantiateMVars (← goal.getType)).cleanupAnnotations.headBeta
  let gty ← if gty.isLet then pure (gty.letBody!.instantiate1 gty.letValue!) else pure gty
  let k ← elabTerm key none
  let kty ← instantiateMVars (← inferType k)
  let (_, steps) ← walk id kty gty #[]
  let mut r := k
  let mut stmt := kty
  let mut i : Nat := 0
  for st in steps do
    if kernelBridge.diag.get (← getOptions) then
      let some (_, lhs, _) := (← inferType st).eq? | throwError "kernel_bridge: step is not an Eq"
      unless lhs == stmt do logInfo m!"kernel_bridge diag: step {i} does not start syntactically \
        where the previous one ended"
    r ← mkEqMP st r
    stmt := (← inferType r)
    i := i + 1
  unless ← isDefEq (← inferType r) gty do throwError "kernel_bridge: final statements differ"
  if kernelBridge.diag.get (← getOptions) then
    -- check every prefix of the chain, from an abstract proof of the key's statement
    withLocalDeclD `h kty fun h => do
      let mut r' := h
      let mut j : Nat := 0
      for st in steps do
        r' ← mkEqMP st r'
        diagCheck m!"prefix {j}" (← mkArrow kty (← inferType r')) (← mkLambdaFVars #[h] r')
        j := j + 1
  let rty ← inferType r
  diagCheck m!"final comparison" (← mkArrow rty gty)
    (← withLocalDeclD `h rty fun h => mkLambdaFVars #[h] h)
  goal.assign (← mkExpectedTypeHint r gty)

end KernelBridge
