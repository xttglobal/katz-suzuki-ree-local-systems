/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public meta import Mathlib.Tactic.Ring.Basic
public meta import Mathlib.Tactic.ReduceModChar
import all Mathlib.Tactic.NormNum.DivMod

public meta section

open Lean Meta Elab Tactic Qq
open Mathlib.Meta Mathlib.Tactic
open Mathlib.Tactic.Ring
open Mathlib.Meta.NormNum

namespace Ladic.RingCharThree

attribute [local instance] monadLiftOptionMetaM

def reduce {u : Level} {α : Q(Type u)} (rα : Q(Ring $α))
    (h : Q(CharP $α 3)) {e : Q($α)} (res : NormNum.Result e) :
    MetaM (NormNum.Result e) := do
  let ⟨ze, ne, pe⟩ ← res.toInt _
  let three : Q(ℕ) := mkRawNatLit 3
  let pn : Q(IsNat (3 : ℕ) $three) := q(⟨rfl⟩)
  let pb : Q(IsNat (3 : ℤ) $three) := q(⟨rfl⟩)
  let rr ← evalIntMod.go _ _ ze q(IsInt.raw_refl $ne) q(3 : ℤ) <|
    .isNat q(instAddMonoidWithOne) three pb
  let ⟨zr, nr, pr⟩ ← rr.toInt _
  return .isInt rα nr zr q(ReduceModChar.CharP.isInt_of_mod $h $pe $pn $pr)

/-- Reuse mathlib's proof-producing polynomial normalizer, reducing every
coefficient in characteristic three before constructing the next polynomial. -/
def compute {u : Level} {α : Q(Type u)} {sα : Q(CommSemiring $α)}
    (c : Ring.Common.Cache sα) (rα : Q(Ring $α)) (h : Q(CharP $α 3)) :
    Ring.Common.RingCompute Ring.RatCoeff sα :=
  { Ring.ringCompute c with
    add := fun {a b} za zb => do
      let res ← reduce rα h (← za.toResult.add zb.toResult)
      let hz := match res with
        | .isNat _ lit pf =>
          if lit.natLit! == 0 then some (pf : Q(NormNum.IsNat ($a + $b) 0)) else none
        | _ => none
      let some rr := Ring.RatCoeff.ofResult res | failure
      return ⟨rr, hz⟩
    mul := fun {a b} za zb => do
      let some rr := Ring.RatCoeff.ofResult (← reduce rα h (← za.toResult.mul zb.toResult)) | failure
      return rr
    neg := fun {a} _ za => do
      assumeInstancesCommute
      let res ← za.toResult.neg q(inferInstance)
      let some ⟨_, vc, pc⟩ := Ring.RatCoeff.ofResult (← reduce rα h res) | failure
      return ⟨_, vc, q($pc)⟩
    pow := fun {a b} za vb => do
      match vb with
      | .const _ =>
        have lit : Q(ℕ) := b.appArg!
        let some res ← (NormNum.evalPow.core q($a ^ $lit) q(HPow.hPow) q($a) lit lit
          q(IsNat.raw_refl $lit) q(inferInstance) za.toResult).run | failure
        have : $b =Q $lit := ⟨⟩
        let some ⟨_, vc, pc⟩ := Ring.RatCoeff.ofResult (← reduce rα h res) | failure
        return ⟨_, vc, q($pc)⟩
      | _ => failure
    derive := fun x => do
      let res ← reduce rα h (← NormNum.derive x)
      let ⟨_, va, pa⟩ ← Ring.evalCast sα res
      return ⟨_, va, q($pa)⟩ }

elab "ring_char3" : tactic => liftMetaMAtMain fun g => do
  let some (α, lhs, rhs) := (← whnfR (← g.getType)).eq? |
    throwError "ring_char3 requires an equality"
  let .sort u ← whnf (← inferType α) | throwError "expected a ring type"
  let v ← u.dec
  have α : Q(Type v) := α
  have lhs : Q($α) := lhs
  have rhs : Q($α) := rhs
  let sα ← synthInstanceQ q(CommSemiring $α)
  let rα ← synthInstanceQ q(Ring $α)
  let h ← synthInstanceQ q(CharP $α 3)
  AtomM.run .reducible do
    let c ← Ring.Common.mkCache sα
    let rc := compute c rα h
    let ⟨a, va, pa⟩ ← Ring.Common.eval Ring.rcℕ rc c lhs
    let ⟨b, vb, pb⟩ ← Ring.Common.eval Ring.rcℕ rc c rhs
    unless va.eq Ring.rcℕ rc vb do
      throwError "ring_char3: normalized polynomials differ"
    have : $a =Q $b := ⟨⟩
    g.assign q(Ring.of_eq $pa $pb)

end Ladic.RingCharThree

end

@[expose] public section

theorem Ladic.ringCharThree_cube {K : Type*} [CommRing K] [CharP K 3] (x y : K) :
    (x + y)^3 = x^3 + y^3 := by ring_char3

example {K : Type*} [Field K] [CharP K 3] : True := by
  fail_if_success have : (1 : K) = 0 := by ring_char3
  trivial
