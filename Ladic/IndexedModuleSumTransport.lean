/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import Mathlib.Algebra.DirectSum.Module

/-! Transport of a direct sum along an arbitrary map of indices. Distinct
source indices may have the same image, in which case their images add in
that target summand. This is the transport required by the module extension
from a slice category.
-/

@[expose] public noncomputable section
namespace Ladic
open scoped DirectSum
attribute [local instance] Classical.typeDecidableEq
set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true

section Additive
variable {I J H : Type*} {M : I → Type*} {N : J → Type*} {P : H → Type*}
  [∀ i, AddCommMonoid (M i)] [∀ j, AddCommMonoid (N j)]
  [∀ h, AddCommMonoid (P h)]

def indexedModuleSumAddTransport (q : I → J) (f : ∀ i, M i →+ N (q i)) :
    (⨁ i, M i) →+ ⨁ j, N j := by
  classical
  exact DirectSum.toAddMonoid (fun i => (DirectSum.of N (q i)).comp (f i))

theorem indexedModuleSumAddTransport_of (q : I → J) (f : ∀ i, M i →+ N (q i))
    (i : I) (x : M i) :
    indexedModuleSumAddTransport q f (DirectSum.of M i x) =
      DirectSum.of N (q i) (f i x) := by
  classical
  exact DirectSum.toAddMonoid_of _ i x

theorem indexedModuleSumAddTransport_comp (q : I → J) (t : J → H)
    (f : ∀ i, M i →+ N (q i)) (g : ∀ j, N j →+ P (t j))
    (x : ⨁ i, M i) :
    indexedModuleSumAddTransport t g (indexedModuleSumAddTransport q f x) =
      indexedModuleSumAddTransport (fun i => t (q i))
        (fun i => (g (q i)).comp (f i)) x := by
  classical
  induction x using DirectSum.induction_on with
  | zero => simp only [map_zero]
  | of i x => simp only [indexedModuleSumAddTransport_of, AddMonoidHom.comp_apply]
  | add x y hx hy => simp only [map_add, hx, hy]

theorem indexedModuleSumAddTransport_id (x : ⨁ i, M i) :
    indexedModuleSumAddTransport (fun i : I => i) (fun i => AddMonoidHom.id (M i)) x = x := by
  classical
  induction x using DirectSum.induction_on with
  | zero => exact map_zero _
  | of i x => exact indexedModuleSumAddTransport_of _ _ i x
  | add x y hx hy => simp only [map_add, hx, hy]
end Additive

section Semilinear
variable {R S : Type*} [Semiring R] [Semiring S] (φ : R →+* S)
  {I J : Type*} {M : I → Type*} {N : J → Type*}
  [∀ i, AddCommMonoid (M i)] [∀ j, AddCommMonoid (N j)]
  [∀ i, Module R (M i)] [∀ j, Module S (N j)]

def indexedModuleSumTransport (q : I → J) (f : ∀ i, M i →ₛₗ[φ] N (q i)) :
    (⨁ i, M i) →ₛₗ[φ] ⨁ j, N j := by
  classical
  let a := indexedModuleSumAddTransport q (fun i => (f i).toAddMonoidHom)
  exact {
    toAddHom := a.toAddHom
    map_smul' := fun r x => by
      induction x using DirectSum.induction_on with
      | zero =>
        change a (r • (0 : ⨁ i, M i)) = φ r • a 0
        rw [smul_zero, a.map_zero, smul_zero]
      | of i x =>
        change indexedModuleSumAddTransport q (fun i => (f i).toAddMonoidHom)
          (r • DirectSum.of M i x) =
          φ r • indexedModuleSumAddTransport q (fun i => (f i).toAddMonoidHom)
            (DirectSum.of M i x)
        rw [← DirectSum.of_smul, indexedModuleSumAddTransport_of,
          indexedModuleSumAddTransport_of]
        exact (congrArg (DirectSum.of N (q i)) ((f i).map_smulₛₗ r x)).trans
          (DirectSum.of_smul S (q i) (φ r) (f i x))
      | add x y hx hy =>
        change a (r • x) = φ r • a x at hx
        change a (r • y) = φ r • a y at hy
        change a (r • (x + y)) = φ r • a (x + y)
        rw [smul_add, a.map_add, a.map_add, smul_add, hx, hy] }

theorem indexedModuleSumTransport_of (q : I → J) (f : ∀ i, M i →ₛₗ[φ] N (q i))
    (i : I) (x : M i) :
    indexedModuleSumTransport φ q f (DirectSum.of M i x) =
      DirectSum.of N (q i) (f i x) :=
  indexedModuleSumAddTransport_of q (fun i => (f i).toAddMonoidHom) i x
end Semilinear
end Ladic
