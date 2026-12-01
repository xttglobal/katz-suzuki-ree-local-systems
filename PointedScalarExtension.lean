/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import SuzukiGrossMonodromyCoefficients

/-! Scalar extension of intertwiners in independent finite bases. -/
noncomputable section
namespace Katz
open Representation Module TensorProduct
open Suzuki.GrossMonodromy
open scoped TensorProduct

section ScalarChange
variable {T F G V W : Type*} [Field T] [Field F] [Algebra T F] [Group G]
  [AddCommGroup V] [Module T V] [AddCommGroup W] [Module T W]

private abbrev extend (r : Representation T G V) : Representation F G (F ⊗[T] V) :=
  (Module.End.baseChangeHom T F V).toMonoidHom.comp r

private def extendEquiv {r : Representation T G V} {s : Representation T G W}
    (e : r.Equiv s) : Representation.Equiv (extend (F := F) r) (extend (F := F) s) := by
  refine Representation.Equiv.mk (e.toLinearEquiv.baseChange T F V W) fun g => ?_
  apply LinearMap.ext
  intro x
  induction x using TensorProduct.induction_on with
  | zero => simp
  | add x y hx hy => simpa only [map_add] using congrArg₂ (· + ·) hx hy
  | tmul a x =>
    change e.toLinearEquiv.baseChange T F V W ((r g).baseChange F (a ⊗ₜ[T] x)) =
      (s g).baseChange F (e.toLinearEquiv.baseChange T F V W (a ⊗ₜ[T] x))
    simp only [LinearEquiv.baseChange_tmul, LinearMap.baseChange_tmul]
    exact congrArg (a ⊗ₜ[T] ·) (LinearMap.congr_fun (e.toIntertwiningMap.isIntertwining' g) x)

/-- Transport an equivariant isomorphism through scalar extension, using
independent finite bases to keep both carrier universes small. -/
def scalarChangeIntertwiner (F : Type*) [Field F] [Algebra T F] (r : Representation T G V) (s : Representation T G W)
    {d d' : ℕ} (vb : Basis (Fin d) T V) (wb : Basis (Fin d') T W)
    (e : Representation.Equiv r s) :
    Representation.Equiv (scalarExtension F vb r) (scalarExtension F wb s) :=
  (scalarExtensionEquiv F vb r).symm.trans
    ((extendEquiv (F := F) e).trans (scalarExtensionEquiv F wb s))

/-- Independent restriction maps may be applied before or after changing coefficients. -/
def scalarChangeRestricted (F : Type*) [Field F] [Algebra T F] {H J K : Type*}
    [Group H] [Group J] [Group K] (r : Representation T G V) (s : Representation T J W)
    (p : H →* G) (j : H →* K) (g : K →* J)
    {d d' : ℕ} (vb : Basis (Fin d) T V) (wb : Basis (Fin d') T W)
    (e : Representation.Equiv (r.comp p) ((s.comp g).comp j)) :
    Representation.Equiv ((scalarExtension F vb r).comp p)
      (((scalarExtension F wb s).comp g).comp j) :=
  scalarChangeIntertwiner F (r.comp p) ((s.comp g).comp j) vb wb e

end ScalarChange
end Katz
