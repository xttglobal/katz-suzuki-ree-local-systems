/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import ReeFourierGrossEndpoint
import SuzukiGrossMonodromyCoefficients
import Ladic.RepresentationSplitting

/-! Scalar extension of the Ree stalk and the two chart summands. The
cohomology spaces may live in a larger universe than their coefficient
field. The finite bases preserve the tensor action and the image of the
original stalk. -/

noncomputable section
namespace Ree.RationalEquationField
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

private def extendProd (r : Representation T G V) (s : Representation T G W) :
    Representation.Equiv (extend (F := F) (r.prod s)) ((extend (F := F) r).prod (extend (F := F) s)) := by
  refine Representation.Equiv.mk (TensorProduct.prodRight T F F V W) fun g => ?_
  apply LinearMap.ext
  intro x
  induction x using TensorProduct.induction_on with
  | zero => simp only [map_zero]
  | add x y hx hy => simpa only [map_add] using congrArg₂ (· + ·) hx hy
  | tmul a x =>
    change TensorProduct.prodRight T F F V W (((r.prod s) g).baseChange F (a ⊗ₜ[T] x)) =
      ((extend (F := F) r).prod (extend (F := F) s)) g (TensorProduct.prodRight T F F V W (a ⊗ₜ[T] x))
    simp only [LinearMap.baseChange_tmul, TensorProduct.prodRight_tmul]
    exact Prod.ext (LinearMap.baseChange_tmul (r g) a x.1).symm
      (LinearMap.baseChange_tmul (s g) a x.2).symm

/-- Transport an equivariant isomorphism through scalar extension, using
independent finite bases to keep both carrier universes small. -/
def reeScalarExtensionEquiv (r : Representation T G V) (s : Representation T G W)
    {d d' : ℕ} (vb : Basis (Fin d) T V) (wb : Basis (Fin d') T W)
    (e : Representation.Equiv r s) :
    Representation.Equiv (scalarExtension F vb r) (scalarExtension F wb s) :=
  (scalarExtensionEquiv F vb r).symm.trans
    ((extendEquiv (F := F) e).trans (scalarExtensionEquiv F wb s))

end ScalarChange

variable (n : ℕ)
local instance : Fintype (ReeField n) := Fintype.ofFinite _

private def extendQuadratic {T F : Type} [Field T] [Field F] [Algebra T F] :
    Representation.Equiv (extend (F := F) (borelQuadraticLine (E := T) n)) (borelQuadraticLine (E := F) n) := by
  refine Representation.Equiv.mk (AlgebraTensorModule.rid T F F) fun g => ?_
  apply LinearMap.ext
  intro x
  induction x using TensorProduct.induction_on with
  | zero => simp
  | add x y hx hy => simpa only [map_add] using congrArg₂ (· + ·) hx hy
  | tmul a x =>
    change AlgebraTensorModule.rid T F F (((borelQuadraticLine (E := T) n) g).baseChange F (a ⊗ₜ[T] x)) =
      borelQuadraticLine (E := F) n g (AlgebraTensorModule.rid T F F (a ⊗ₜ[T] x))
    simp only [LinearMap.baseChange_tmul, AlgebraTensorModule.rid_tmul, borelQuadraticLine_apply]
    simp only [Algebra.smul_def, map_mul, map_intCast, mul_assoc]

section NativeStalk
variable {T : Type} [Field T] [CharZero T]
  {V W : Type*} [AddCommGroup V] [Module T V] [FiniteDimensional T V]
  [AddCommGroup W] [Module T W] [FiniteDimensional T W]

local notation "L" => AlgebraicClosure T
local notation "Γ" => reeFreeGeometricFundamentalGroup n
local notation "ι" => reeLaurentInertiaToGlobalFundamentalGroup n
local notation "β" => reeLaurentInertiaQuotient n

/-- Carry the quadratic-plus-critical chart decomposition to the
algebraic closure of its coefficient field, preserving the action on
both pieces. -/
def reeExtendedChartEquiv
    (r : Representation T Γ V) (w : Representation T (BorelGroup n) W)
    {d b : ℕ} (vb : Basis (Fin d) T V) (wb : Basis (Fin b) T W)
    (charts : Representation.Equiv (r.comp ι) (((borelQuadraticLine (E := T) n).prod w).comp β)) :
    Representation.Equiv ((scalarExtension L vb r).comp ι)
      (((borelQuadraticLine (E := L) n).prod (scalarExtension L wb w)).comp β) := by
  let f := scalarExtensionEquiv L vb (r.comp ι)
  let e := extendEquiv (F := L) charts
  let g := extendProd (F := L) (borelQuadraticLine (E := T) n) w
  let h := Ladic.representationProdEquiv (extendQuadratic (T := T) (F := L) n)
    (scalarExtensionEquiv L wb w)
  let k := g.trans h
  let k' : Representation.Equiv (extend (F := L) (((borelQuadraticLine (E := T) n).prod w).comp β))
      (((borelQuadraticLine (E := L) n).prod (scalarExtension L wb w)).comp β) :=
    Representation.Equiv.mk k.toLinearEquiv fun i => k.toIntertwiningMap.isIntertwining' (β i)
  exact f.symm.trans (e.trans k')

/-- At the Laurent point the finite-coefficient chart sum gives the
Gross inertia comparison over an algebraic closure. -/
def reeNativeChartInertiaMatch (hn : 1 ≤ n)
    (r : Representation T Γ V) (w : Representation T (BorelGroup n) W)
    {d : ℕ} (vb : Basis (Fin d) T V) (criticalRank : finrank T W = q n * (q n - 1))
    (central : ∃ c x, w (borelWild n (ThreeGroup.central c)) x ≠ x)
    (charts : Representation.Equiv (r.comp ι) (((borelQuadraticLine (E := T) n).prod w).comp β)) :
    Representation.Equiv ((scalarExtension L vb r).comp ι)
      ((reeActualGlobalDegreeDLinearRepresentation (E := L) n).comp ι) := by
  let wb := Module.finBasisOfFinrankEq T W criticalRank
  apply reeFourierInertiaMatch n hn (scalarExtension L vb r) (scalarExtension L wb w) (by simp)
  · obtain ⟨c, x, hx⟩ := central
    refine ⟨c, ?_⟩
    by_contra! fixed
    have hid : scalarExtension L wb w (borelWild n (ThreeGroup.central c)) = 1 := LinearMap.ext fixed
    have he := (scalarExtension_eq_one L wb w (borelWild n (ThreeGroup.central c))).mp hid
    exact hx (LinearMap.congr_fun he x)
  · exact reeExtendedChartEquiv n r w vb wb charts

/-- The group obtained by rigidity after scalar extension is the image of
the original finite-coefficient stalk on the Kummer subgroup. -/
def reeNativeFourierGrossImage (hn : 1 ≤ n)
    {C Z : Type} [CommGroup C] [Group Z]
    (deck : Γ →* C) (zeroInertia : Z →* deck.ker)
    (coxeterKilled : ∀ z, reeFreeGeometricMonodromy n (zeroInertia z : deck.ker) = 1)
    (r : Representation T Γ V) (w : Representation T (BorelGroup n) W)
    {d : ℕ} (vb : Basis (Fin d) T V) (criticalRank : finrank T W = q n * (q n - 1))
    (central : ∃ c x, w (borelWild n (ThreeGroup.central c)) x ≠ x)
    (charts : Representation.Equiv (r.comp ι) (((borelQuadraticLine (E := T) n).prod w).comp β))
    (rigidity : ReeCoverPhysicalRigidity n deck zeroInertia (scalarExtension L vb r)) :
    (Representation.asGroupHom (r.comp deck.ker.subtype)).range ≃* ReeMatrixGroup n := by
  let rL := scalarExtension L vb r
  let matched := reeNativeChartInertiaMatch n hn r w vb criticalRank central charts
  let upstairs := reeFourierGrossUpstairs n deck zeroInertia coxeterKilled rL rigidity matched
  exact (scalarExtension_imageEquiv L vb (r.comp deck.ker.subtype)).trans
    (reeFourierGrossImage n hn deck rL upstairs)

end NativeStalk
end Ree.RationalEquationField
