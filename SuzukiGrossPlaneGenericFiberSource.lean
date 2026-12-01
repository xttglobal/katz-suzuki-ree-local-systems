/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import SuzukiGrossPlaneSchemeFactorSource
import Mathlib.AlgebraicGeometry.Pullbacks

/-! The generic plane fiber identifies the Laurent fiber by base change.
The torus used for the cover has coordinate 1/t, so its wild Laurent
point sends the torus coordinate to the uniformizer. -/
noncomputable section
namespace Suzuki.GrossPlane
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry AlgebraicGeometry.Scheme GrossMonodromy
open scoped TensorProduct
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 700000

section Cartesian
variable {Q K F : Type} [Field Q] [Field K] [Field F] [Algebra Q K] [Algebra Q F]
    {Y T : Scheme} (g : Y ⟶ T) (η : Spec (.of Q) ⟶ T) (P : Spec (.of K) ⟶ Y)
    (generic : IsPullback P (Spec.map (CommRingCat.ofHom (algebraMap Q K))) g η)
    (u : Spec (.of F) ⟶ T)
    (hu : Spec.map (CommRingCat.ofHom (algebraMap Q F)) ≫ η = u)
local notation "A" => F ⊗[Q] K
local notation "leftMap" => Spec.map (CommRingCat.ofHom (algebraMap F A))
local notation "rightMap" => Spec.map (CommRingCat.ofHom (AlgHom.toRingHom (Algebra.TensorProduct.includeRight : K →ₐ[Q] A)))

private theorem tensor_square : IsPullback rightMap leftMap
    (Spec.map (CommRingCat.ofHom (algebraMap Q K))) (Spec.map (CommRingCat.ofHom (algebraMap Q F))) := by
  apply IsPullback.flip
  refine IsPullback.of_iso_pullback ?_ (pullbackSpecIso Q F K).symm
    (pullbackSpecIso_inv_fst' ..) (pullbackSpecIso_inv_snd ..)
  · constructor
    rw [←Spec.map_comp,←Spec.map_comp]
    exact congrArg Spec.map (CommRingCat.hom_ext ((IsScalarTower.algebraMap_eq Q F A).symm.trans
      (Algebra.TensorProduct.includeRight : K →ₐ[Q] A).comp_algebraMap.symm))

include generic hu in
theorem generic_base_change : IsPullback (rightMap ≫ P) leftMap g u := by
  rw [←hu]
  exact (tensor_square (Q := Q) (K := K) (F := F)).paste_horiz generic

def genericFiberIso : pullback g u ≅ Spec (.of A) :=
  (generic_base_change g η P generic u hu).isoPullback.symm

theorem genericFiberIso_base : (genericFiberIso g η P generic u hu).inv ≫ pullback.snd g u = leftMap :=
  (generic_base_change g η P generic u hu).isoPullback_hom_snd

theorem genericFiberIso_point : (genericFiberIso g η P generic u hu).inv ≫ pullback.fst g u = rightMap ≫ P :=
  (generic_base_change g η P generic u hu).isoPullback_hom_fst

end Cartesian

private theorem laurentEvaluation {k R S : Type} [Field k] [Field R] [Field S] [Algebra k R] [Algebra k S]
    (f : R →ₐ[k] S) (a : Rˣ) (b : Sˣ) (h : f (a:R) = (b:S)) (x : LaurentPolynomial k) :
    f ((LaurentPolynomial.eval₂ (algebraMap k R) a) x) =
      LaurentPolynomial.eval₂ (algebraMap k S) b x := by
  induction x using LaurentPolynomial.induction_on'
  case add x y hx hy => simp only [map_add,hx,hy]
  case C_mul_T j c =>
    simp only [map_mul,LaurentPolynomial.eval₂_C,LaurentPolynomial.eval₂_T,AlgHom.commutes,
      Units.val_zpow_eq_zpow_val,map_zpow₀,h]

local notation "k" => GeometricConstants
local notation "F" => LaurentSeries GeometricConstants
variable (n : ℕ)
local notation "Q" => quotientField n
local instance : Algebra Q F := quotientCompletionAlgebra n

def genericUnit : Qˣ := (Units.mk0 (baseCoordinate n) (by
  change (quotientMap n).equivFieldRange RatFunc.X ≠ 0
  exact (map_ne_zero _).mpr RatFunc.X_ne_zero))⁻¹

def quotientGenericPoint : Spec (.of Q) ⟶ multiplicativeLine k := multiplicativeLinePoint k Q (genericUnit n)

theorem complete_generic_point : Spec.map (CommRingCat.ofHom (algebraMap Q F)) ≫ quotientGenericPoint n =
    multiplicativeLinePoint k F (wildInverseCoordinate («k» := k)) := by
  change Spec.map _ ≫ Spec.map _ = Spec.map _
  rw [←Spec.map_comp]
  apply congrArg Spec.map
  apply CommRingCat.hom_ext
  apply RingHom.ext
  intro x
  change quotientCompletion n ((LaurentPolynomial.eval₂ (algebraMap k Q) (genericUnit n)) x) =
    (LaurentPolynomial.eval₂ (algebraMap k F) (wildInverseCoordinate («k» := k))) x
  apply laurentEvaluation
  change quotientCompletion n (baseCoordinate n)⁻¹ = localParameter k
  rw [map_inv₀,completion_coordinate,localS,inv_inv]

end Suzuki.GrossPlane
