/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import ReeClosedFrobeniusDegree
import ReeFourierExtensionFieldTrace

/-! Frobenius computed over a finite extension is a power of geometric
Frobenius at the same point of the original arithmetic affine line. -/
noncomputable section
namespace Ree.RationalEquationField
open CategoryTheory AlgebraicGeometry Ladic Katz Polynomial
open MarkedWeil
open Ree.DefiningField Katz.PolynomialFourier
set_option Elab.async false
set_option autoImplicit false
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1100000
variable {n : ℕ} (hn : 1 ≤ n)
local notation "Fq" => FieldOf n
local notation "Ω" => LaurentTower.Constants n
local notation "F" => definingKrullFrobenius n
local notation "y" => reeOriginalFourierPoint (reeOriginalKummerPoint hn) ≫ reeAffineDefiningFieldProjection n
variable {K : Type} [Field K] [CharP K 3] [Fintype K] [Algebra (FieldOf n) K] [Algebra K (LaurentTower.Constants n)]
  [IsScalarTower (FieldOf n) K (LaurentTower.Constants n)]
local notation "proj" => Spec.map (CommRingCat.ofHom (Polynomial.mapRingHom (algebraMap Fq K)))
local notation "x" => rationalPoint («Ω» := Ω)
local notation "ι" => algebraMap K Ω

theorem extensionFourierParameter_eq (t : K) :
    x t ≫ proj = geometricFourierParameter (ι t) := by
  change (Spec.map _ ≫ Spec.map _) ≫ Spec.map _ = Spec.map _
  rw [← Spec.map_comp,← Spec.map_comp]
  apply congrArg Spec.map
  apply CommRingCat.hom_ext
  apply Polynomial.ringHom_ext
  · intro z
    change ι (((C z).map (algebraMap Fq K)).eval t) = eval₂ (algebraMap Fq Ω) (ι t) (C z)
    rw [Polynomial.map_C,eval_C,eval₂_C,← IsScalarTower.algebraMap_apply]
  · change ι (((X : Fq[X]).map (algebraMap Fq K)).eval t) = eval₂ (algebraMap Fq Ω) (ι t) X
    rw [map_X,eval_X,eval₂_X]

theorem extensionKrullFrobenius_power (m s : ℕ) (hcard : Fintype.card K = q n^(m*s))
    (σ : Ω ≃ₐ[K] Ω) (power : ∀ z : Ω, σ z = z^Fintype.card K) :
    (krullFieldSpecIso σ).symm = krullFieldSpecIso (((F^m)⁻¹)^s) := by
  have equal : σ.toRingEquiv = (F^(m*s)).toRingEquiv := by
    ext z
    exact (power z).trans ((congrArg (fun d : ℕ => z^d) hcard).trans (definingFrobenius_power (m*s) z).symm)
  rw [inv_pow,← pow_mul]
  apply Iso.ext
  exact congrArg (fun e : Ω ≃+* Ω => Spec.map (CommRingCat.ofHom e.symm.toRingHom)) equal

theorem extensionFourierFrobenius_power (m s : ℕ) (hcard : Fintype.card K = q n^(m*s))
    (σ : Ω ≃ₐ[K] Ω) (power : ∀ z : Ω, σ z = z^Fintype.card K) (t : K)
    (rational : (ι t)^(q n^m) = ι t)
    (r : finiteEtaleGeometricFiber (geometricFourierParameter (ι t)) ≅ finiteEtaleGeometricFiber y) :
    extensionFourierFrobenius hn σ t (pointFiberIso (extensionFourierParameter_eq t) ≪≫ r) =
      (closedParameterFrobenius hn m (ι t) rational r)^s := by
  let z := geometricFourierParameter (ι t)
  let τ : geometricPointStabilizer (k := Fq) z :=
    ⟨(F^m)⁻¹,(geometricPointStabilizer _).inv_mem (geometricFourierParameter_fixed m _ rational)⟩
  change Aut.autMulEquivOfIso (_ ≪≫ r) _ = (Aut.autMulEquivOfIso r ((geometricPointStabilizerAction z) τ))^s
  rw [transport_aut_comp,← map_pow,← map_pow,finiteEtaleBaseChangeFundamentalGroupMap_precompose]
  apply congrArg (Aut.autMulEquivOfIso r)
  have eq := extensionKrullFrobenius_power m s hcard σ power
  have fixed : (krullFieldSpecIso σ).inv ≫ z = z := by
    dsimp only [z]
    rw [← extensionFourierParameter_eq (n := n) t,← Category.assoc,point_fixed]
  rw [changePoint_precompose (extensionFourierParameter_eq t) _ _ fixed]
  change finiteEtaleFiberPrecompose z (krullFieldSpecIso σ).symm fixed =
    finiteEtaleFiberPrecompose z (krullFieldSpecIso (((F^m)⁻¹)^s)) (τ^s).property
  apply Iso.ext
  apply NatTrans.ext
  funext U
  apply ConcreteCategory.hom_ext
  intro u
  apply Subtype.ext
  exact congrArg (fun e : Spec (.of Ω) ≅ Spec (.of Ω) => e.hom ≫ u.val) eq

end Ree.RationalEquationField
