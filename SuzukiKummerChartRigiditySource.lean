/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import SuzukiCompletedRigiditySource
import SuzukiKatzOriginalAffineEndpoint
import ReeLaurentPowerRigiditySource

/-! Coordinates of the marked Kummer point over the Gross uniformizer
and its original inverse affine parameter. -/
noncomputable section
namespace Suzuki.GrossMonodromy
open CategoryTheory AlgebraicGeometry Ladic Polynomial
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 600000
local notation "k" => GeometricConstants
local notation "F" => LaurentSeries GeometricConstants

variable (n : ℕ) (C : GeometricValuedClosure (grossBaseValue n)) (K : ClosureKummerMark n C)
local notation "A" => closureAlgebraicCore n C

abbrev closureRigidityConstants : Algebra k C.Ω :=
  ((algebraMap F C.Ω).comp (algebraMap k F)).toAlgebra

abbrev closureCoreConstants : Algebra k A :=
  ((algebraMap F A).comp (algebraMap k F)).toAlgebra

local instance : Algebra k C.Ω := closureRigidityConstants n C
local instance : Algebra k A := closureCoreConstants n C

def closureUpperRing : LaurentPolynomial k →+* C.Ω := (Spec.preimage K.point.val).hom

def closureUpperUnit : C.Ωˣ :=
  Units.map (closureUpperRing n C K).toMonoidHom (laurentPowerVariableUnit k)

private theorem upperRing_downstairs :
    (closureUpperRing n C K).comp (laurentPowerRingHom k (e n)) =
      (algebraMap F C.Ω).comp (LaurentPolynomial.eval₂ (algebraMap k F) inverseGrossParameter) := by
  have h := K.point.property
  have hz : Spec.map (CommRingCat.ofHom (closureUpperRing n C K)) = K.point.val := Spec.map_preimage _
  rw [←hz] at h
  change Spec.map _ ≫ Spec.map _ = Spec.map _ ≫ Spec.map _ at h
  rw [←Spec.map_comp,←Spec.map_comp] at h
  exact congrArg CommRingCat.Hom.hom (Spec.map_injective h)

theorem closureUpperRing_constants (c : k) :
    closureUpperRing n C K (LaurentPolynomial.C c) = algebraMap k C.Ω c := by
  change _ = algebraMap F C.Ω (algebraMap k F c)
  have q := DFunLike.congr_fun (upperRing_downstairs n C K) (LaurentPolynomial.C c)
  simpa only [RingHom.comp_apply,laurentPowerRingHom,LaurentPolynomial.eval₂_C] using q

theorem closureUpperUnit_power :
    (closureUpperUnit n C K : C.Ω) ^ e n = algebraMap F C.Ω (Ree.RigidityLaurent.parameter k) := by
  have q := DFunLike.congr_fun (upperRing_downstairs n C K) (LaurentPolynomial.T 1)
  simp only [RingHom.comp_apply,laurentPowerRingHom_variable,map_pow,LaurentPolynomial.eval₂_T,zpow_one] at q
  change _ = algebraMap F C.Ω (localParameter k) at q
  rw [localParameter_eq_single] at q
  exact q

def closureUpperCore : A :=
  ⟨(closureUpperUnit n C K : C.Ω),mem_algebraicClosure_iff'.mpr
    ⟨Polynomial.X^e n-Polynomial.C (Ree.RigidityLaurent.parameter k),
      Polynomial.monic_X_pow_sub_C _ (e_pos n).ne',by
        change Polynomial.aeval (closureUpperUnit n C K : C.Ω)
          (Polynomial.X^e n-Polynomial.C (Ree.RigidityLaurent.parameter k)) = 0
        simp only [map_sub,map_pow,Polynomial.aeval_X,Polynomial.aeval_C]
        exact sub_eq_zero.mpr (closureUpperUnit_power n C K)⟩⟩

theorem closureUpperCore_power :
    closureUpperCore n C K ^ e n = algebraMap F A (Ree.RigidityLaurent.parameter k) :=
  Subtype.ext (closureUpperUnit_power n C K)

theorem closureUpperRing_eval : closureUpperRing n C K =
    LaurentPolynomial.eval₂ (algebraMap k C.Ω) (closureUpperUnit n C K) := by
  apply IsLocalization.ringHom_ext (Submonoid.powers (X : k[X]))
  apply Polynomial.ringHom_ext
  · intro c
    simp only [RingHom.comp_apply,LaurentPolynomial.algebraMap_eq_toLaurent,Polynomial.toLaurent_C,
      LaurentPolynomial.eval₂_C]
    exact closureUpperRing_constants n C K c
  · simp only [RingHom.comp_apply,LaurentPolynomial.algebraMap_eq_toLaurent,Polynomial.toLaurent_X,
      LaurentPolynomial.eval₂_T,zpow_one]
    rfl

def closureOriginalCorePoint (γ : kˣ) : Spec (.of A) ⟶ Spec (.of k[X]) :=
  Spec.map (CommRingCat.ofHom (Polynomial.eval₂RingHom (algebraMap k A)
    (algebraMap k A (γ : k) * (closureUpperCore n C K)⁻¹ ^ h n)))

theorem closureOriginalCorePoint_over (γ : kˣ) :
    Spec.map (CommRingCat.ofHom (algebraMap A C.Ω)) ≫ closureOriginalCorePoint n C K γ =
      closureKummerAffinePoint n C K ≫ affineKummerOriginalMap k n γ := by
  change _ = (K.point.val ≫ inverseKummerAffineInclusion k) ≫ _
  have hz : Spec.map (CommRingCat.ofHom (closureUpperRing n C K)) = K.point.val := Spec.map_preimage _
  rw [←hz,closureUpperRing_eval]
  change Spec.map _ ≫ Spec.map _ = (Spec.map _ ≫ Spec.map _) ≫ Spec.map _
  rw [←Spec.map_comp,←Spec.map_comp,←Spec.map_comp,←CommRingCat.ofHom_comp,
    ←CommRingCat.ofHom_comp,←CommRingCat.ofHom_comp]
  apply congrArg (fun g : k[X] →+* C.Ω => Spec.map (CommRingCat.ofHom g))
  apply Polynomial.ringHom_ext
  · intro a
    simp only [RingHom.comp_apply,Polynomial.coe_eval₂RingHom,Polynomial.eval₂_C,
      LaurentPolynomial.eval₂_C]
    rfl
  · simp only [RingHom.comp_apply,Polynomial.coe_eval₂RingHom,Polynomial.eval₂_X,
      map_mul,map_pow,map_inv₀,Polynomial.eval₂_C,LaurentPolynomial.eval₂_C]
    simp [laurentPowerVariableUnit,LaurentPolynomial.eval₂_T,closureUpperCore]
    rfl

theorem closureUpperPoint_fixed (s : C.Ω ≃ₐ[F] C.Ω) :
    (krullFieldSpecIso s).hom ≫ K.point.val = K.point.val ↔
      s (closureUpperUnit n C K : C.Ω) = (closureUpperUnit n C K : C.Ω) := by
  have hz : Spec.map (CommRingCat.ofHom (closureUpperRing n C K)) = K.point.val := Spec.map_preimage _
  rw [←hz]
  change Spec.map (CommRingCat.ofHom s.toRingHom) ≫ Spec.map _ = Spec.map _ ↔ _
  rw [←Spec.map_comp,←CommRingCat.ofHom_comp]
  constructor
  · intro he
    exact DFunLike.congr_fun (congrArg CommRingCat.Hom.hom (Spec.map_injective he)) (LaurentPolynomial.T 1)
  · intro ht
    apply congrArg (fun g => Spec.map (CommRingCat.ofHom g))
    apply IsLocalization.ringHom_ext (Submonoid.powers (X : k[X]))
    apply Polynomial.ringHom_ext
    · intro c
      simp only [RingHom.comp_apply,LaurentPolynomial.algebraMap_eq_toLaurent,Polynomial.toLaurent_C,
        closureUpperRing_constants]
      exact s.commutes (algebraMap k F c)
    · simp only [RingHom.comp_apply,LaurentPolynomial.algebraMap_eq_toLaurent,Polynomial.toLaurent_X]
      exact ht

end Suzuki.GrossMonodromy
