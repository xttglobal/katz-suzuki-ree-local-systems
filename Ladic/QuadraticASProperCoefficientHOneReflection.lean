/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Ladic.QuadraticASProperGlobalUnitsKummer
import Ladic.QuadraticASProperNativePicardReflectionSign
import Ladic.CompatibleCyclicKummerPullbackNaturality
import Ladic.NativeFiniteCyclicHOneTateLinearEquiv
import Ladic.AdditiveTorsionTateEquiv
import Ladic.EllAdicFiniteCohomologyPullback

/- Constant-coefficient H¹ of the same proper Gaussian curve. The
global-unit root producer discharges Kummer injectivity, the compatible
primitive roots discharge the finite coefficient comparisons, and native
Picard norm transport proves the geometric reflection sign. -/
noncomputable section
namespace Ladic.GaussianProper
open CategoryTheory Opposite AlgebraicGeometry AlgebraicGeometry.Scheme
open Ree.InfinityChart
open scoped TensorProduct
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true
variable {K : Type} [Field K] [CharP K 3] [IsAlgClosed K]
variable (ℓ : ℕ) [Fact ℓ.Prime] (hunit : IsUnit (ℓ : K))

private theorem primePower_global_unit (hunit : IsUnit (ℓ : K)) (r : ℕ) :
    IsUnit ((ℓ ^ r : ℕ) : Γ(curve (K := K), ⊤)) := by
  simpa only [map_pow, map_natCast, Nat.cast_pow] using
    (hunit.pow r).map (globalConstants (K := K))

def compatibleKummerPicardTorsionEquiv (r : ℕ) :
    proetaleConstantCyclicCohomologyGroup (curve (K := K)) (ℓ ^ r) 1 ≃+
      additiveTorsionSubgroup (NativeGeometricPicard (curve (K := K))) (ℓ ^ r) :=
  (additiveTorsionImageEquiv (ℓ ^ r)
    (compatibleCyclicKummerHOneMap (structureMap (K := K)) ℓ
      (Fact.out : ℓ.Prime).pos hunit r)
    (compatibleCyclicKummerHOneMap_injective (structureMap (K := K)) ℓ
      (Fact.out : ℓ.Prime).pos hunit r (primePower_global_unit ℓ hunit r)
      (gaussianProperGlobalUnits_roots (ℓ ^ r) (pow_pos (Fact.out : ℓ.Prime).pos r)))
    (compatibleCyclicKummerHOneMap_image_iff (structureMap (K := K)) ℓ
      (Fact.out : ℓ.Prime).pos hunit r (primePower_global_unit ℓ hunit r))).trans
    (additiveTorsionEquiv (proetaleHOneGeometricPicardAddEquiv (curve (K := K))) (ℓ ^ r))

theorem compatibleKummerPicardTorsionEquiv_coordinate (r : ℕ)
    (x : proetaleConstantCyclicCohomologyGroup (curve (K := K)) (ℓ ^ r) 1) :
    (compatibleKummerPicardTorsionEquiv ℓ hunit r x).val =
      proetaleHOneGeometricPicardClass (curve (K := K))
        (compatibleCyclicKummerHOneMap (structureMap (K := K)) ℓ
          (Fact.out : ℓ.Prime).pos hunit r x) := rfl

theorem compatibleKummerPicardTorsionEquiv_transition (r : ℕ)
    (x : proetaleConstantCyclicCohomologyGroup (curve (K := K)) (ℓ ^ (r + 1)) 1) :
    compatibleKummerPicardTorsionEquiv ℓ hunit r
        (constantCyclicHOneReduction (curve (K := K)) ℓ r x) =
      additiveTorsionTransition _ ℓ r (compatibleKummerPicardTorsionEquiv ℓ hunit (r + 1) x) := by
  apply Subtype.ext
  let E := proetaleHOneGeometricPicardAddEquiv (curve (K := K))
  change E (compatibleCyclicKummerHOneMap (structureMap (K := K)) ℓ
      (Fact.out : ℓ.Prime).pos hunit r
      (constantCyclicHOneReduction (curve (K := K)) ℓ r x)) =
    ℓ • E (compatibleCyclicKummerHOneMap (structureMap (K := K)) ℓ
      (Fact.out : ℓ.Prime).pos hunit (r + 1) x)
  exact (congrArg E (compatibleCyclicKummerHOneMap_transition (structureMap (K := K)) ℓ
    (Fact.out : ℓ.Prime).pos hunit r x)).trans (map_nsmul E ℓ _)

theorem compatibleKummerPicardTorsionEquiv_pullback
    (f : curve (K := K) ⟶ curve (K := K)) (hf : f ≫ structureMap = structureMap)
    (r : ℕ) (x : proetaleConstantCyclicCohomologyGroup (curve (K := K)) (ℓ ^ r) 1) :
    (compatibleKummerPicardTorsionEquiv ℓ hunit r
        (ellAdicFiniteCohomologyPullback f ℓ r 1 x)).val =
      nativeGeometricPicardPullbackHom f (compatibleKummerPicardTorsionEquiv ℓ hunit r x).val := by
  rw [compatibleKummerPicardTorsionEquiv_coordinate, compatibleKummerPicardTorsionEquiv_coordinate]
  exact (congrArg (proetaleHOneGeometricPicardClass (curve (K := K)))
    (compatibleCyclicKummerHOneMap_pullback f structureMap structureMap hf ℓ hunit r x)).trans
      (proetaleHOneGeometricPicardClass_pullback f
        (compatibleCyclicKummerHOneMap (structureMap (K := K)) ℓ
          (Fact.out : ℓ.Prime).pos hunit r x))

private theorem nativePicard_torsion_reflection_neg
    (m : ℕ) (hm : 0 < m) (x : NativeGeometricPicard (curve (K := K)))
    (hx : m • x = 0) : nativeGeometricPicardPullback (reflection (K := K)) x = -x := by
  have hn : m • nativePicardNorm x = 0 :=
    (map_nsmul (nativePicardNormAddHom (K := K)) m x).symm.trans
      ((congrArg (nativePicardNormAddHom (K := K)) hx).trans
        (nativePicardNormAddHom (K := K)).map_zero)
  have hz := RationalBase.nativeRationalBasePicard_torsion_zero (nativePicardNorm x) m hm hn
  have hs : x + nativeGeometricPicardPullback (reflection (K := K)) x = 0 :=
    (nativePicardNorm_pullback_reflectionSum x).symm.trans
      ((congrArg (nativeGeometricPicardPullback (projection (K := K))) hz).trans
        (nativeGeometricPicardPullback_zero (projection (K := K))))
  calc
    _ = -x + (x + nativeGeometricPicardPullback (reflection (K := K)) x) := by abel
    _ = -x := by rw [hs, add_zero]

theorem finiteCoefficientHOne_reflection_neg (hunit : IsUnit (ℓ : K)) (r : ℕ)
    (x : proetaleConstantCyclicCohomologyGroup (curve (K := K)) (ℓ ^ r) 1) :
    ellAdicFiniteCohomologyPullback (reflection (K := K)) ℓ r 1 x = -x := by
  apply (compatibleKummerPicardTorsionEquiv ℓ hunit r).injective
  apply Subtype.ext
  have hf : reflection (K := K) ≫ structureMap = structureMap := by
    unfold structureMap
    rw [← Category.assoc, reflection_projection]
  rw [compatibleKummerPicardTorsionEquiv_pullback ℓ hunit reflection hf, map_neg]
  exact nativePicard_torsion_reflection_neg (ℓ ^ r) (pow_pos (Fact.out : ℓ.Prime).pos r)
    (compatibleKummerPicardTorsionEquiv ℓ hunit r x).val
    (compatibleKummerPicardTorsionEquiv ℓ hunit r x).property

def coefficientHOnePicardTateLinearEquiv :
    (curve (K := K)).EllAdicCohomology ℓ 1 ≃ₗ[ℤ_[ℓ]]
      additiveTorsionTate (NativeGeometricPicard (curve (K := K))) ℓ :=
  nativeFiniteCyclicHOneTateLinearEquiv (curve (K := K)) ℓ
    (NativeGeometricPicard (curve (K := K)))
    (fun r => compatibleKummerPicardTorsionEquiv ℓ hunit r)
    (fun r x => compatibleKummerPicardTorsionEquiv_transition ℓ hunit r x)

theorem coefficientHOnePicardTateLinearEquiv_coordinate
    (x : (curve (K := K)).EllAdicCohomology ℓ 1) (r : ℕ) :
    (coefficientHOnePicardTateLinearEquiv ℓ hunit x).val r =
      compatibleKummerPicardTorsionEquiv ℓ hunit r
        (Sheaf.H.map ((ellAdicConstantCone (curve (K := K)) ℓ).π.app (op r)) 1 x) :=
  nativeFiniteCyclicHOneTateLinearEquiv_coordinate (curve (K := K)) ℓ
    (NativeGeometricPicard (curve (K := K)))
    (fun r => compatibleKummerPicardTorsionEquiv ℓ hunit r)
    (fun r x => compatibleKummerPicardTorsionEquiv_transition ℓ hunit r x) x r

theorem coefficientHOnePicardTateLinearEquiv_pullback
    (f : curve (K := K) ⟶ curve (K := K)) (hf : f ≫ structureMap = structureMap)
    (x : (curve (K := K)).EllAdicCohomology ℓ 1) :
    coefficientHOnePicardTateLinearEquiv ℓ hunit (ellAdicCohomologyPullback f ℓ 1 x) =
      additiveTorsionTateLinearMap (nativeGeometricPicardPullbackHom f) ℓ
        (coefficientHOnePicardTateLinearEquiv ℓ hunit x) := by
  apply Subtype.ext
  funext r
  apply Subtype.ext
  rw [coefficientHOnePicardTateLinearEquiv_coordinate]
  have hr := ellAdicCohomologyPullback_reduction f ℓ r 1 x
  have hc := compatibleKummerPicardTorsionEquiv_pullback ℓ hunit f hf r
    (Sheaf.H.map ((ellAdicConstantCone (curve (K := K)) ℓ).π.app (op r)) 1 x)
  exact (congrArg (fun z => (compatibleKummerPicardTorsionEquiv ℓ hunit r z).val) hr).trans
    (hc.trans (congrArg (fun z => nativeGeometricPicardPullbackHom f z.val)
      (coefficientHOnePicardTateLinearEquiv_coordinate ℓ hunit x r)).symm)

theorem coefficientHOne_reflection_neg (hunit : IsUnit (ℓ : K))
    (x : (curve (K := K)).EllAdicCohomology ℓ 1) :
    ellAdicCohomologyPullback (reflection (K := K)) ℓ 1 x = -x := by
  apply (coefficientHOnePicardTateLinearEquiv ℓ hunit).injective
  have hf : reflection (K := K) ≫ structureMap = structureMap := by
    unfold structureMap
    rw [← Category.assoc, reflection_projection]
  rw [coefficientHOnePicardTateLinearEquiv_pullback ℓ hunit reflection hf,
    nativePicardTate_reflection_neg, map_neg]

theorem rationalCoefficientHOne_reflection_neg
    (hunit : IsUnit (ℓ : K))
    (x : ℚ_[ℓ] ⊗[ℤ_[ℓ]] (curve (K := K)).EllAdicCohomology ℓ 1) :
    (ellAdicCohomologyPullbackLinearMap (reflection (K := K)) ℓ 1).baseChange ℚ_[ℓ] x = -x := by
  refine TensorProduct.induction_on x ?_ ?_ ?_
  · simp only [map_zero, neg_zero]
  · intro a v
    rw [LinearMap.baseChange_tmul]
    change a ⊗ₜ[ℤ_[ℓ]] ellAdicCohomologyPullback (reflection (K := K)) ℓ 1 v =
      -(a ⊗ₜ[ℤ_[ℓ]] v)
    rw [coefficientHOne_reflection_neg ℓ hunit, TensorProduct.tmul_neg]
  · intro a b ha hb
    rw [map_add, ha, hb, neg_add]

end Ladic.GaussianProper
