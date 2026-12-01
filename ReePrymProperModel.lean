/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import ReePrymCubicFunctionField
import Ree.ReeRationalBase
import Ladic.RelativeNormalizationFinite
import Ladic.RelativeNormalizationAffineModel
import Ladic.MonogenicNormalizationModels
import Ladic.SchemeBinaryDescent

/-! Compactification of the Artin–Schreier cubic fields in the Prym
construction by relative normalization of the two-chart rational line.
The coordinate on its affine chart is the original abscissa. -/
noncomputable section
namespace Ree.DefiningField.PrymModel
open Ladic CategoryTheory CategoryTheory.Limits AlgebraicGeometry Polynomial
open InfinityChart
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 650000
variable (k : Type) [Field k] [CharP k 3]
local notation "Q" => RatFunc k
local notation "σ" => RationalInversion.coordinateInversion k

private def overlapParameter : LaurentPolynomial k →+* Q :=
  LaurentPolynomial.eval₂ (algebraMap k Q) (Units.mk0 RatFunc.X (RatFunc.X_ne_zero (K := k)))⁻¹

private theorem affineParameter :
    (overlapParameter k).comp (oppositeCoordinate (K := k)) = algebraMap k[X] Q := by
  apply Polynomial.ringHom_ext
  · intro a
    change overlapParameter k (Polynomial.eval₂ LaurentPolynomial.C (LaurentPolynomial.T (-1)) (C a)) = _
    rw [eval₂_C]
    exact (LaurentPolynomial.eval₂_C ..).trans (IsScalarTower.algebraMap_apply k k[X] Q a)
  · change overlapParameter k (Polynomial.eval₂ LaurentPolynomial.C (LaurentPolynomial.T (-1)) X) = _
    rw [eval₂_X, RatFunc.algebraMap_X]
    simpa only [overlapParameter, Nat.cast_one, inv_inv, pow_one, Units.val_mk0] using! LaurentPolynomial.eval₂_T_neg_n
      (algebraMap k Q) (Units.mk0 RatFunc.X (RatFunc.X_ne_zero (K := k)))⁻¹ 1

private theorem reciprocalParameter :
    (overlapParameter k).comp (laurentCoordinate (K := k)) =
      (σ).toRingHom.comp (algebraMap k[X] Q) := by
  apply Polynomial.ringHom_ext
  · intro a
    change overlapParameter k (Polynomial.eval₂ LaurentPolynomial.C (LaurentPolynomial.T 1) (C a)) =
      σ (algebraMap k[X] Q (C a))
    rw [eval₂_C]
    have h : (algebraMap k[X] Q) (C a) = algebraMap k Q a := (IsScalarTower.algebraMap_apply k k[X] Q a).symm
    rw [h, (σ).commutes]
    exact LaurentPolynomial.eval₂_C .. 
  · change overlapParameter k (Polynomial.eval₂ LaurentPolynomial.C (LaurentPolynomial.T 1) X) =
      σ (algebraMap k[X] Q X)
    rw [eval₂_X, RatFunc.algebraMap_X, RationalInversion.coordinateInversion_X]
    simpa only [overlapParameter, Nat.cast_one, pow_one, Units.val_inv_eq_inv_val, Units.val_mk0] using!
      LaurentPolynomial.eval₂_T_n (algebraMap k Q) (Units.mk0 RatFunc.X (RatFunc.X_ne_zero (K := k)))⁻¹ 1

def genericPoint : Spec (.of Q) ⟶ RationalBase.base (K := k) :=
  Spec.map (CommRingCat.ofHom (algebraMap k[X] Q)) ≫ RationalBase.affine

theorem genericPoint_reciprocal :
    Spec.map (CommRingCat.ofHom ((σ).toRingHom.comp (algebraMap k[X] Q))) ≫
      RationalBase.infinity = genericPoint k := by
  unfold genericPoint
  rw [← reciprocalParameter, ← affineParameter]
  change Spec.map (CommRingCat.ofHom (laurentCoordinate (K := k)) ≫ CommRingCat.ofHom (overlapParameter k)) ≫ _ =
    Spec.map (CommRingCat.ofHom (oppositeCoordinate (K := k)) ≫ CommRingCat.ofHom (overlapParameter k)) ≫ _
  rw [Spec.map_comp, Spec.map_comp, Category.assoc, Category.assoc]
  exact congrArg (fun m => Spec.map (CommRingCat.ofHom (overlapParameter k)) ≫ m)
    (pushout.condition (f := RationalBase.negative (K := k)) (g := RationalBase.positive (K := k))).symm

variable (F : Type) [CommRing F] [Algebra (RatFunc k) F]
def genericMorphism : Spec (.of F) ⟶ RationalBase.base (K := k) :=
  Spec.map (CommRingCat.ofHom (algebraMap Q F)) ≫ genericPoint k

instance genericMorphism_quasiCompact : QuasiCompact (genericMorphism k F) := by
  letI : QuasiSeparatedSpace (RationalBase.base (K := k)) :=
    quasiSeparatedSpace_of_quasiSeparated (RationalBase.structureMap (K := k))
  infer_instance

abbrev compactCurve : Scheme := (genericMorphism k F).normalization
abbrev cover : compactCurve k F ⟶ RationalBase.base (K := k) := (genericMorphism k F).fromNormalization

section Field
variable (L : Type) [Field L] [Algebra (RatFunc k) L] [FiniteDimensional (RatFunc k) L] [Algebra.IsSeparable (RatFunc k) L]
private abbrev chartMap (e : Q ≃ₐ[k] Q) :=
  (algebraMap Q L).comp (e.toRingHom.comp (algebraMap k[X] Q))

private theorem finiteChart (e : Q ≃ₐ[k] Q) :
    IsFinite (Spec.map (CommRingCat.ofHom (chartMap k L e))).fromNormalization := by
  let R := k[X]
  let φ := chartMap k L e
  apply specRelativeNormalization_isFinite φ
  letI : Algebra R L := φ.toAlgebra
  letI : SMul R L := Algebra.toSMul
  have transported := fractionRing_transport_field (R := R) e.toRingEquiv
  letI : Algebra R Q := (e.toRingHom.comp (algebraMap k[X] (RatFunc k))).toAlgebra
  letI : SMul R Q := Algebra.toSMul
  letI : IsFractionRing R Q := transported
  letI : IsScalarTower R Q L := IsScalarTower.of_algebraMap_eq' rfl
  let N := integralClosure R L
  letI : Algebra R N := inferInstanceAs (Algebra R (integralClosure R L))
  letI : SMul R N := Algebra.toSMul
  letI : Algebra N L := N.toAlgebra
  letI : SMul N L := Algebra.toSMul
  letI : IsScalarTower R N L := IsScalarTower.of_algebraMap_eq' rfl
  exact IsIntegralClosure.finite R Q L N

theorem cover_finite : IsFinite (cover k L) := by
  let f := genericMorphism k L
  let i := RationalBase.affine (K := k)
  let j := RationalBase.infinity (K := k)
  let p := Spec.map (CommRingCat.ofHom (chartMap k L (AlgEquiv.refl : Q ≃ₐ[k] Q)))
  let m := Spec.map (CommRingCat.ofHom (chartMap k L σ))
  have hp : p ≫ i = f := by
    change Spec.map (CommRingCat.ofHom (algebraMap k[X] Q) ≫ CommRingCat.ofHom (algebraMap Q L)) ≫ _ = _
    rw [Spec.map_comp, Category.assoc]; rfl
  have hm : m ≫ j = f := by
    change Spec.map (CommRingCat.ofHom ((σ).toRingHom.comp (algebraMap k[X] Q)) ≫
      CommRingCat.ofHom (algebraMap Q L)) ≫ _ = _
    rw [Spec.map_comp, Category.assoc, genericPoint_reciprocal]; rfl
  exact property_of_binary_pullbacks (@IsFinite) i j RationalBase.covered f.fromNormalization
    (pullback.fst f.fromNormalization i) (pullback.fst f.fromNormalization j)
    (pullback.snd f.fromNormalization i) (pullback.snd f.fromNormalization j)
    (IsPullback.of_hasPullback _ _) (IsPullback.of_hasPullback _ _)
    (relativeNormalization_chartFinite f p i hp (finiteChart k L _))
    (relativeNormalization_chartFinite f m j hm (finiteChart k L _))

theorem compactCurve_proper : IsProper (cover k L ≫ RationalBase.structureMap) := by
  letI := cover_finite k L
  infer_instance
end Field

theorem primeToDegree_proper (f : k[X]) (pos : 0 < f.natDegree) (prime : ¬3 ∣ f.natDegree) :
    IsFinite (cover k (prymCubicField f)) ∧ IsProper (cover k (prymCubicField f) ≫ RationalBase.structureMap) := by
  letI : Fact (Irreducible (primeASPolynomial 3 (algebraMap k[X] Q f))) :=
    ⟨cubicPrimeToDegree_generic_irreducible f pos prime⟩
  letI : Field (prymCubicField f) := AdjoinRoot.instField
  letI : Algebra.IsSeparable Q (prymCubicField f) := (Algebra.FormallyEtale.iff_isSeparable Q _).mp inferInstance
  exact ⟨cover_finite k _, compactCurve_proper k _⟩

theorem prym_curves_proper (n : ℕ) (t : k) :
    IsProper (cover k (prymCubicField (prymPhase n t)) ≫ RationalBase.structureMap) ∧
    IsProper (cover k (prymCubicField ((prymPhase n t).comp (X^2))) ≫ RationalBase.structureMap) := by
  have h := D_mod_three n
  constructor <;> apply (primeToDegree_proper k _ ?_ ?_).2 <;>
    simp only [natDegree_comp, natDegree_X_pow, prymPhase_degree, Nat.dvd_iff_mod_eq_zero] <;> omega

end Ree.DefiningField.PrymModel
