/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import ReePrymProperModel
import NormalizedCurveAffineChart
import Ladic.PrimeASBaseChange
import Mathlib.RingTheory.Localization.BaseChange
import Mathlib.RingTheory.Unramified.Dedekind

/-! The cubic equation is the full affine chart of the proper
normalization. Both the base coordinate and the generic root are preserved. -/
noncomputable section
namespace Ree.DefiningField.PrymModel
open CategoryTheory AlgebraicGeometry Ladic Polynomial InfinityChart
open scoped TensorProduct nonZeroDivisors
set_option backward.isDefEq.respectTransparency false
variable {k : Type} [Field k] [CharP k 3] (f : k[X])
local notation "R" => k[X]
local notation "Q" => RatFunc k
local notation "A" => PrimeASAlgebra 3 f
local notation "F" => prymCubicField f

private abbrev genericRingMap := (algebraMap Q F).comp (algebraMap R Q)
abbrev positiveNormalization := integralClosure R F

section
local instance affineAlgebra : Algebra A F := (primeASBaseChangeHom 3 (B := Q) f).toRingHom.toAlgebra
local instance affineTower : IsScalarTower R A F :=
  IsScalarTower.of_algebraMap_eq fun x => ((primeASBaseChangeHom 3 (B := Q) f).commutes x).symm

theorem affineGenericFraction (pos : 0 < f.natDegree) (prime : ¬3 ∣ f.natDegree) :
    IsFractionRing A F := by
  letI : Fact (Irreducible (primeASPolynomial 3 (algebraMap R Q f))) :=
    ⟨cubicPrimeToDegree_generic_irreducible f pos prime⟩
  letI : Field F := AdjoinRoot.instField
  letI : IsDomain A := cubicPrimeToDegree_affine_isDomain f pos prime
  let T := Q ⊗[R] A
  letI : Algebra A T := Algebra.TensorProduct.rightAlgebra
  let e₀ := primeASBaseChangeEquiv 3 (B := Q) f
  let e : T ≃ₐ[A] F := AlgEquiv.ofRingEquiv (f := e₀.toRingEquiv) (fun x =>
    congrArg (fun h : A →ₐ[R] F => h x) (primeASTensorForward_includeRight 3 (B := Q) f))
  let S := Algebra.algebraMapSubmonoid A (nonZeroDivisors R)
  letI : IsLocalization S T := IsLocalization.tensorRight Q (nonZeroDivisors R)
  letI : IsLocalization S F := IsLocalization.isLocalization_of_algEquiv S e
  have regular : S ≤ nonZeroDivisors A := by
    rintro _ ⟨a, ha, rfl⟩
    exact mem_nonZeroDivisors_iff_ne_zero.mpr
      (fun hz => mem_nonZeroDivisors_iff_ne_zero.mp ha
        (primeASAlgebra_base_injective 3 f (hz.trans (map_zero (algebraMap R A)).symm)))
  letI : FaithfulSMul A F := (faithfulSMul_iff_algebraMap_injective A F).mpr (IsLocalization.injective F regular)
  apply IsFractionRing.of_field
  intro z
  obtain ⟨⟨x,y⟩, hxy⟩ := IsLocalization.surj S z
  exact ⟨x, y, (eq_div_iff (IsLocalization.map_units F y).ne_zero).mpr hxy⟩

def affineNormalizationEquiv (pos : 0 < f.natDegree) (prime : ¬3 ∣ f.natDegree) :
    A ≃ₐ[R] positiveNormalization f := by
  letI : IsDomain A := cubicPrimeToDegree_affine_isDomain f pos prime
  letI : IsDedekindDomain A := isDedekindDomain.of_formallyUnramified R A
  letI : Fact (Irreducible (primeASPolynomial 3 (algebraMap R Q f))) :=
    ⟨cubicPrimeToDegree_generic_irreducible f pos prime⟩
  letI : Field F := AdjoinRoot.instField
  letI : IsFractionRing A F := affineGenericFraction f pos prime
  letI : IsIntegralClosure A R F := inferInstance
  exact IsIntegralClosure.equiv R A F (positiveNormalization f)

theorem affineNormalizationEquiv_generic (pos : 0 < f.natDegree) (prime : ¬3 ∣ f.natDegree) (a : A) :
    ((affineNormalizationEquiv f pos prime a : positiveNormalization f) : F) =
      primeASBaseChangeHom 3 (B := Q) f a := by
  letI : IsDomain A := cubicPrimeToDegree_affine_isDomain f pos prime
  letI : IsDedekindDomain A := isDedekindDomain.of_formallyUnramified R A
  letI : Fact (Irreducible (primeASPolynomial 3 (algebraMap R Q f))) :=
    ⟨cubicPrimeToDegree_generic_irreducible f pos prime⟩
  letI : Field F := AdjoinRoot.instField
  letI : IsFractionRing A F := affineGenericFraction f pos prime
  letI : IsIntegralClosure A R F := inferInstance
  exact IsIntegralClosure.algebraMap_equiv R A F (positiveNormalization f) a
end

private theorem genericMorphism_affine :
    Spec.map (CommRingCat.ofHom (genericRingMap f)) ≫ RationalBase.affine = genericMorphism k F := by
  change Spec.map (CommRingCat.ofHom (algebraMap R Q) ≫ CommRingCat.ofHom (algebraMap Q F)) ≫ _ = _
  rw [Spec.map_comp, Category.assoc]
  rfl

private def affineNormalizationChart : Spec (.of (positiveNormalization f)) ⟶ compactCurve k F :=
  Katz.NormalizedCurve.affineChart (genericRingMap f) RationalBase.affine (genericMorphism k F)
    (genericMorphism_affine f)

def affineCubicChart (pos : 0 < f.natDegree) (prime : ¬3 ∣ f.natDegree) :
    Spec (.of A) ⟶ compactCurve k F :=
  (Scheme.Spec.mapIso (affineNormalizationEquiv f pos prime).symm.toRingEquiv.toCommRingCatIso.op).hom ≫
    affineNormalizationChart f

instance affineCubicChart_open (pos : 0 < f.natDegree) (prime : ¬3 ∣ f.natDegree) :
    IsOpenImmersion (affineCubicChart f pos prime) := by
  unfold affineCubicChart affineNormalizationChart
  infer_instance

theorem affineCubicChart_over (pos : 0 < f.natDegree) (prime : ¬3 ∣ f.natDegree) :
    affineCubicChart f pos prime ≫ cover k F =
      Spec.map (CommRingCat.ofHom (algebraMap R A)) ≫ RationalBase.affine := by
  let e := affineNormalizationEquiv f pos prime
  change (Spec.map (CommRingCat.ofHom e.symm.toRingHom) ≫ affineNormalizationChart f) ≫ _ = _
  rw [Category.assoc, show affineNormalizationChart f ≫ cover k F = _ from
    Katz.NormalizedCurve.affineChart_over (genericRingMap f) RationalBase.affine (genericMorphism k F)
      (genericMorphism_affine f), ← Category.assoc, ← Spec.map_comp]
  have h : e.symm.toRingHom.comp (algebraMap R (positiveNormalization f)) = algebraMap R A :=
    RingHom.ext e.symm.commutes
  exact congrArg (fun m : R →+* A => Spec.map (CommRingCat.ofHom m) ≫ RationalBase.affine) h

@[reassoc] theorem affineCubicChart_generic (pos : 0 < f.natDegree) (prime : ¬3 ∣ f.natDegree) :
    Spec.map (CommRingCat.ofHom (primeASBaseChangeHom 3 (B := Q) f).toRingHom) ≫
      affineCubicChart f pos prime = (genericMorphism k F).toNormalization := by
  let e := affineNormalizationEquiv f pos prime
  have eq : (primeASBaseChangeHom 3 (B := Q) f).toRingHom.comp e.symm.toRingHom =
      (positiveNormalization f).val.toRingHom := by
    ext1 b
    exact (affineNormalizationEquiv_generic f pos prime (e.symm b)).symm.trans
      (congrArg (fun t : positiveNormalization f => (t : F)) (e.apply_symm_apply b))
  change Spec.map _ ≫ Spec.map (CommRingCat.ofHom e.symm.toRingHom) ≫ affineNormalizationChart f = _
  rw [← Category.assoc, ← Spec.map_comp]
  change Spec.map (CommRingCat.ofHom ((primeASBaseChangeHom 3 (B := Q) f).toRingHom.comp e.symm.toRingHom)) ≫ _ = _
  rw [eq]
  exact Katz.NormalizedCurve.affineChart_generic (genericRingMap f) RationalBase.affine
    (genericMorphism k F) (genericMorphism_affine f)

theorem affineCubicChart_range (pos : 0 < f.natDegree) (prime : ¬3 ∣ f.natDegree) (x : compactCurve k F) :
    (∃ z, affineCubicChart f pos prime z = x) ↔ ∃ y, RationalBase.affine y = cover k F x := by
  have eq : Set.range (affineCubicChart f pos prime) = Set.range (affineNormalizationChart f) :=
    (Scheme.Spec.mapIso (affineNormalizationEquiv f pos prime).symm.toRingEquiv.toCommRingCatIso.op).hom.surjective.range_comp (fun z => affineNormalizationChart f z)
  change x ∈ Set.range (affineCubicChart f pos prime) ↔ _
  rw [eq]
  exact Katz.NormalizedCurve.affineChart_range (genericRingMap f) RationalBase.affine (genericMorphism k F)
    (genericMorphism_affine f) x

end Ree.DefiningField.PrymModel
