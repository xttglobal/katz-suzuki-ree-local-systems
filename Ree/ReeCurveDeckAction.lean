/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import Ree.ReeOverlapDeck

@[expose] public noncomputable section
namespace Ree.InfinityChart
open Polynomial Ladic CategoryTheory CategoryTheory.Limits AlgebraicGeometry
open scoped TensorProduct LaurentPolynomial
variable {K : Type} [Field K] [CharP K 3]

def specIso {A : Type} [CommRing A] [Algebra K A] (e : A ≃ₐ[K] A) :
    Spec (.of A) ≅ Spec (.of A) := Scheme.Spec.mapIso e.toRingEquiv.toCommRingCatIso.op

theorem specIso_compatible {A B : Type} [CommRing A] [CommRing B] [Algebra K A] [Algebra K B]
    (f : A →ₐ[K] B) (a : A ≃ₐ[K] A) (b : B ≃ₐ[K] B)
    (h : b.toAlgHom.comp f = f.comp a.toAlgHom) :
    Spec.map (CommRingCat.ofHom f.toRingHom) ≫ (specIso a).hom =
      (specIso b).hom ≫ Spec.map (CommRingCat.ofHom f.toRingHom) := by
  change Spec.map (CommRingCat.ofHom f.toRingHom) ≫ Spec.map (CommRingCat.ofHom a.toRingHom) =
    Spec.map (CommRingCat.ofHom b.toRingHom) ≫ Spec.map (CommRingCat.ofHom f.toRingHom)
  rw [← Spec.map_comp, ← Spec.map_comp]
  exact congrArg (fun e : A →ₐ[K] B => Spec.map (CommRingCat.ofHom e.toRingHom)) h.symm

def glueSchemeIso {U V W : Scheme} (f : W ⟶ U) (g : W ⟶ V) [HasPushout f g]
    (a : U ≅ U) (b : V ≅ V) (o : W ≅ W)
    (ha : f ≫ a.hom = o.hom ≫ f) (hb : g ≫ b.hom = o.hom ≫ g) :
    pushout f g ≅ pushout f g := asIso (pushout.map f g f g a.hom b.hom o.hom ha hb)

/-- Gluing compatible chart automorphisms, with the overlap also an isomorphism. -/
def glueDeckIso (n : ℕ) (s : K) (hs : s ≠ 0)
    (a : QuadraticLocalCurveAlgebra n s ≃ₐ[K] QuadraticLocalCurveAlgebra n s)
    (b : CoordinateAlgebra n s ≃ₐ[K] CoordinateAlgebra n s)
    (o : OverlapAlgebra n s ≃ₐ[K] OverlapAlgebra n s)
    (ha : o.toAlgHom.comp (affineToOverlapAlg n s) = (affineToOverlapAlg n s).comp a.toAlgHom)
    (hb : o.toAlgHom.comp (infinityToOverlapAlg n s hs) =
      (infinityToOverlapAlg n s hs).comp b.toAlgHom) :
    gluedCurve n s hs ≅ gluedCurve n s hs :=
  glueSchemeIso (toAffine n s) (toInfinity n s hs) (specIso a) (specIso b) (specIso o)
    (specIso_compatible (affineToOverlapAlg n s) a o ha)
    (specIso_compatible (infinityToOverlapAlg n s hs) b o hb)

@[simp] theorem glueDeckIso_affine (n : ℕ) (s : K) (hs : s ≠ 0)
    (a : QuadraticLocalCurveAlgebra n s ≃ₐ[K] QuadraticLocalCurveAlgebra n s)
    (b : CoordinateAlgebra n s ≃ₐ[K] CoordinateAlgebra n s)
    (o : OverlapAlgebra n s ≃ₐ[K] OverlapAlgebra n s) (ha hb) :
    affineInclusion n s hs ≫ (glueDeckIso n s hs a b o ha hb).hom =
      (specIso a).hom ≫ affineInclusion n s hs := by
  change pushout.inl _ _ ≫ pushout.map (toAffine n s) (toInfinity n s hs)
    (toAffine n s) (toInfinity n s hs) (specIso a).hom (specIso b).hom (specIso o).hom
    (specIso_compatible (affineToOverlapAlg n s) a o ha)
    (specIso_compatible (infinityToOverlapAlg n s hs) b o hb) = _
  rw [pushout.map, pushout.inl_desc]
  rfl

@[simp] theorem glueDeckIso_infinity (n : ℕ) (s : K) (hs : s ≠ 0)
    (a : QuadraticLocalCurveAlgebra n s ≃ₐ[K] QuadraticLocalCurveAlgebra n s)
    (b : CoordinateAlgebra n s ≃ₐ[K] CoordinateAlgebra n s)
    (o : OverlapAlgebra n s ≃ₐ[K] OverlapAlgebra n s) (ha hb) :
    infinityInclusion n s hs ≫ (glueDeckIso n s hs a b o ha hb).hom =
      (specIso b).hom ≫ infinityInclusion n s hs := by
  change pushout.inr _ _ ≫ pushout.map (toAffine n s) (toInfinity n s hs)
    (toAffine n s) (toInfinity n s hs) (specIso a).hom (specIso b).hom (specIso o).hom
    (specIso_compatible (affineToOverlapAlg n s) a o ha)
    (specIso_compatible (infinityToOverlapAlg n s hs) b o hb) = _
  rw [pushout.map, pushout.inr_desc]
  rfl

def globalCubicIso (n : ℕ) (s : K) (hs : s ≠ 0) (c : ZMod 3) :
    gluedCurve n s hs ≅ gluedCurve n s hs :=
  glueDeckIso n s hs (quadraticLocalCurveCubicAction n s (Multiplicative.ofAdd c))
    (infinityCubicEquiv n s c) (overlapCubicEquiv n s hs c)
    (overlapCubicEquiv_affine n s hs c)
    (AlgHom.ext (fun z => overlapCubicEquiv_infinity n s hs c z))

def globalReflectionIso (n : ℕ) (s : K) (hs : s ≠ 0) :
    gluedCurve n s hs ≅ gluedCurve n s hs :=
  glueDeckIso n s hs (quadraticLocalCurveReflection n s) (infinityReflection n s hs)
    (overlapReflection n s hs) (overlapReflection_affine n s hs)
    (AlgHom.ext (fun z => overlapReflection_infinity n s hs z))

@[simp] theorem globalCubicIso_affine (n : ℕ) (s : K) (hs : s ≠ 0) (c : ZMod 3) :
    affineInclusion n s hs ≫ (globalCubicIso n s hs c).hom =
      (specIso (quadraticLocalCurveCubicAction n s (Multiplicative.ofAdd c))).hom ≫
        affineInclusion n s hs := glueDeckIso_affine _ _ _ _ _ _ _ _

@[simp] theorem globalCubicIso_infinity (n : ℕ) (s : K) (hs : s ≠ 0) (c : ZMod 3) :
    infinityInclusion n s hs ≫ (globalCubicIso n s hs c).hom =
      (specIso (infinityCubicEquiv n s c)).hom ≫ infinityInclusion n s hs :=
  glueDeckIso_infinity _ _ _ _ _ _ _ _

@[simp] theorem globalReflectionIso_affine (n : ℕ) (s : K) (hs : s ≠ 0) :
    affineInclusion n s hs ≫ (globalReflectionIso n s hs).hom =
      (specIso (quadraticLocalCurveReflection n s)).hom ≫ affineInclusion n s hs :=
  glueDeckIso_affine _ _ _ _ _ _ _ _

@[simp] theorem globalReflectionIso_infinity (n : ℕ) (s : K) (hs : s ≠ 0) :
    infinityInclusion n s hs ≫ (globalReflectionIso n s hs).hom =
      (specIso (infinityReflection n s hs)).hom ≫ infinityInclusion n s hs :=
  glueDeckIso_infinity _ _ _ _ _ _ _ _

theorem specIso_hom_mul {A : Type} [CommRing A] [Algebra K A]
    (a b : A ≃ₐ[K] A) :
    (specIso a).hom ≫ (specIso b).hom = (specIso (a*b)).hom := by
  change Spec.map (CommRingCat.ofHom a.toRingHom) ≫
    Spec.map (CommRingCat.ofHom b.toRingHom) = _
  rw [← Spec.map_comp]
  rfl

@[simp] theorem specIso_one {A : Type} [CommRing A] [Algebra K A] :
    (specIso (1 : A ≃ₐ[K] A)).hom = 𝟙 _ := by
  change Spec.map (𝟙 (CommRingCat.of A)) = _
  simp

theorem infinityCubicEquiv_mul (n : ℕ) (s : K) (c d : ZMod 3) :
    infinityCubicEquiv n s c * infinityCubicEquiv n s d = infinityCubicEquiv n s (c+d) := by
  apply AlgEquiv.coe_toAlgHom_injective
  exact infinityCubicHom_add n s c d

theorem globalCubicIso_add (n : ℕ) (s : K) (hs : s ≠ 0) (c d : ZMod 3) :
    (globalCubicIso n s hs c).hom ≫ (globalCubicIso n s hs d).hom =
      (globalCubicIso n s hs (c+d)).hom := by
  have ha : quadraticLocalCurveCubicAction n s (Multiplicative.ofAdd c) *
      quadraticLocalCurveCubicAction n s (Multiplicative.ofAdd d) =
        quadraticLocalCurveCubicAction n s (Multiplicative.ofAdd (c+d)) :=
    (map_mul (quadraticLocalCurveCubicAction n s) _ _).symm
  apply pushout.hom_ext
  · change affineInclusion n s hs ≫ (_ ≫ _) = affineInclusion n s hs ≫ _
    rw [← Category.assoc, globalCubicIso_affine, Category.assoc, globalCubicIso_affine,
      ← Category.assoc, specIso_hom_mul, ha, globalCubicIso_affine]
  · change infinityInclusion n s hs ≫ (_ ≫ _) = infinityInclusion n s hs ≫ _
    rw [← Category.assoc, globalCubicIso_infinity, Category.assoc, globalCubicIso_infinity,
      ← Category.assoc, specIso_hom_mul, infinityCubicEquiv_mul, globalCubicIso_infinity]

theorem globalCubicIso_zero (n : ℕ) (s : K) (hs : s ≠ 0) :
    (globalCubicIso n s hs 0).hom = 𝟙 _ := by
  apply (cancel_mono (globalCubicIso n s hs 0).hom).mp
  simpa using globalCubicIso_add n s hs 0 0

theorem specIso_overK {A : Type} [CommRing A] [Algebra K A] (a : A ≃ₐ[K] A) :
    (specIso a).hom ≫ Spec.map (CommRingCat.ofHom (algebraMap K A)) =
      Spec.map (CommRingCat.ofHom (algebraMap K A)) := by
  change Spec.map (CommRingCat.ofHom a.toRingHom) ≫
    Spec.map (CommRingCat.ofHom (algebraMap K A)) = _
  rw [← Spec.map_comp]
  exact congrArg (fun f : K →+* A => Spec.map (CommRingCat.ofHom f)) a.toAlgHom.comp_algebraMap

theorem glueDeckIso_overK (n : ℕ) (s : K) (hs : s ≠ 0)
    (a : QuadraticLocalCurveAlgebra n s ≃ₐ[K] QuadraticLocalCurveAlgebra n s)
    (b : CoordinateAlgebra n s ≃ₐ[K] CoordinateAlgebra n s)
    (o : OverlapAlgebra n s ≃ₐ[K] OverlapAlgebra n s) (ha hb) :
    (glueDeckIso n s hs a b o ha hb).hom ≫ gluedStructure n s hs = gluedStructure n s hs := by
  have hA : quadraticLocalCurveStructure n s =
      Spec.map (CommRingCat.ofHom (algebraMap K (QuadraticLocalCurveAlgebra n s))) := by
    change Spec.map (CommRingCat.ofHom (algebraMap K[X] (QuadraticLocalCurveAlgebra n s))) ≫
      Spec.map (CommRingCat.ofHom (C : K →+* K[X])) = _
    rw [← Spec.map_comp]
    rfl
  have hB : infinityStructure n s =
      Spec.map (CommRingCat.ofHom (algebraMap K (CoordinateAlgebra n s))) := by
    change Spec.map (CommRingCat.ofHom (algebraMap K[X] (CoordinateAlgebra n s))) ≫
      Spec.map (CommRingCat.ofHom (C : K →+* K[X])) = _
    rw [← Spec.map_comp]
    rfl
  apply pushout.hom_ext
  · change affineInclusion n s hs ≫ (_ ≫ _) = affineInclusion n s hs ≫ _
    rw [← Category.assoc, glueDeckIso_affine, Category.assoc, affineInclusion_structure,
      hA, specIso_overK]
  · change infinityInclusion n s hs ≫ (_ ≫ _) = infinityInclusion n s hs ≫ _
    rw [← Category.assoc, glueDeckIso_infinity, Category.assoc, infinityInclusion_structure,
      hB, specIso_overK]

theorem globalCubicIso_overK (n : ℕ) (s : K) (hs : s ≠ 0) (c : ZMod 3) :
    (globalCubicIso n s hs c).hom ≫ gluedStructure n s hs = gluedStructure n s hs :=
  glueDeckIso_overK _ _ _ _ _ _ _ _

theorem globalReflectionIso_overK (n : ℕ) (s : K) (hs : s ≠ 0) :
    (globalReflectionIso n s hs).hom ≫ gluedStructure n s hs = gluedStructure n s hs :=
  glueDeckIso_overK _ _ _ _ _ _ _ _

theorem globalReflectionIso_square (n : ℕ) (s : K) (hs : s ≠ 0) :
    (globalReflectionIso n s hs).hom ≫ (globalReflectionIso n s hs).hom = 𝟙 _ := by
  apply pushout.hom_ext
  · change affineInclusion n s hs ≫ (_ ≫ _) = affineInclusion n s hs ≫ 𝟙 _
    rw [← Category.assoc, globalReflectionIso_affine, Category.assoc, globalReflectionIso_affine,
      ← Category.assoc, specIso_hom_mul, quadraticLocalCurveReflection_mul_self, specIso_one]
    simp
  · change infinityInclusion n s hs ≫ (_ ≫ _) = infinityInclusion n s hs ≫ 𝟙 _
    rw [← Category.assoc, globalReflectionIso_infinity, Category.assoc, globalReflectionIso_infinity,
      ← Category.assoc, specIso_hom_mul, infinityReflection_square, specIso_one]
    simp

theorem globalCubicIso_reflection_commute (n : ℕ) (s : K) (hs : s ≠ 0) (c : ZMod 3) :
    (globalCubicIso n s hs c).hom ≫ (globalReflectionIso n s hs).hom =
      (globalReflectionIso n s hs).hom ≫ (globalCubicIso n s hs c).hom := by
  apply pushout.hom_ext
  · change affineInclusion n s hs ≫ (_ ≫ _) = affineInclusion n s hs ≫ (_ ≫ _)
    calc
      _ = (specIso (quadraticLocalCurveCubicAction n s (Multiplicative.ofAdd c) *
          quadraticLocalCurveReflection n s)).hom ≫ affineInclusion n s hs := by
        rw [← Category.assoc, globalCubicIso_affine, Category.assoc, globalReflectionIso_affine,
          ← Category.assoc, specIso_hom_mul]
      _ = (specIso (quadraticLocalCurveReflection n s *
          quadraticLocalCurveCubicAction n s (Multiplicative.ofAdd c))).hom ≫ affineInclusion n s hs := by
        rw [(quadraticLocalCurveReflection_commutes n s (Multiplicative.ofAdd c)).eq]
      _ = _ := by
        rw [← Category.assoc, globalReflectionIso_affine, Category.assoc, globalCubicIso_affine,
          ← Category.assoc, specIso_hom_mul]
  · change infinityInclusion n s hs ≫ (_ ≫ _) = infinityInclusion n s hs ≫ (_ ≫ _)
    calc
      _ = (specIso (infinityCubicEquiv n s c * infinityReflection n s hs)).hom ≫
          infinityInclusion n s hs := by
        rw [← Category.assoc, globalCubicIso_infinity, Category.assoc, globalReflectionIso_infinity,
          ← Category.assoc, specIso_hom_mul]
      _ = (specIso (infinityReflection n s hs * infinityCubicEquiv n s c)).hom ≫
          infinityInclusion n s hs := by
        rw [(infinityCubic_reflection_commute n s hs c).eq]
      _ = _ := by
        rw [← Category.assoc, globalReflectionIso_infinity, Category.assoc, globalCubicIso_infinity,
          ← Category.assoc, specIso_hom_mul]

/-- The cubic deck action on the compactified curve. -/
def globalCubicAction (n : ℕ) (s : K) (hs : s ≠ 0) :
    Multiplicative (ZMod 3) →* CategoryTheory.Aut (gluedCurve n s hs) where
  toFun c := globalCubicIso n s hs c.toAdd
  map_one' := by
    apply CategoryTheory.Aut.ext
    exact globalCubicIso_zero n s hs
  map_mul' c d := by
    apply CategoryTheory.Aut.ext
    change (globalCubicIso n s hs (c.toAdd+d.toAdd)).hom =
      (globalCubicIso n s hs d.toAdd).hom ≫ (globalCubicIso n s hs c.toAdd).hom
    rw [globalCubicIso_add, add_comm]

def globalReflectionAut (n : ℕ) (s : K) (hs : s ≠ 0) : CategoryTheory.Aut (gluedCurve n s hs) :=
  globalReflectionIso n s hs

theorem globalReflectionIso_mul_self (n : ℕ) (s : K) (hs : s ≠ 0) :
    globalReflectionAut n s hs * globalReflectionAut n s hs = 1 := by
  apply CategoryTheory.Aut.ext
  exact globalReflectionIso_square n s hs

/-- The quadratic sign action on the compactified curve. -/
def globalSignAction (n : ℕ) (s : K) (hs : s ≠ 0) :
    ℤˣ →* CategoryTheory.Aut (gluedCurve n s hs) where
  toFun d := if d = 1 then 1 else globalReflectionAut n s hs
  map_one' := by simp
  map_mul' d e := by
    rcases Int.units_eq_one_or d with rfl | rfl <;>
      rcases Int.units_eq_one_or e with rfl | rfl <;>
      simp [globalReflectionIso_mul_self]

/-- The commuting affine C₃ × C₂ actions extend to global automorphisms of the
constructed smooth proper curve. -/
def globalProductAction (n : ℕ) (s : K) (hs : s ≠ 0) :
    Multiplicative (ZMod 3) × ℤˣ →* CategoryTheory.Aut (gluedCurve n s hs) :=
  (globalCubicAction n s hs).noncommCoprod (globalSignAction n s hs)
    (fun c d => by
      by_cases hd : d = 1
      · simp [globalSignAction, hd]
      · change Commute (globalCubicAction n s hs c)
          (if d = 1 then 1 else globalReflectionAut n s hs)
        rw [if_neg hd]
        change _ * _ = _ * _
        apply CategoryTheory.Aut.ext
        exact (globalCubicIso_reflection_commute n s hs c.toAdd).symm)

/-- The quadratic fixed-point criterion persists after embedding the infinity
chart into the proper curve. -/
theorem globalReflection_infinity_fixed_iff (n : ℕ) (s : K) (hs : s ≠ 0)
    {B : Type} [CommRing B] [Algebra K B] (f : CoordinateAlgebra n s →ₐ[K] B) :
    (Spec.map (CommRingCat.ofHom f.toRingHom) ≫ infinityInclusion n s hs) ≫
        (globalReflectionIso n s hs).hom =
      Spec.map (CommRingCat.ofHom f.toRingHom) ≫ infinityInclusion n s hs ↔
        f (infinityU n s) = 0 ∧ f (infinityV n s) = 0 := by
  letI := (chartInclusions_open n s hs).2
  rw [Category.assoc, globalReflectionIso_infinity, ← Category.assoc, cancel_mono]
  change Spec.map (CommRingCat.ofHom f.toRingHom) ≫
      Spec.map (CommRingCat.ofHom (infinityReflection n s hs).toRingHom) =
        Spec.map (CommRingCat.ofHom f.toRingHom) ↔ _
  rw [← Spec.map_comp, ← infinityReflection_fixed_iff n s hs f]
  constructor
  · intro he
    apply AlgHom.coe_ringHom_injective
    exact congrArg (fun g => g.hom) (Spec.map_injective he)
  · intro he
    exact congrArg (fun g : CoordinateAlgebra n s →ₐ[K] B =>
      Spec.map (CommRingCat.ofHom g.toRingHom)) he

/-- The affine fixed locus in the proper curve is still X=0. -/
theorem globalReflection_affine_fixed_iff (n : ℕ) (s : K) (hs : s ≠ 0)
    {B : Type} [CommRing B] [Algebra K B] (f : QuadraticLocalCurveAlgebra n s →ₐ[K] B) :
    (Spec.map (CommRingCat.ofHom f.toRingHom) ≫ affineInclusion n s hs) ≫
        (globalReflectionIso n s hs).hom =
      Spec.map (CommRingCat.ofHom f.toRingHom) ≫ affineInclusion n s hs ↔
        f (quadraticLocalCurveX n s) = 0 := by
  letI := (chartInclusions_open n s hs).1
  rw [Category.assoc, globalReflectionIso_affine, ← Category.assoc, cancel_mono]
  change Spec.map (CommRingCat.ofHom f.toRingHom) ≫
      Spec.map (CommRingCat.ofHom (quadraticLocalCurveReflection n s).toRingHom) =
        Spec.map (CommRingCat.ofHom f.toRingHom) ↔ _
  rw [← Spec.map_comp, ← quadraticLocalCurveReflection_fixed_iff n s f]
  constructor
  · intro he
    apply AlgHom.coe_ringHom_injective
    exact congrArg (fun g => g.hom) (Spec.map_injective he)
  · intro he
    exact congrArg (fun g : QuadraticLocalCurveAlgebra n s →ₐ[K] B =>
      Spec.map (CommRingCat.ofHom g.toRingHom)) he

/-- The reduced K-point at infinity, constructed from its equation. -/
def infinityOrigin (n : ℕ) (s : K) : CoordinateAlgebra n s →ₐ[K] K :=
  AdjoinRoot.liftAlgHom (equation n s) (Polynomial.aeval (0 : K)) 0 (by
    change (X^3 - (C (X^(2*scaleExponent n))*X +
      C (X*(quadraticLocalCubicPhase n s).reverse))).eval₂
        (Polynomial.evalRingHom (0 : K)) (0 : K) = 0
    simp)

@[simp] theorem infinityOrigin_U (n : ℕ) (s : K) : infinityOrigin n s (infinityU n s) = 0 := by
  change infinityOrigin n s (AdjoinRoot.of (equation n s) X) = 0
  rw [infinityOrigin, AdjoinRoot.liftAlgHom_of]
  simp

@[simp] theorem infinityOrigin_V (n : ℕ) (s : K) : infinityOrigin n s (infinityV n s) = 0 :=
  AdjoinRoot.liftAlgHom_root _ _ _ _

/-- Even on nonreduced test algebras the reflection's infinity fixed-point
functor is represented by the single reduced origin. -/
theorem infinityReflection_fixed_origin (n : ℕ) (s : K) (hs : s ≠ 0)
    {B : Type*} [CommRing B] [Algebra K B] (f : CoordinateAlgebra n s →ₐ[K] B) :
    f.comp (infinityReflection n s hs).toAlgHom = f ↔
      f = (Algebra.ofId K B).comp (infinityOrigin n s) := by
  rw [infinityReflection_fixed_iff]
  constructor
  · rintro ⟨hu, hv⟩
    apply infinity_hom_ext n s <;> simp [hu, hv]
  · rintro rfl
    simp

end Ree.InfinityChart
