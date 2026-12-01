/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import Ree.RationalLocalGlobalMap
public import Ree.RationalCurveBorelAction

@[expose] public noncomputable section

namespace Ree.RationalEquationField

open CategoryTheory AlgebraicGeometry TopologicalSpace

theorem equationGenericPoint_equivariant (n : ℕ)
    (τ : embeddedField n ≃ₐ[Base n] embeddedField n) :
    equationGenericPoint n ≫ (curveGaloisAutomorphism n τ).hom =
      Spec.map (CommRingCat.ofHom τ.toRingEquiv.toRingHom) ≫ equationGenericPoint n := by
  let d := CommRingCat.ofHom (equationFunctionFieldEquiv n).toRingHom
  let a := CommRingCat.ofHom (genericGaloisAutomorphism n τ).toRingHom
  let t := CommRingCat.ofHom τ.toRingEquiv.toRingHom
  let η := (gluedScheme n).fromSpecStalk (genericPoint (gluedScheme n))
  have he : a ≫ d = d ≫ t := by
    apply CommRingCat.hom_ext
    apply RingHom.ext
    intro x
    change equationFunctionFieldEquiv n ((equationFunctionFieldEquiv n).symm
      (τ (equationFunctionFieldEquiv n x))) = τ (equationFunctionFieldEquiv n x)
    exact (equationFunctionFieldEquiv n).apply_symm_apply _
  have hs : Spec.map d ≫ Spec.map a = Spec.map t ≫ Spec.map d :=
    (Spec.map_comp a d).symm.trans ((congrArg Spec.map he).trans (Spec.map_comp d t))
  calc
    (Spec.map d ≫ η) ≫ (curveGaloisAutomorphism n τ).hom =
        Spec.map d ≫ (η ≫ (curveGaloisAutomorphism n τ).hom) := Category.assoc _ _ _
    _ = Spec.map d ≫ (Spec.map a ≫ η) :=
      congrArg (fun f => Spec.map d ≫ f) (curveGaloisAutomorphism_generic n τ)
    _ = (Spec.map d ≫ Spec.map a) ≫ η := (Category.assoc _ _ _).symm
    _ = (Spec.map t ≫ Spec.map d) ≫ η := congrArg (fun f => f ≫ η) hs
    _ = Spec.map t ≫ (Spec.map d ≫ η) := Category.assoc _ _ _

theorem localSchemeAutomorphism_generic (n : ℕ)
    (τ : embeddedField n ≃ₐ[Base n] embeddedField n) :
    genericPointMap n ≫ (localSchemeAutomorphism n τ).hom =
      Spec.map (CommRingCat.ofHom τ.toRingEquiv.toRingHom) ≫ genericPointMap n := by
  change Spec.map _ ≫ Spec.map _ = Spec.map _ ≫ Spec.map _
  rw [← Spec.map_comp, ← Spec.map_comp]
  congr 1

/-- The global extension restricts to the already constructed local scheme action. -/
theorem curveGaloisAutomorphism_local (n : ℕ)
    (τ : embeddedField n ≃ₐ[Base n] embeddedField n) :
    localToGlued n ≫ (curveGaloisAutomorphism n τ).hom =
      (localSchemeAutomorphism n τ).hom ≫ localToGlued n := by
  apply Ladic.hom_eq_of_injective_specMap
    (R := .of (valuationRing n)) (S := .of (embeddedField n))
    (CommRingCat.ofHom (algebraMap (valuationRing n) (embeddedField n)))
    (IsFractionRing.injective (valuationRing n) (embeddedField n))
  let t := Spec.map (CommRingCat.ofHom τ.toRingEquiv.toRingHom)
  calc
    genericPointMap n ≫ (localToGlued n ≫ (curveGaloisAutomorphism n τ).hom) =
        (genericPointMap n ≫ localToGlued n) ≫ (curveGaloisAutomorphism n τ).hom :=
      (Category.assoc _ _ _).symm
    _ = equationGenericPoint n ≫ (curveGaloisAutomorphism n τ).hom :=
      congrArg (fun f => f ≫ (curveGaloisAutomorphism n τ).hom) (localToGlued_generic n)
    _ = t ≫ equationGenericPoint n := equationGenericPoint_equivariant n τ
    _ = t ≫ (genericPointMap n ≫ localToGlued n) :=
      congrArg (fun f => t ≫ f) (localToGlued_generic n).symm
    _ = (t ≫ genericPointMap n) ≫ localToGlued n := (Category.assoc _ _ _).symm
    _ = (genericPointMap n ≫ (localSchemeAutomorphism n τ).hom) ≫ localToGlued n :=
      congrArg (fun f => f ≫ localToGlued n) (localSchemeAutomorphism_generic n τ).symm
    _ = genericPointMap n ≫ ((localSchemeAutomorphism n τ).hom ≫ localToGlued n) :=
      Category.assoc _ _ _

theorem curveGaloisAutomorphism_fixes_markedGeometricPoint (n : ℕ)
    (τ : embeddedField n ≃ₐ[Base n] embeddedField n) :
    markedGeometricPoint n ≫ (curveGaloisAutomorphism n τ).hom = markedGeometricPoint n := by
  change (geometricClosedPoint n ≫ localToGlued n) ≫ (curveGaloisAutomorphism n τ).hom =
    geometricClosedPoint n ≫ localToGlued n
  calc
    (geometricClosedPoint n ≫ localToGlued n) ≫ (curveGaloisAutomorphism n τ).hom =
        geometricClosedPoint n ≫ (localToGlued n ≫ (curveGaloisAutomorphism n τ).hom) :=
      Category.assoc _ _ _
    _ = geometricClosedPoint n ≫ ((localSchemeAutomorphism n τ).hom ≫ localToGlued n) :=
      congrArg (fun f => geometricClosedPoint n ≫ f) (curveGaloisAutomorphism_local n τ)
    _ = (geometricClosedPoint n ≫ (localSchemeAutomorphism n τ).hom) ≫ localToGlued n :=
      (Category.assoc _ _ _).symm
    _ = geometricClosedPoint n ≫ localToGlued n :=
      congrArg (fun f => f ≫ localToGlued n) (localSchemeAutomorphism_fixes_closedPoint n τ)

theorem borelCurveAction_fixes_markedGeometricPoint (n : ℕ) (g : CoordinateBorelGroup n) :
    markedGeometricPoint n ≫ (borelCurveAction n g).hom = markedGeometricPoint n :=
  curveGaloisAutomorphism_fixes_markedGeometricPoint n ((borelGaloisEquiv n g)⁻¹)

theorem borelCurveAction_fixes_markedPoint (n : ℕ) (g : CoordinateBorelGroup n) :
    (borelCurveAction n g).hom (markedPoint n) = markedPoint n := by
  let x : constantsScheme n := IsLocalRing.closedPoint (LaurentTower.Constants n)
  have he := congrArg (fun f : constantsScheme n ⟶ gluedScheme n => f x)
    (borelCurveAction_fixes_markedGeometricPoint n g)
  change (borelCurveAction n g).hom (markedGeometricPoint n x) = markedGeometricPoint n x at he
  simpa only [markedGeometricPoint_value] using he

end Ree.RationalEquationField
