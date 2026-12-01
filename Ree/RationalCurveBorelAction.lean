/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import Ree.RationalCurveAutomorphism
public import Ladic.ContravariantAutomorphisms

@[expose] public noncomputable section

namespace Ree.RationalEquationField

open CategoryTheory AlgebraicGeometry TopologicalSpace

def curveGaloisAutomorphism (n : ℕ)
    (τ : embeddedField n ≃ₐ[Base n] embeddedField n) : gluedScheme n ≅ gluedScheme n :=
  (rationalGaloisAutomorphism_extends n τ).choose

theorem curveGaloisAutomorphism_generic (n : ℕ)
    (τ : embeddedField n ≃ₐ[Base n] embeddedField n) :
    (gluedScheme n).fromSpecStalk (genericPoint (gluedScheme n)) ≫
        (curveGaloisAutomorphism n τ).hom =
      Spec.map (CommRingCat.ofHom (genericGaloisAutomorphism n τ).toRingHom) ≫
        (gluedScheme n).fromSpecStalk (genericPoint (gluedScheme n)) :=
  (rationalGaloisAutomorphism_extends n τ).choose_spec.1

theorem curveGaloisAutomorphism_over (n : ℕ)
    (τ : embeddedField n ≃ₐ[Base n] embeddedField n) :
    (curveGaloisAutomorphism n τ).hom ≫ gluedCoverMap n = gluedCoverMap n :=
  (rationalGaloisAutomorphism_extends n τ).choose_spec.2

theorem curveGaloisAutomorphism_one (n : ℕ) :
    (curveGaloisAutomorphism n 1).hom = 𝟙 (gluedScheme n) := by
  apply Ladic.hom_eq_of_generic_eq
  rw [curveGaloisAutomorphism_generic]
  have he : CommRingCat.ofHom (genericGaloisAutomorphism n 1).toRingHom =
      𝟙 (gluedScheme n).functionField := by
    ext x
    change (equationFunctionFieldEquiv n).symm (equationFunctionFieldEquiv n x) = x
    exact (equationFunctionFieldEquiv n).symm_apply_apply x
  refine (congrArg
    (fun f : (gluedScheme n).functionField ⟶ (gluedScheme n).functionField =>
      Spec.map f ≫ (gluedScheme n).fromSpecStalk (genericPoint (gluedScheme n))) he).trans ?_
  exact (congrArg
    (fun t => t ≫ (gluedScheme n).fromSpecStalk (genericPoint (gluedScheme n)))
      (Spec.map_id (gluedScheme n).functionField)).trans
    ((Category.id_comp _).trans (Category.comp_id _).symm)

/-- Pullback on functions reverses composition of scheme morphisms. -/
theorem curveGaloisAutomorphism_mul (n : ℕ)
    (τ σ : embeddedField n ≃ₐ[Base n] embeddedField n) :
    (curveGaloisAutomorphism n (τ * σ)).hom =
      (curveGaloisAutomorphism n τ).hom ≫ (curveGaloisAutomorphism n σ).hom := by
  have he : CommRingCat.ofHom (genericGaloisAutomorphism n (τ * σ)).toRingHom =
      CommRingCat.ofHom (genericGaloisAutomorphism n σ).toRingHom ≫
        CommRingCat.ofHom (genericGaloisAutomorphism n τ).toRingHom := by
    ext x
    change (equationFunctionFieldEquiv n).symm (τ (σ (equationFunctionFieldEquiv n x))) =
      (equationFunctionFieldEquiv n).symm
        (τ (equationFunctionFieldEquiv n ((equationFunctionFieldEquiv n).symm
          (σ (equationFunctionFieldEquiv n x)))))
    rw [RingEquiv.apply_symm_apply]
  let η := (gluedScheme n).fromSpecStalk (genericPoint (gluedScheme n))
  let s (a : embeddedField n ≃ₐ[Base n] embeddedField n) :=
    Spec.map (CommRingCat.ofHom (genericGaloisAutomorphism n a).toRingHom)
  have hm : s (τ * σ) = s τ ≫ s σ :=
    (congrArg (fun f : (gluedScheme n).functionField ⟶ (gluedScheme n).functionField =>
      Spec.map f) he).trans (Spec.map_comp _ _)
  apply Ladic.hom_eq_of_generic_eq
  calc
    η ≫ (curveGaloisAutomorphism n (τ * σ)).hom = s (τ * σ) ≫ η :=
      curveGaloisAutomorphism_generic n (τ * σ)
    _ = (s τ ≫ s σ) ≫ η := congrArg (fun t => t ≫ η) hm
    _ = s τ ≫ (s σ ≫ η) := Category.assoc _ _ _
    _ = s τ ≫ (η ≫ (curveGaloisAutomorphism n σ).hom) :=
      congrArg (fun t => s τ ≫ t) (curveGaloisAutomorphism_generic n σ).symm
    _ = (s τ ≫ η) ≫ (curveGaloisAutomorphism n σ).hom := (Category.assoc _ _ _).symm
    _ = (η ≫ (curveGaloisAutomorphism n τ).hom) ≫ (curveGaloisAutomorphism n σ).hom :=
      congrArg (fun t => t ≫ (curveGaloisAutomorphism n σ).hom)
        (curveGaloisAutomorphism_generic n τ).symm
    _ = η ≫ ((curveGaloisAutomorphism n τ).hom ≫
        (curveGaloisAutomorphism n σ).hom) := Category.assoc _ _ _

theorem curveGaloisAutomorphism_injective (n : ℕ) :
    Function.Injective (curveGaloisAutomorphism n) := by
  intro τ σ h
  have hs := congrArg (fun E : gluedScheme n ≅ gluedScheme n =>
    (gluedScheme n).fromSpecStalk (genericPoint (gluedScheme n)) ≫ E.hom) h
  rw [curveGaloisAutomorphism_generic, curveGaloisAutomorphism_generic] at hs
  have hm := (cancel_mono
    ((gluedScheme n).fromSpecStalk (genericPoint (gluedScheme n)))).mp hs
  have hr := congrArg Quiver.Hom.unop (Scheme.Spec.map_injective hm)
  apply AlgEquiv.ext
  intro x
  have hx := congrArg
    (fun f : (gluedScheme n).functionField ⟶ (gluedScheme n).functionField =>
      equationFunctionFieldEquiv n (f ((equationFunctionFieldEquiv n).symm x))) hr
  change equationFunctionFieldEquiv n ((equationFunctionFieldEquiv n).symm
      (τ (equationFunctionFieldEquiv n ((equationFunctionFieldEquiv n).symm x)))) =
    equationFunctionFieldEquiv n ((equationFunctionFieldEquiv n).symm
      (σ (equationFunctionFieldEquiv n ((equationFunctionFieldEquiv n).symm x)))) at hx
  simpa only [RingEquiv.apply_symm_apply] using hx

/-- The inverse makes the contravariant extension a left Borel action. -/
def borelCurveAction (n : ℕ) : CoordinateBorelGroup n →* Aut (gluedScheme n) :=
  (Ladic.contravariantAutHom (curveGaloisAutomorphism n)
    (curveGaloisAutomorphism_one n) (curveGaloisAutomorphism_mul n)).comp
      (borelGaloisEquiv n).toMonoidHom

theorem borelCurveAction_faithful (n : ℕ) : Function.Injective (borelCurveAction n) :=
  (Ladic.contravariantAutHom_injective (curveGaloisAutomorphism n)
    (curveGaloisAutomorphism_one n) (curveGaloisAutomorphism_mul n)
    (curveGaloisAutomorphism_injective n)).comp (borelGaloisEquiv n).injective

theorem borelCurveAction_over_base (n : ℕ) (g : CoordinateBorelGroup n) :
    (borelCurveAction n g).hom ≫ gluedCoverMap n = gluedCoverMap n :=
  curveGaloisAutomorphism_over n ((borelGaloisEquiv n g)⁻¹)

theorem borelCurveAction_over_constants (n : ℕ) (g : CoordinateBorelGroup n) :
    (borelCurveAction n g).hom ≫ equationStructure n = equationStructure n := by
  rw [equationStructure, ← Category.assoc, borelCurveAction_over_base]

end Ree.RationalEquationField
