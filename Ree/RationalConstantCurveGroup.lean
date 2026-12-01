/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import Ree.RationalCurveInvolution
public import Ladic.ContravariantAutomorphisms

@[expose] public noncomputable section

namespace Ree.RationalEquationField

open CategoryTheory AlgebraicGeometry TopologicalSpace

theorem curveConstantAutomorphism_one (n : ℕ) :
    (curveConstantAutomorphism n 1).hom = 𝟙 (gluedScheme n) := by
  apply Ladic.hom_eq_of_iso_generic_eq (equationGenericIso n)
  change equationGenericPoint n ≫ (curveConstantAutomorphism n 1).hom =
    equationGenericPoint n ≫ 𝟙 (gluedScheme n)
  rw [curveConstantAutomorphism_generic]
  have he : CommRingCat.ofHom
      ((1 : embeddedField n ≃ₐ[LaurentTower.Constants n] embeddedField n).toRingEquiv.toRingHom) =
      𝟙 (CommRingCat.of (embeddedField n)) := by
    apply CommRingCat.hom_ext
    apply RingHom.ext
    intro x
    rfl
  rw [he, Spec.map_id, Category.id_comp, Category.comp_id]

theorem curveConstantAutomorphism_mul (n : ℕ)
    (τ σ : embeddedField n ≃ₐ[LaurentTower.Constants n] embeddedField n) :
    (curveConstantAutomorphism n (τ * σ)).hom =
      (curveConstantAutomorphism n τ).hom ≫ (curveConstantAutomorphism n σ).hom := by
  have he : CommRingCat.ofHom (τ * σ).toRingEquiv.toRingHom =
      CommRingCat.ofHom σ.toRingEquiv.toRingHom ≫ CommRingCat.ofHom τ.toRingEquiv.toRingHom := by
    apply CommRingCat.hom_ext
    apply RingHom.ext
    intro x
    rfl
  let s (e : embeddedField n ≃ₐ[LaurentTower.Constants n] embeddedField n) :=
    Spec.map (CommRingCat.ofHom e.toRingEquiv.toRingHom)
  have hm : s (τ * σ) = s τ ≫ s σ :=
    (congrArg Spec.map he).trans (Spec.map_comp _ _)
  apply Ladic.hom_eq_of_iso_generic_eq (equationGenericIso n)
  change equationGenericPoint n ≫ (curveConstantAutomorphism n (τ * σ)).hom = _
  calc
    _ = s (τ * σ) ≫ equationGenericPoint n := curveConstantAutomorphism_generic n (τ * σ)
    _ = (s τ ≫ s σ) ≫ equationGenericPoint n := congrArg (fun t => t ≫ equationGenericPoint n) hm
    _ = s τ ≫ (s σ ≫ equationGenericPoint n) := Category.assoc _ _ _
    _ = s τ ≫ (equationGenericPoint n ≫ (curveConstantAutomorphism n σ).hom) :=
      congrArg (fun t => s τ ≫ t) (curveConstantAutomorphism_generic n σ).symm
    _ = (s τ ≫ equationGenericPoint n) ≫ (curveConstantAutomorphism n σ).hom :=
      (Category.assoc _ _ _).symm
    _ = (equationGenericPoint n ≫ (curveConstantAutomorphism n τ).hom) ≫
        (curveConstantAutomorphism n σ).hom :=
      congrArg (fun t => t ≫ (curveConstantAutomorphism n σ).hom)
        (curveConstantAutomorphism_generic n τ).symm
    _ = _ := Category.assoc _ _ _

theorem curveConstantAutomorphism_injective (n : ℕ) :
    Function.Injective (curveConstantAutomorphism n) := by
  haveI : Mono (equationGenericPoint n) := by
    change Mono ((equationGenericIso n).hom ≫
      (gluedScheme n).fromSpecStalk (genericPoint (gluedScheme n)))
    infer_instance
  intro τ σ he
  have hs := congrArg (fun E : gluedScheme n ≅ gluedScheme n =>
    equationGenericPoint n ≫ E.hom) he
  rw [curveConstantAutomorphism_generic, curveConstantAutomorphism_generic] at hs
  have hm := (cancel_mono (equationGenericPoint n)).mp hs
  have hr := congrArg Quiver.Hom.unop (Scheme.Spec.map_injective hm)
  apply AlgEquiv.ext
  intro x
  exact congrArg (fun f : CommRingCat.of (embeddedField n) ⟶ CommRingCat.of (embeddedField n) =>
    f x) hr

def constantCurveHom (n : ℕ) :
    (embeddedField n ≃ₐ[LaurentTower.Constants n] embeddedField n) →* Aut (gluedScheme n) :=
  Ladic.contravariantAutHom (curveConstantAutomorphism n)
    (curveConstantAutomorphism_one n) (curveConstantAutomorphism_mul n)

theorem constantCurveHom_injective (n : ℕ) : Function.Injective (constantCurveHom n) :=
  Ladic.contravariantAutHom_injective (curveConstantAutomorphism n)
    (curveConstantAutomorphism_one n) (curveConstantAutomorphism_mul n)
    (curveConstantAutomorphism_injective n)

end Ree.RationalEquationField
