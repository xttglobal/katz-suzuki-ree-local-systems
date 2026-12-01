/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Mathlib.AlgebraicGeometry.Normalization
import Mathlib.CategoryTheory.Endomorphism

/-! The universal property of relative normalization extends source maps
and source automorphisms. -/
noncomputable section
namespace Ladic
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry
set_option autoImplicit false
universe u v

def relativeNormalizationMap {X X' Y : Scheme.{u}}
    (f' : X' ⟶ Y) (f : X ⟶ Y) [QuasiCompact f'] [QuasiSeparated f']
    [QuasiCompact f] [QuasiSeparated f] (h : X' ⟶ X) (hh : h ≫ f = f') :
    f'.normalization ⟶ f.normalization :=
  f'.normalizationDesc (h ≫ f.toNormalization) f.fromNormalization
    (by rw [Category.assoc, f.toNormalization_fromNormalization, hh])

@[reassoc (attr := simp)]
theorem relativeNormalizationMap_generic {X X' Y : Scheme.{u}}
    (f' : X' ⟶ Y) (f : X ⟶ Y) [QuasiCompact f'] [QuasiSeparated f']
    [QuasiCompact f] [QuasiSeparated f] (h : X' ⟶ X) (hh : h ≫ f = f') :
    f'.toNormalization ≫ relativeNormalizationMap f' f h hh = h ≫ f.toNormalization :=
  f'.toNormalization_normalizationDesc _ _ _

@[reassoc (attr := simp)]
theorem relativeNormalizationMap_projection {X X' Y : Scheme.{u}}
    (f' : X' ⟶ Y) (f : X ⟶ Y) [QuasiCompact f'] [QuasiSeparated f']
    [QuasiCompact f] [QuasiSeparated f] (h : X' ⟶ X) (hh : h ≫ f = f') :
    relativeNormalizationMap f' f h hh ≫ f.fromNormalization = f'.fromNormalization :=
  f'.normalizationDesc_comp _ _ _

theorem relativeNormalizationMap_id {X Y : Scheme.{u}} (f : X ⟶ Y)
    [QuasiCompact f] [QuasiSeparated f] :
    relativeNormalizationMap f f (𝟙 X) (by simp) = 𝟙 f.normalization := by
  apply Scheme.Hom.normalization.hom_ext f _ _ f.fromNormalization
  · simp
  · simp
  · simp

theorem relativeNormalizationMap_comp {X X' X'' Y : Scheme.{u}}
    (f'' : X'' ⟶ Y) (f' : X' ⟶ Y) (f : X ⟶ Y)
    [QuasiCompact f''] [QuasiSeparated f''] [QuasiCompact f'] [QuasiSeparated f']
    [QuasiCompact f] [QuasiSeparated f]
    (h' : X'' ⟶ X') (h : X' ⟶ X) (hh' : h' ≫ f' = f'') (hh : h ≫ f = f') :
    relativeNormalizationMap f'' f' h' hh' ≫ relativeNormalizationMap f' f h hh =
      relativeNormalizationMap f'' f (h' ≫ h) (by rw [Category.assoc, hh, hh']) := by
  apply Scheme.Hom.normalization.hom_ext f'' _ _ f.fromNormalization
  · rw [← Category.assoc, relativeNormalizationMap_generic,
      Category.assoc, relativeNormalizationMap_generic]
    simpa only [Category.assoc] using (relativeNormalizationMap_generic f'' f (h' ≫ h)
      (by rw [Category.assoc, hh, hh'])).symm
  · simp
  · simp

def relativeNormalizationSourceIso {X X' Y : Scheme.{u}}
    (f' : X' ⟶ Y) (f : X ⟶ Y) [QuasiCompact f'] [QuasiSeparated f']
    [QuasiCompact f] [QuasiSeparated f] (e : X' ≅ X) (he : e.hom ≫ f = f') :
    f'.normalization ≅ f.normalization where
  hom := relativeNormalizationMap f' f e.hom he
  inv := relativeNormalizationMap f f' e.inv (by rw [← he]; simp)
  hom_inv_id := by
    rw [relativeNormalizationMap_comp]
    simpa only [e.hom_inv_id] using relativeNormalizationMap_id f'
  inv_hom_id := by
    rw [relativeNormalizationMap_comp]
    simpa only [e.inv_hom_id] using relativeNormalizationMap_id f

def relativeNormalizationAction {G : Type v} [Group G] {X Y : Scheme.{u}}
    (f : X ⟶ Y) [QuasiCompact f] [QuasiSeparated f] (ρ : G →* Aut X)
    (hρ : ∀ g, (ρ g).hom ≫ f = f) : G →* Aut f.normalization where
  toFun g := relativeNormalizationSourceIso f f (ρ g) (hρ g)
  map_one' := by
    apply Aut.ext
    change relativeNormalizationMap f f (ρ 1).hom (hρ 1) = 𝟙 _
    have h₁ : (ρ 1).hom = 𝟙 X := by
      calc
        (ρ 1).hom = (1 : Aut X).hom := congrArg Iso.hom (map_one ρ)
        _ = 𝟙 X := rfl
    simpa only [h₁] using relativeNormalizationMap_id f
  map_mul' g h := by
    apply Aut.ext
    change relativeNormalizationMap f f (ρ (g * h)).hom (hρ (g * h)) =
      relativeNormalizationMap f f (ρ h).hom (hρ h) ≫ relativeNormalizationMap f f (ρ g).hom (hρ g)
    have hm : (ρ (g * h)).hom = (ρ h).hom ≫ (ρ g).hom := by
      exact congrArg Iso.hom (map_mul ρ g h)
    simpa only [hm] using
      (relativeNormalizationMap_comp f f f (ρ h).hom (ρ g).hom (hρ h) (hρ g)).symm

@[reassoc]
theorem relativeNormalizationAction_generic {G : Type v} [Group G] {X Y : Scheme.{u}}
    (f : X ⟶ Y) [QuasiCompact f] [QuasiSeparated f] (ρ : G →* Aut X)
    (hρ : ∀ g, (ρ g).hom ≫ f = f) (g : G) :
    f.toNormalization ≫ (relativeNormalizationAction f ρ hρ g).hom =
      (ρ g).hom ≫ f.toNormalization := relativeNormalizationMap_generic f f (ρ g).hom (hρ g)

@[reassoc]
theorem relativeNormalizationAction_projection {G : Type v} [Group G] {X Y : Scheme.{u}}
    (f : X ⟶ Y) [QuasiCompact f] [QuasiSeparated f] (ρ : G →* Aut X)
    (hρ : ∀ g, (ρ g).hom ≫ f = f) (g : G) :
    (relativeNormalizationAction f ρ hρ g).hom ≫ f.fromNormalization =
      f.fromNormalization := relativeNormalizationMap_projection f f (ρ g).hom (hρ g)

end Ladic
