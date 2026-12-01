/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Mathlib.AlgebraicGeometry.Modules.Tilde
public import Mathlib.RingTheory.Localization.Module

/-!
# Restriction of the tilde sheaf to a principal affine open

Restriction along `Spec R[1/f] → Spec R` has global sections equal to the
localized module. The tilde adjunction upgrades this identification to an
isomorphism of structural module sheaves, since open restriction preserves
quasicoherence.
-/

@[expose] public noncomputable section

universe u
namespace Ladic

open AlgebraicGeometry CategoryTheory Opposite

set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true

variable {R : CommRingCat.{u}} (M : ModuleCat.{u} R) (f : R)

/-- The global sections of the principal-open restriction of `M^~` are
the localized module, as modules over the localized ring. -/
def tildeRestrictAwaySectionsIso :
    ModuleCat.of (Localization.Away f) (LocalizedModule.Away f M) ≅
      (moduleSpecΓFunctor (R := CommRingCat.of (Localization.Away f))).obj
        ((tilde M).restrict
          (Spec.map (CommRingCat.ofHom (algebraMap R (Localization.Away f))))) := by
  let S := Localization.Away f
  let a : R ⟶ CommRingCat.of S := CommRingCat.ofHom (algebraMap R S)
  let ψ : Spec (CommRingCat.of S) ⟶ Spec R := Spec.map a
  let N : (Spec (CommRingCat.of S)).Modules := (tilde M).restrict ψ
  let G : ModuleCat.{u} S := (moduleSpecΓFunctor (R := CommRingCat.of S)).obj N
  let P : ModuleCat.{u} R := (ModuleCat.restrictScalars (algebraMap R S)).obj G
  letI : Module S P := inferInstanceAs (Module S G)
  letI : IsScalarTower R S P :=
    IsScalarTower.of_algebraMap_smul fun _ _ => rfl
  have h : PrimeSpectrum.basicOpen f = ψ ''ᵁ (⊤ : (Spec (.of S)).Opens) := by
    simp [ψ, a, S]
  let i : Γ(N, ⊤) ≅ Γ(tilde M, PrimeSpectrum.basicOpen f) :=
    (tilde M).restrictAppIso ψ ⊤ ≪≫
      (tilde M).presheaf.mapIso (eqToIso h).op
  have hi (r : R) (x : G) : i.hom ((a.hom r : S) • x) = r • i.hom x := by
    change (tilde M).presheaf.map _
        (((tilde M).restrictAppIso ψ ⊤).hom ((a.hom r : S) • x)) =
      r • (tilde M).presheaf.map _ (((tilde M).restrictAppIso ψ ⊤).hom x)
    rw [Scheme.Modules.restrictAppIso_smul_Spec,
      Scheme.Modules.map_smul_Spec]
  let e : P ≃ₗ[R] Γ(tilde M, PrimeSpectrum.basicOpen f) :=
    { toAddEquiv := i.addCommGroupIsoToAddEquiv
      map_smul' r x := hi r x }
  let eR : LocalizedModule.Away f M ≃ₗ[R] P :=
    (IsLocalizedModule.iso (Submonoid.powers f)
      (tilde.toOpen M (PrimeSpectrum.basicOpen f)).hom).trans e.symm
  let eS : LocalizedModule.Away f M ≃ₗ[S] P :=
    eR.extendScalarsOfIsLocalization (Submonoid.powers f) S
  exact eS.toModuleIso

/-- Restricting the structural tilde sheaf to `Spec R[1/f]` is
isomorphic to the tilde sheaf of the localized module. -/
def tildeRestrictAwayIso :
    (tilde M).restrict
        (Spec.map (CommRingCat.ofHom (algebraMap R (Localization.Away f)))) ≅
      tilde (ModuleCat.of (Localization.Away f) (LocalizedModule.Away f M)) := by
  let N : (Spec (CommRingCat.of (Localization.Away f))).Modules := (tilde M).restrict
    (Spec.map (CommRingCat.ofHom (algebraMap R (Localization.Away f))))
  haveI : N.IsQuasicoherent :=
    Scheme.Modules.isQuasicoherent_restrictFunctor
      (Spec.map (CommRingCat.ofHom (algebraMap R (Localization.Away f)))) (tilde M)
  haveI : IsIso (Scheme.Modules.fromTildeΓ
      (R := CommRingCat.of (Localization.Away f)) N) :=
    Scheme.Modules.isIso_fromTildeΓ_of_isQuasicoherent N
  let e : tilde
      ((moduleSpecΓFunctor (R := CommRingCat.of (Localization.Away f))).obj N) ≅ N :=
    asIso (Scheme.Modules.fromTildeΓ (R := CommRingCat.of (Localization.Away f)) N)
  exact e.symm ≪≫
    (tilde.functor (CommRingCat.of (Localization.Away f))).mapIso
      (tildeRestrictAwaySectionsIso M f).symm

end Ladic
