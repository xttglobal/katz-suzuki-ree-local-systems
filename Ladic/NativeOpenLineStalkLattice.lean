/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import Ladic.AffineLineStalkLattice
public import Ladic.NativeOpenModuleStalkIso

/-! Line stalk coordinates transport from an affine open chart to the global
module stalk and the global local ring. -/
@[expose] public noncomputable section
universe u
namespace Ladic
open CategoryTheory AlgebraicGeometry
set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true

variable {R : CommRingCat.{u}} [IsDomain R]
  {F : Type u} [Field F] [Algebra R F] [IsFractionRing R F]
  {Y : Scheme.{u}} (f : Spec R ⟶ Y) [IsOpenImmersion f]
  (M : Y.Modules) (N : (Spec R).Modules)
  (e : (Scheme.Modules.restrictFunctor f).obj M ≅ N)
  (c : N ≅ SheafOfModules.unit (Spec R).ringCatSheaf)

def nativeOpenLineStalkChartCoordinate (x : Spec R) :
    M.presheaf.stalk (f x) ≅ AddCommGrpCat.of ((Spec R).presheaf.stalk x) :=
  nativeOpenModuleStalkIso f M N e x ≪≫ nativeLineStalkCoordinate c x

def nativeOpenLineStalkCoordinate (x : Spec R) :
    M.presheaf.stalk (f x) ≅ AddCommGrpCat.of (Y.presheaf.stalk (f x)) :=
  nativeOpenLineStalkChartCoordinate f M N e c x ≪≫
    (nativeCommRingToAb.mapIso (asIso (f.stalkMap x))).symm

def nativeOpenLineStalkGenericCoordinate (τ : F ≃+* F) (δ : F) (x : Spec R)
    (ω : M.presheaf.stalk (f x)) : F :=
  affineLineStalkGenericCoordinate c τ δ x ((nativeOpenModuleStalkIso f M N e x).hom ω)

theorem nativeOpenLineStalkGenericCoordinate_injective (τ : F ≃+* F) (δ : F)
    (hδ : δ ≠ 0) (x : Spec R) :
    Function.Injective (nativeOpenLineStalkGenericCoordinate f M N e c τ δ x) := by
  intro a b h
  have h' := affineLineStalkGenericCoordinate_injective c τ δ hδ x h
  exact (ConcreteCategory.congr_hom (nativeOpenModuleStalkIso f M N e x).hom_inv_id a).symm.trans
    ((congrArg (nativeOpenModuleStalkIso f M N e x).inv h').trans
      (ConcreteCategory.congr_hom (nativeOpenModuleStalkIso f M N e x).hom_inv_id b))

theorem nativeOpenLineStalkGenericCoordinate_germ_eq (τ : F ≃+* F) (δ : F)
    (x : Spec R) (U : (Spec R).Opens) [Nonempty U] (hx : x ∈ U)
    (φ : Γ(Spec R, U) →+* F)
    (hφ : ∀ r, φ r = τ (affineOpenToFractionField R F U r))
    (ψ : Γ(N, U) → F)
    (hψ : ∀ ω, ψ ω = δ * φ (affineLineOpenCoordinate c U ω))
    (ω : Γ(M, f ''ᵁ U)) :
    nativeOpenLineStalkGenericCoordinate f M N e c τ δ x
      (M.presheaf.germ (f ''ᵁ U) (f x) (by simpa) ω) = ψ (e.hom.app U ω) := by
  dsimp only [nativeOpenLineStalkGenericCoordinate]
  rw [nativeOpenModuleStalkIso_germ]
  exact affineLineStalkGenericCoordinate_germ_eq c τ δ x U hx φ hφ ψ hψ _

theorem nativeOpenLineStalkGenericCoordinate_range (τ : F ≃+* F) (δ : F) (x : Spec R) :
    Set.range (nativeOpenLineStalkGenericCoordinate f M N e c τ δ x) =
      Set.range (fun r : (Spec R).presheaf.stalk x =>
        δ * τ (affineStalkToFractionField R F x r)) := by
  rw [← affineLineStalkGenericCoordinate_range c τ δ x]
  ext a
  constructor
  · rintro ⟨ω, rfl⟩
    exact ⟨(nativeOpenModuleStalkIso f M N e x).hom ω, rfl⟩
  · rintro ⟨ω, rfl⟩
    refine ⟨(nativeOpenModuleStalkIso f M N e x).inv ω, ?_⟩
    exact congrArg (affineLineStalkGenericCoordinate c τ δ x)
      (ConcreteCategory.congr_hom (nativeOpenModuleStalkIso f M N e x).inv_hom_id ω)

omit [IsDomain R] [Field F] [Algebra R F] [IsFractionRing R F] in
theorem nativeModuleStalk_localRingIso_of_affineOpenCover {ι : Type u}
    (g : ι → (Spec R ⟶ Y)) [∀ i, IsOpenImmersion (g i)]
    (hg : ∀ y : Y, ∃ i x, g i x = y)
    (P : Y.Modules) (Q : ι → (Spec R).Modules)
    (a : ∀ i, (Scheme.Modules.restrictFunctor (g i)).obj P ≅ Q i)
    (b : ∀ i, Q i ≅ SheafOfModules.unit (Spec R).ringCatSheaf) (y : Y) :
    Nonempty (P.presheaf.stalk y ≅ AddCommGrpCat.of (Y.presheaf.stalk y)) := by
  obtain ⟨i, x, rfl⟩ := hg y
  exact ⟨nativeOpenLineStalkCoordinate (g i) P (Q i) (a i) (b i) x⟩

end Ladic
