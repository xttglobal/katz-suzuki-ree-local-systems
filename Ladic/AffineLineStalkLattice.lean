/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import Ladic.NativeLineStalkCoordinate
public import Ladic.AffineStalkFractionField
public import Ladic.AffineLineGenericOpenMap

/-! Line-sheaf stalks give precisely the scaled, possibly twisted
local-ring lattice in the specified fraction field. -/
@[expose] public noncomputable section
universe u
namespace Ladic
open CategoryTheory AlgebraicGeometry
set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true

variable {R : CommRingCat.{u}} [IsDomain R]
  {F : Type u} [Field F] [Algebra R F] [IsFractionRing R F]
  {M : (Spec R).Modules}
  (e : M ≅ SheafOfModules.unit (Spec R).ringCatSheaf)

def affineLineStalkGenericCoordinate (τ : F ≃+* F) (δ : F) (x : Spec R)
    (ω : M.presheaf.stalk x) : F :=
  δ * τ (affineStalkToFractionField R F x ((nativeLineStalkCoordinate e x).hom ω))

theorem affineLineStalkGenericCoordinate_injective (τ : F ≃+* F)
    (δ : F) (hδ : δ ≠ 0) (x : Spec R) :
    Function.Injective (affineLineStalkGenericCoordinate e τ δ x) := by
  intro a b h
  apply nativeLineStalkCoordinate_injective e x
  apply affineStalkToFractionField_injective R F x
  exact τ.injective (mul_left_cancel₀ hδ h)

theorem affineLineStalkGenericCoordinate_germ (τ : F ≃+* F) (δ : F) (x : Spec R)
    (U : (Spec R).Opens) [Nonempty U] (hx : x ∈ U) (ω : Γ(M, U)) :
    affineLineStalkGenericCoordinate e τ δ x (M.presheaf.germ U x hx ω) =
      δ * τ (affineOpenToFractionField R F U (affineLineOpenCoordinate e U ω)) := by
  dsimp only [affineLineStalkGenericCoordinate]
  rw [nativeLineStalkCoordinate_germ, affineStalkToFractionField_germ]
  rfl

theorem affineLineStalkGenericCoordinate_range (τ : F ≃+* F) (δ : F) (x : Spec R) :
    Set.range (affineLineStalkGenericCoordinate e τ δ x) =
      Set.range (fun r : (Spec R).presheaf.stalk x =>
        δ * τ (affineStalkToFractionField R F x r)) := by
  ext a
  constructor
  · rintro ⟨ω, rfl⟩
    exact ⟨(nativeLineStalkCoordinate e x).hom ω, rfl⟩
  · rintro ⟨r, rfl⟩
    refine ⟨(nativeLineStalkCoordinate e x).inv r, ?_⟩
    change δ * τ (affineStalkToFractionField R F x
      ((nativeLineStalkCoordinate e x).hom ((nativeLineStalkCoordinate e x).inv r))) = _
    exact congrArg (fun t : (Spec R).presheaf.stalk x =>
      δ * τ (affineStalkToFractionField R F x t))
      (ConcreteCategory.congr_hom (nativeLineStalkCoordinate e x).inv_hom_id r)

theorem affineLineStalkGenericCoordinate_germ_eq (τ : F ≃+* F) (δ : F) (x : Spec R)
    (U : (Spec R).Opens) [Nonempty U] (hx : x ∈ U)
    (φ : Γ(Spec R, U) →+* F)
    (hφ : ∀ r, φ r = τ (affineOpenToFractionField R F U r))
    (ψ : Γ(M, U) → F)
    (hψ : ∀ ω, ψ ω = δ * φ (affineLineOpenCoordinate e U ω))
    (ω : Γ(M, U)) :
    affineLineStalkGenericCoordinate e τ δ x (M.presheaf.germ U x hx ω) = ψ ω :=
  (affineLineStalkGenericCoordinate_germ e τ δ x U hx ω).trans
    ((congrArg (fun r : F => δ * r) (hφ _).symm).trans (hψ ω).symm)

end Ladic
