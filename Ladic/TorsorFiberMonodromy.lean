/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import Mathlib.CategoryTheory.Endomorphism
public import Mathlib.CategoryTheory.Types.Basic
public import Mathlib.Algebra.Group.Equiv.Defs

/-! A fiber-functor automorphism acts on a regular torsor fiber by right
translation. Taking its inverse gives the monodromy homomorphism to the
deck group. All abstract data in this helper are explicit; applications
must construct the fiber functor and prove its torsor fiber. -/

@[expose] public noncomputable section
namespace Ladic
open CategoryTheory
universe u v w
variable {C : Type u} [Category.{v} C] (F : C ⥤ Type w)
    {G : Type w} [Group G] (Y : C) (ρ : G →* Aut Y) (p : F.obj Y)
    (he : Function.Bijective (fun g : G => F.map (ρ g).hom p))

def torsorFiberEquiv : G ≃ F.obj Y := Equiv.ofBijective _ he

theorem torsorFiberEquiv_apply (g : G) :
    torsorFiberEquiv F Y ρ p he g = F.map (ρ g).hom p := rfl

theorem torsorFiberEquiv_mul (g h : G) :
    torsorFiberEquiv F Y ρ p he (g * h) =
      F.map (ρ g).hom (torsorFiberEquiv F Y ρ p he h) := by
  change F.map (ρ (g * h)).hom p = _
  rw [map_mul]
  change F.map ((ρ h).hom ≫ (ρ g).hom) p = _
  rw [F.map_comp]
  rfl

def torsorFiberTranslation (α : Aut F) : G :=
  (torsorFiberEquiv F Y ρ p he).symm (α.hom.app Y p)

theorem torsorFiberTranslation_action (α : Aut F) (g : G) :
    α.hom.app Y (torsorFiberEquiv F Y ρ p he g) =
      torsorFiberEquiv F Y ρ p he (g * torsorFiberTranslation F Y ρ p he α) := by
  rw [torsorFiberEquiv_mul]
  simp only [torsorFiberTranslation, Equiv.apply_symm_apply, torsorFiberEquiv_apply]
  exact ConcreteCategory.congr_hom (α.hom.naturality (ρ g).hom) p

def torsorFiberMonodromy : Aut F →* G where
  toFun α := (torsorFiberTranslation F Y ρ p he α)⁻¹
  map_one' := by
    have hp : torsorFiberEquiv F Y ρ p he 1 = p := by
      change F.map (ρ 1).hom p = p
      rw [map_one]
      change F.map (𝟙 Y) p = p
      rw [F.map_id]
      rfl
    have ht : torsorFiberTranslation F Y ρ p he 1 = 1 := by
      apply (torsorFiberEquiv F Y ρ p he).injective
      simp only [torsorFiberTranslation, Equiv.apply_symm_apply]
      exact hp.symm
    rw [ht, inv_one]
  map_mul' α β := by
    have heval : (α * β).hom.app Y p = torsorFiberEquiv F Y ρ p he
        (torsorFiberTranslation F Y ρ p he β * torsorFiberTranslation F Y ρ p he α) := by
      change α.hom.app Y (β.hom.app Y p) = _
      exact (congrArg (α.hom.app Y)
        ((torsorFiberEquiv F Y ρ p he).apply_symm_apply (β.hom.app Y p)).symm).trans
          (torsorFiberTranslation_action F Y ρ p he α _)
    have ht : torsorFiberTranslation F Y ρ p he (α * β) =
        torsorFiberTranslation F Y ρ p he β * torsorFiberTranslation F Y ρ p he α := by
      apply (torsorFiberEquiv F Y ρ p he).injective
      exact ((torsorFiberEquiv F Y ρ p he).apply_symm_apply _).trans heval
    rw [ht, mul_inv_rev]

theorem torsorFiberMonodromy_apply (α : Aut F) :
    torsorFiberMonodromy F Y ρ p he α =
      ((torsorFiberEquiv F Y ρ p he).symm (α.hom.app Y p))⁻¹ := rfl

end Ladic
