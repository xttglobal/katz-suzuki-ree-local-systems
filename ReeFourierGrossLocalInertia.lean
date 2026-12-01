/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import ReeFourierGrossParameter

/-! The Cartesian fibre of the relative product cover carries the
canonical geometric-point action. Both of its projection equations follow
from the universal property of that same fibre. -/

noncomputable section
namespace Ree.FourierGrossStalk
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry Ladic
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1000000

private def pullbackLiftIso {C : Type*} [Category C] {P X Y Z : C}
    {l : P ⟶ X} {r : P ⟶ Y} {f : X ⟶ Z} {g : Y ⟶ Z}
    (h : IsPullback l r f g) (σ : Y ≅ Y) (hσ : σ.hom ≫ g = g) : P ≅ P := by
  have hc : l ≫ f = (r ≫ σ.hom) ≫ g := by rw [Category.assoc, hσ, h.w]
  have hd : σ.inv ≫ g = g :=
    (congrArg (σ.inv ≫ ·) hσ.symm).trans (Iso.inv_hom_id_assoc σ g)
  have he : l ≫ f = (r ≫ σ.inv) ≫ g := by rw [Category.assoc, hd, h.w]
  refine ⟨h.lift l (r ≫ σ.hom) hc, h.lift l (r ≫ σ.inv) he, ?_, ?_⟩ <;>
    apply h.hom_ext <;> simp only [Category.assoc, IsPullback.lift_fst, IsPullback.lift_snd,
      IsPullback.lift_snd_assoc, Iso.hom_inv_id, Iso.inv_hom_id, Category.comp_id, Category.id_comp]

variable {F K : Type} [Field F] [CharP F 3] [Field K] [CharP K 3] [Algebra F K]

def localFibreInertiaIso (n : ℕ) (s : Kˣ)
    (σ : Spec (.of K) ≅ Spec (.of K)) (hσ : σ.hom ≫ descendedPoint (F := F) n s =
      descendedPoint (F := F) n s) :
    (originalLocalFourierProductCover n s).left ≅ (originalLocalFourierProductCover n s).left :=
  pullbackLiftIso (localProductSquare (F := F) n s) σ hσ

theorem localFibreInertia_toTotal (n : ℕ) (s : Kˣ)
    (σ : Spec (.of K) ≅ Spec (.of K)) (hσ : σ.hom ≫ descendedPoint (F := F) n s =
      descendedPoint (F := F) n s) :
    (localFibreInertiaIso n s σ hσ).hom ≫ localProductToTotal (F := F) n s =
      localProductToTotal (F := F) n s :=
  (localProductSquare (F := F) n s).lift_fst _ _ _

theorem localFibreInertia_overField (n : ℕ) (s : Kˣ)
    (σ : Spec (.of K) ≅ Spec (.of K)) (hσ : σ.hom ≫ descendedPoint (F := F) n s =
      descendedPoint (F := F) n s) :
    (localFibreInertiaIso n s σ hσ).hom ≫ (originalLocalFourierProductCover n s).hom ≫
      localStructure K = ((originalLocalFourierProductCover n s).hom ≫ localStructure K) ≫ σ.hom :=
  (localProductSquare (F := F) n s).lift_snd _ _ _

end Ree.FourierGrossStalk
