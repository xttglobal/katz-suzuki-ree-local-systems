/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Mathlib.AlgebraicGeometry.Restrict
import Mathlib.AlgebraicGeometry.Pullbacks

/-! Restricting a scheme base change to an original open chart is the
base change of that chart. Both projections are retained. -/
noncomputable section
namespace Ladic
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry
set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true
universe u
variable {X S T : Scheme.{u}} (f : X ⟶ S) (g : T ⟶ S) (U : X.Opens)

def actualSchemePullbackOpenRestrictionIso :
    (pullback.fst f g ⁻¹ᵁ U).toScheme ≅ pullback (U.ι ≫ f) g :=
  (pullbackRestrictIsoRestrict (pullback.fst f g) U).symm ≪≫
    pullbackSymmetry (pullback.fst f g) U.ι ≪≫
      pullbackRightPullbackFstIso f g U.ι

theorem actualSchemePullbackOpenRestrictionIso_hom_fst :
    (actualSchemePullbackOpenRestrictionIso f g U).hom ≫ pullback.fst (U.ι ≫ f) g =
      (pullback.fst f g) ∣_ U := by
  simp only [actualSchemePullbackOpenRestrictionIso, Iso.trans_hom, Category.assoc,
    pullbackRightPullbackFstIso_hom_fst, pullbackSymmetry_hom_comp_fst]
  rfl

theorem actualSchemePullbackOpenRestrictionIso_hom_snd :
    (actualSchemePullbackOpenRestrictionIso f g U).hom ≫ pullback.snd (U.ι ≫ f) g =
      (pullback.fst f g ⁻¹ᵁ U).ι ≫ pullback.snd f g := by
  simp only [actualSchemePullbackOpenRestrictionIso, Iso.trans_hom, Category.assoc,
    pullbackRightPullbackFstIso_hom_snd]
  rw [← Category.assoc (pullbackSymmetry (pullback.fst f g) U.ι).hom
    (pullback.snd U.ι (pullback.fst f g)) (pullback.snd f g),
    pullbackSymmetry_hom_comp_snd, ← Category.assoc]
  change ((pullbackRestrictIsoRestrict (pullback.fst f g) U).inv ≫
    pullback.fst (pullback.fst f g) U.ι) ≫ pullback.snd f g = _
  rw [pullbackRestrictIsoRestrict_inv_fst]

end Ladic
