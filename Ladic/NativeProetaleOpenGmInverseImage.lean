/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Ladic.NativeProetaleOpenRestrictionInverseImage
import Ladic.ProetaleGmCohomologyPullback

/-! Inverse image of structural units over an open subscheme is its
structural-unit sheaf. The coefficient morphism retains the projection
pullback, so later Ext comparisons cannot substitute a Picard-based map. -/
noncomputable section
namespace Ladic
open CategoryTheory CategoryTheory.Limits Opposite
  AlgebraicGeometry AlgebraicGeometry.Scheme
universe u
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true
variable {X Y : Scheme.{u}} (j : Y ⟶ X) [IsOpenImmersion j]

def nativeProetaleRestrictedGmIso :
    (nativeProetaleAbelianRestrictionFunctor (ProEt.mk j)).obj
      (largeProetaleMultiplicativeGroup X) ≅ largeProetaleMultiplicativeGroup Y :=
  Iso.refl _

theorem nativeProetaleRestrictionUnit_component
    (F : Sheaf (ProEt.topology X) Ab.{u+1}) (V : X.ProEt) :
    ((nativeProetaleRestrictionDirectImageAdjunction j).unit.app F).hom.app (op V) =
      F.obj.map ((nativeProetaleComposeBaseChangeAdjunction j).counit.app V).op := by
  have h := Adjunction.map_restrictFullyFaithful_unit_app
    ((nativeProetaleComposeBaseChangeAdjunction j).op.whiskerLeft Ab.{u+1})
    (fullyFaithfulSheafToPresheaf (ProEt.topology X) Ab.{u+1})
    (fullyFaithfulSheafToPresheaf (ProEt.topology Y) Ab.{u+1})
    (L := nativeProetaleAbelianRestrictionFunctor (ProEt.mk j))
    (R := (proetaleBaseChange j).sheafPushforwardContinuous Ab.{u+1}
      (ProEt.topology X) (ProEt.topology Y))
    (Iso.refl _) (Iso.refl _) F
  change ((nativeProetaleRestrictionDirectImageAdjunction j).unit.app F).hom =
    ((nativeProetaleComposeBaseChangeAdjunction j).op.whiskerLeft Ab.{u+1}).unit.app F.obj ≫
      𝟙 _ ≫ 𝟙 _ at h
  simp only [Category.comp_id] at h
  exact congrArg (fun q => q.app (op V)) h

theorem nativeProetaleRestrictedGmUnit_transpose :
    (nativeProetaleRestrictionDirectImageAdjunction j).unit.app
        (largeProetaleMultiplicativeGroup X) ≫
      ((proetaleBaseChange j).sheafPushforwardContinuous Ab.{u+1}
        (ProEt.topology X) (ProEt.topology Y)).map
        (nativeProetaleRestrictedGmIso j).hom = proetaleGmBaseChange j := by
  apply Sheaf.hom_ext
  apply NatTrans.ext
  funext V
  change ((nativeProetaleRestrictionDirectImageAdjunction j).unit.app
    (largeProetaleMultiplicativeGroup X)).hom.app V =
      (proetaleGmBaseChange j).hom.app V
  obtain ⟨V⟩ := V
  rw [nativeProetaleRestrictionUnit_component]
  rfl

theorem nativeProetaleGmInverseImageMap_open_eq :
    proetaleGmInverseImageMap j =
      (nativeProetaleRestrictionInverseImageIso j).hom.app
        (largeProetaleMultiplicativeGroup X) ≫ (nativeProetaleRestrictedGmIso j).hom := by
  apply ((proetaleAbInverseImageAdjunction j).homEquiv _ _).injective
  rw [proetaleGmInverseImageMap_transpose, Adjunction.homEquiv_naturality_right]
  dsimp only [nativeProetaleRestrictionInverseImageIso]
  rw [Adjunction.homEquiv_leftAdjointUniq_hom_app
    (proetaleAbInverseImageAdjunction j)
    (nativeProetaleRestrictionDirectImageAdjunction j)]
  exact (nativeProetaleRestrictedGmUnit_transpose j).symm

instance nativeProetaleGmInverseImageMap_open_isIso : IsIso (proetaleGmInverseImageMap j) := by
  rw [nativeProetaleGmInverseImageMap_open_eq j]
  infer_instance

end Ladic
