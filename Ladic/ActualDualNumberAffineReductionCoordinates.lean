/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Ladic.ActualDualNumberSchemeBaseChange
import Ladic.ActualDualNumberBaseReduction

/-! Affine scheme-thickening coordinates respect both product projections
and the special-fiber inclusion. The global structural ring is identified
with the dual ring, including its original constants and reduction. These
are local structural-ring data for gluing the global pushforward
comparison. -/
noncomputable section
namespace Ladic
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry
open scoped TensorProduct
set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true
universe u
variable (K A : Type u) [CommRing K] [CommRing A] [Algebra K A]

theorem actualDualNumberSchemeBaseChangeIso_inv_snd :
    (actualDualNumberSchemeBaseChangeIso K A).inv ≫ pullback.snd _ _ =
      Spec.map (CommRingCat.ofHom (dualNumberRingMap (algebraMap K A))) := by
  change (Spec.map (CommRingCat.ofHom
      (actualDualNumberRightBaseChangeAlgEquiv K A).toRingHom) ≫
    (pullbackSpecIso K A (DualNumber K)).inv) ≫ pullback.snd _ _ = _
  rw [Category.assoc, pullbackSpecIso_inv_snd, ← Spec.map_comp]
  apply congrArg Spec.map
  apply CommRingCat.hom_ext
  apply RingHom.ext
  intro r
  change actualDualNumberRightBaseChangeAlgEquiv K A
    ((1 : A) ⊗ₜ[K] r) = dualNumberRingMap (algebraMap K A) r
  rw [actualDualNumberRightBaseChangeAlgEquiv_tmul]
  apply TrivSqZeroExt.ext <;>
    simp [dualNumberRingMap, Algebra.smul_def]

/-- Defined first by the categorical special-fiber diagram, without
using the dual-number coordinate isomorphism. -/
def actualDualNumberAffineSpecialFiberMap :
    Spec (CommRingCat.of A) ⟶
      pullback (Spec.map (CommRingCat.ofHom (algebraMap K A)))
        (Spec.map (CommRingCat.ofHom (algebraMap K (DualNumber K)))) :=
  pullback.lift (𝟙 _) (Spec.map (CommRingCat.ofHom (algebraMap K A)) ≫
    Spec.map (CommRingCat.ofHom (TrivSqZeroExt.fstHom K K K).toRingHom)) (by
      have h : Spec.map (CommRingCat.ofHom (TrivSqZeroExt.fstHom K K K).toRingHom) ≫
          Spec.map (CommRingCat.ofHom (algebraMap K (DualNumber K))) =
            𝟙 (Spec (CommRingCat.of K)) := (actualDualNumberBaseReduction K).w
      rw [Category.id_comp, Category.assoc, h, Category.comp_id])

theorem actualDualNumberAffineSpecialFiberMap_coordinates :
    actualDualNumberAffineSpecialFiberMap K A ≫ (actualDualNumberSchemeBaseChangeIso K A).hom =
      Spec.map (CommRingCat.ofHom (TrivSqZeroExt.fstHom A A A).toRingHom) := by
  apply (cancel_mono (actualDualNumberSchemeBaseChangeIso K A).inv).mp
  rw [Category.assoc, Iso.hom_inv_id, Category.comp_id]
  apply pullback.hom_ext
  · rw [actualDualNumberAffineSpecialFiberMap, pullback.lift_fst, Category.assoc,
      actualDualNumberSchemeBaseChangeIso_inv_fst, ← Spec.map_comp]
    have h : CommRingCat.ofHom (TrivSqZeroExt.inlHom A A) ≫
        CommRingCat.ofHom (TrivSqZeroExt.fstHom A A A).toRingHom = 𝟙 (CommRingCat.of A) := by
      apply CommRingCat.hom_ext
      apply RingHom.ext
      intro x
      rfl
    rw [h, Spec.map_id]
  · rw [actualDualNumberAffineSpecialFiberMap, pullback.lift_snd, Category.assoc,
      actualDualNumberSchemeBaseChangeIso_inv_snd]
    change Spec.map (CommRingCat.ofHom (algebraMap K A)) ≫
      Spec.map (CommRingCat.ofHom (TrivSqZeroExt.fstHom K K K).toRingHom) = _
    rw [← Spec.map_comp, ← Spec.map_comp]
    apply congrArg Spec.map
    apply CommRingCat.hom_ext
    apply RingHom.ext
    intro x
    rfl

def actualDualNumberAffineGlobalStructureIso :
    Γ(pullback (Spec.map (CommRingCat.ofHom (algebraMap K A)))
      (Spec.map (CommRingCat.ofHom (algebraMap K (DualNumber K)))), ⊤) ≅ CommRingCat.of (DualNumber A) :=
  (Scheme.Γ.mapIso (actualDualNumberSchemeBaseChangeIso K A).op).symm ≪≫
    Scheme.ΓSpecIso (CommRingCat.of (DualNumber A))

theorem actualDualNumberAffineGlobalStructureIso_constants :
    (Scheme.ΓSpecIso (CommRingCat.of A)).inv ≫
      (pullback.fst (Spec.map (CommRingCat.ofHom (algebraMap K A)))
        (Spec.map (CommRingCat.ofHom (algebraMap K (DualNumber K))))).appTop ≫
      (actualDualNumberAffineGlobalStructureIso K A).hom =
        CommRingCat.ofHom (TrivSqZeroExt.inlHom A A) := by
  let p := pullback.fst (Spec.map (CommRingCat.ofHom (algebraMap K A)))
    (Spec.map (CommRingCat.ofHom (algebraMap K (DualNumber K))))
  let E := actualDualNumberSchemeBaseChangeIso K A
  let C := Scheme.ΓSpecIso (CommRingCat.of A)
  let D := Scheme.ΓSpecIso (CommRingCat.of (DualNumber A))
  let c := CommRingCat.ofHom (TrivSqZeroExt.inlHom A A)
  have hp : E.inv ≫ p = Spec.map c := actualDualNumberSchemeBaseChangeIso_inv_fst K A
  have hg : p.appTop ≫ E.inv.appTop = (Spec.map c).appTop :=
    (Scheme.Hom.comp_appTop E.inv p).symm.trans (congrArg Scheme.Hom.appTop hp)
  have hg' : C.inv ≫ (p.appTop ≫ E.inv.appTop) ≫ D.hom =
      C.inv ≫ (Spec.map c).appTop ≫ D.hom :=
    congrArg (fun z : Γ(Spec (CommRingCat.of A), ⊤) ⟶
      Γ(Spec (CommRingCat.of (DualNumber A)), ⊤) => C.inv ≫ z ≫ D.hom) hg
  have hn : (C.inv ≫ (Spec.map c).appTop) ≫ D.hom = (c ≫ D.inv) ≫ D.hom :=
    congrArg (fun z : CommRingCat.of A ⟶ Γ(Spec (CommRingCat.of (DualNumber A)), ⊤) =>
      z ≫ D.hom) (Scheme.ΓSpecIso_inv_naturality c).symm
  change C.inv ≫ p.appTop ≫ E.inv.appTop ≫ D.hom = c
  calc
    _ = C.inv ≫ (p.appTop ≫ E.inv.appTop) ≫ D.hom := by simp only [Category.assoc]
    _ = C.inv ≫ (Spec.map c).appTop ≫ D.hom := hg'
    _ = (C.inv ≫ (Spec.map c).appTop) ≫ D.hom := (Category.assoc _ _ _).symm
    _ = (c ≫ D.inv) ≫ D.hom := hn
    _ = c := by simp only [Category.assoc, Iso.inv_hom_id, Category.comp_id]

theorem actualDualNumberAffineGlobalStructureIso_reduction :
    (actualDualNumberAffineSpecialFiberMap K A).appTop ≫
      (Scheme.ΓSpecIso (CommRingCat.of A)).hom =
        (actualDualNumberAffineGlobalStructureIso K A).hom ≫
          CommRingCat.ofHom (TrivSqZeroExt.fstHom A A A).toRingHom := by
  let E := actualDualNumberSchemeBaseChangeIso K A
  let C := Scheme.ΓSpecIso (CommRingCat.of A)
  let D := Scheme.ΓSpecIso (CommRingCat.of (DualNumber A))
  let j := actualDualNumberAffineSpecialFiberMap K A
  let r := CommRingCat.ofHom (TrivSqZeroExt.fstHom A A A).toRingHom
  have hj : j = Spec.map r ≫ E.inv := by
    calc
      j = (j ≫ E.hom) ≫ E.inv := by simp only [Category.assoc, Iso.hom_inv_id, Category.comp_id]
      _ = Spec.map r ≫ E.inv :=
        congrArg (fun z : Spec (CommRingCat.of A) ⟶ Spec (CommRingCat.of (DualNumber A)) =>
          z ≫ E.inv) (actualDualNumberAffineSpecialFiberMap_coordinates K A)
  have hΓ : j.appTop = E.inv.appTop ≫ (Spec.map r).appTop :=
    (congrArg Scheme.Hom.appTop hj).trans (Scheme.Hom.comp_appTop (Spec.map r) E.inv)
  have hΓ' : j.appTop ≫ C.hom = (E.inv.appTop ≫ (Spec.map r).appTop) ≫ C.hom :=
    congrArg (fun z : Γ(pullback (Spec.map (CommRingCat.ofHom (algebraMap K A)))
        (Spec.map (CommRingCat.ofHom (algebraMap K (DualNumber K)))), ⊤) ⟶
      Γ(Spec (CommRingCat.of A), ⊤) => z ≫ C.hom) hΓ
  have hn : E.inv.appTop ≫ ((Spec.map r).appTop ≫ C.hom) =
      E.inv.appTop ≫ (D.hom ≫ r) :=
    congrArg (fun z : Γ(Spec (CommRingCat.of (DualNumber A)), ⊤) ⟶ CommRingCat.of A =>
      E.inv.appTop ≫ z) (Scheme.ΓSpecIso_naturality r)
  change j.appTop ≫ C.hom = (E.inv.appTop ≫ D.hom) ≫ r
  calc
    _ = (E.inv.appTop ≫ (Spec.map r).appTop) ≫ C.hom := hΓ'
    _ = E.inv.appTop ≫ ((Spec.map r).appTop ≫ C.hom) := Category.assoc _ _ _
    _ = E.inv.appTop ≫ (D.hom ≫ r) := hn
    _ = (E.inv.appTop ≫ D.hom) ≫ r := (Category.assoc _ _ _).symm

end Ladic
