/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Ladic.ActualAffineAlgebraBaseChangeChart
import Mathlib.RingTheory.TensorProduct.Maps

/-! Spec tensor base-change charts retain their projection maps and are
natural for coefficient-algebra maps. The maps are the pullback lifts. -/
noncomputable section
namespace Ladic
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry
open scoped TensorProduct
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true
universe u
variable (K B A D : Type u) [CommRing K] [CommRing B] [CommRing A] [CommRing D]
  [Algebra K B] [Algebra K A] [Algebra K D]

def actualSpecAlgebraBaseChangeIso :
    pullback (Spec.map (CommRingCat.ofHom (algebraMap K A)))
      (Spec.map (CommRingCat.ofHom (algebraMap K B))) ≅
        Spec (CommRingCat.of (B ⊗[K] A)) :=
  pullbackSymmetry _ _ ≪≫ pullbackSpecIso K B A

theorem actualSpecAlgebraBaseChangeIso_inv_fst :
    (actualSpecAlgebraBaseChangeIso K B A).inv ≫ pullback.fst _ _ =
      Spec.map (CommRingCat.ofHom
        (Algebra.TensorProduct.includeRight : A →ₐ[K] B ⊗[K] A).toRingHom) := by
  simp only [actualSpecAlgebraBaseChangeIso, Iso.trans_inv, Category.assoc,
    pullbackSymmetry_inv_comp_fst, pullbackSpecIso_inv_snd]
  rfl

theorem actualSpecAlgebraBaseChangeIso_inv_snd :
    (actualSpecAlgebraBaseChangeIso K B A).inv ≫ pullback.snd _ _ =
      Spec.map (CommRingCat.ofHom (algebraMap B (B ⊗[K] A))) := by
  simp only [actualSpecAlgebraBaseChangeIso, Iso.trans_inv, Category.assoc,
    pullbackSymmetry_inv_comp_snd, pullbackSpecIso_inv_fst']

variable (r : A →ₐ[K] D)

theorem actualSpecAlgebraMap_structure :
    Spec.map (CommRingCat.ofHom r.toRingHom) ≫
      Spec.map (CommRingCat.ofHom (algebraMap K A)) =
        Spec.map (CommRingCat.ofHom (algebraMap K D)) := by
  rw [← Spec.map_comp]
  congr 1
  ext k
  exact r.commutes k

def actualSpecAlgebraBaseChangeMap :
    pullback (Spec.map (CommRingCat.ofHom (algebraMap K D)))
      (Spec.map (CommRingCat.ofHom (algebraMap K B))) ⟶
    pullback (Spec.map (CommRingCat.ofHom (algebraMap K A)))
      (Spec.map (CommRingCat.ofHom (algebraMap K B))) :=
  pullback.lift (pullback.fst _ _ ≫ Spec.map (CommRingCat.ofHom r.toRingHom))
    (pullback.snd _ _) (by
      rw [Category.assoc, actualSpecAlgebraMap_structure K A D r, pullback.condition])

theorem actualSpecAlgebraBaseChangeMap_square :
    (actualSpecAlgebraBaseChangeIso K B D).inv ≫
      actualSpecAlgebraBaseChangeMap K B A D r =
    Spec.map (CommRingCat.ofHom
      (Algebra.TensorProduct.map (AlgHom.id B B) r).toRingHom) ≫
        (actualSpecAlgebraBaseChangeIso K B A).inv := by
  apply pullback.hom_ext
  · simp only [Category.assoc, actualSpecAlgebraBaseChangeMap, pullback.lift_fst]
    rw [← Category.assoc, actualSpecAlgebraBaseChangeIso_inv_fst,
      actualSpecAlgebraBaseChangeIso_inv_fst]
    rw [← Spec.map_comp, ← Spec.map_comp]
    congr 1
  · simp only [Category.assoc, actualSpecAlgebraBaseChangeMap, pullback.lift_snd]
    rw [actualSpecAlgebraBaseChangeIso_inv_snd, actualSpecAlgebraBaseChangeIso_inv_snd]
    rw [← Spec.map_comp]
    congr 1
    ext b
    change b ⊗ₜ[K] (1 : D) =
      (Algebra.TensorProduct.map (AlgHom.id B B) r) (b ⊗ₜ[K] (1 : A))
    simp only [Algebra.TensorProduct.map_tmul, AlgHom.id_apply, map_one]

end Ladic
