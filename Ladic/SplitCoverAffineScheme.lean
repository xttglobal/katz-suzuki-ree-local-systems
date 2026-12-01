/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import Ladic.AffineWeakContractible
public import Ladic.WeaklyEtaleSplitCover
public import Ladic.AffineProetalePresentation

@[expose] public section
open CategoryTheory Limits AlgebraicGeometry AlgebraicGeometry.Scheme
universe u
namespace Ladic
set_option backward.isDefEq.respectTransparency false

/-- The ring splitting property supplies sections of affine scheme covers. -/
theorem affineWeaklyContractible_spec_of_splitCovers (R : Type u) [CommRing R]
    (hR : HasSplitWeaklyEtaleCovers R) : AffineWeaklyContractible (Spec (.of R)) where
  section_exists := by
    intro Y hY p hp hsurj
    let U : (Spec (.of R)).ProEt := ProEt.mk p
    haveI : IsAffine U.left := hY
    obtain ⟨B, hB, hRB, hw, ⟨e⟩⟩ := proetale_affine_exists_algebra R U
    letI := hB
    letI := hRB
    haveI := hw
    have he : e.inv.left ≫ p = Spec.map (CommRingCat.ofHom (algebraMap R B)) :=
      MorphismProperty.Over.w e.inv
    haveI : Surjective p := ⟨hsurj⟩
    haveI : Surjective (Spec.map (CommRingCat.ofHom (algebraMap R B))) := by
      rw [← he]
      infer_instance
    haveI : Flat (Spec.map (CommRingCat.ofHom (algebraMap R B))) :=
      Flat.SpecMap_iff.mpr (RingHom.flat_algebraMap_iff.mpr inferInstance)
    haveI : Module.FaithfullyFlat R B :=
      RingHom.faithfullyFlat_algebraMap_iff.mp
        ((flat_and_surjective_SpecMap_iff (CommRingCat.ofHom (algebraMap R B))).mp
          ⟨inferInstance, inferInstance⟩)
    obtain ⟨r⟩ := hR B
    refine ⟨Spec.map (CommRingCat.ofHom r.toRingHom) ≫ e.inv.left, ?_⟩
    rw [Category.assoc, he, ← Spec.map_comp]
    have hr : CommRingCat.ofHom (algebraMap R B) ≫ CommRingCat.ofHom r.toRingHom = 𝟙 _ := by
      ext x
      exact r.commutes x
    rw [hr, Spec.map_id]

/-- Conversely, geometric sections give algebra retractions; this transfers
the closed-neighborhood preservation theorem back to the ring predicate. -/
theorem splitCovers_of_affineWeaklyContractible_spec (R : Type u) [CommRing R]
    [AffineWeaklyContractible (Spec (.of R))] : HasSplitWeaklyEtaleCovers R := by
  intro B _ _ _ _
  let p := Spec.map (CommRingCat.ofHom (algebraMap R B))
  haveI : WeaklyEtale p :=
    (weaklyEtale_spec_iff _).mpr ((ringHomWeaklyEtale_algebraMap_iff R B).mpr inferInstance)
  have hp : Surjective p :=
    ((flat_and_surjective_SpecMap_iff (CommRingCat.ofHom (algebraMap R B))).mpr
      (RingHom.faithfullyFlat_algebraMap_iff.mpr inferInstance)).2
  obtain ⟨s, hs⟩ := AffineWeaklyContractible.section_exists p hp.surj
  obtain ⟨r, hr : Spec.map r = s⟩ := Spec.homEquiv.symm.surjective s
  have hretract : CommRingCat.ofHom (algebraMap R B) ≫ r = 𝟙 _ := by
    apply Spec.map_injective
    rw [Spec.map_comp, hr, Spec.map_id]
    exact hs
  exact ⟨{ r.hom with commutes' := fun x => congrArg (fun f => f.hom x) hretract }⟩

end Ladic
