/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import Ladic.KummerSheafKernel

@[expose] public noncomputable section
open CategoryTheory CategoryTheory.Limits Opposite
universe u v r
namespace Ladic
set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true

/-- The canonical kernel-section isomorphism preserves the inclusion
into units. -/
theorem ringRootsOfUnitySectionsIso_hom_val
    {C : Type u} [Category.{v} C] {J : GrothendieckTopology C}
    (R : Sheaf J CommRingCat.{r}) (n : ℕ) (U : Cᵒᵖ)
    (z : (ringRootsOfUnitySheaf R n).obj.obj U) :
    ((ringRootsOfUnitySectionsIso R n U).hom z).toMul.val =
      ((ringRootsOfUnityInclusion R n).hom.app U z).toMul := by
  let E : Sheaf J Ab.{r} ⥤ Ab.{r} :=
    sheafToPresheaf J Ab.{r} ⋙ (evaluation Cᵒᵖ Ab.{r}).obj U
  let f := E.map (ringUnitsPower R n)
  let e := (kernelIsKernel f).conePointUniqueUpToIso (AddCommGrpCat.kernelIsLimit f)
  have he : e.hom ≫ AddCommGrpCat.ofHom f.hom.ker.subtype = kernel.ι f :=
    IsLimit.conePointUniqueUpToIso_hom_comp _ _ WalkingParallelPair.zero
  have hp : (PreservesKernel.iso E (ringUnitsPower R n)).hom ≫ kernel.ι f =
      E.map (kernel.ι (ringUnitsPower R n)) := by
    rw [← PreservesKernel.iso_inv_ι E (ringUnitsPower R n), Iso.hom_inv_id_assoc]
  have h := congrArg
    (fun k => (PreservesKernel.iso E (ringUnitsPower R n)).hom ≫ k) he
  rw [hp] at h
  exact ConcreteCategory.congr_hom h z

/-- Naturality of the root-section identification follows from the
kernel inclusion, rather than a pointwise choice of roots. -/
theorem ringRootsOfUnitySectionsIso_naturality_val
    {C : Type u} [Category.{v} C] {J : GrothendieckTopology C}
    (R : Sheaf J CommRingCat.{r}) (n : ℕ) {U V : Cᵒᵖ} (f : U ⟶ V)
    (z : (ringRootsOfUnitySheaf R n).obj.obj U) :
    ((ringRootsOfUnitySectionsIso R n V).hom
      ((ringRootsOfUnitySheaf R n).obj.map f z)).toMul.val =
      Units.map (R.obj.map f).hom
        ((ringRootsOfUnitySectionsIso R n U).hom z).toMul.val := by
  rw [ringRootsOfUnitySectionsIso_hom_val, ringRootsOfUnitySectionsIso_hom_val]
  exact ConcreteCategory.congr_hom ((ringRootsOfUnityInclusion R n).hom.naturality f) z

end Ladic
