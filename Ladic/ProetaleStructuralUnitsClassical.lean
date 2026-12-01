/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import Ladic.LaurentUnitsRepresentable
public import Ladic.EtaleClassicalCriterion
public import Ladic.KummerSheafExact
public import Mathlib.CategoryTheory.Limits.Preserves.Ulift

/-! Structural multiplicative sections are classical over an affine base. The
Γ–Spec comparison identifies affine sections with units of an algebra.
Laurent finite presentation proves filtered continuity, and the change-of-site
criterion supplies the counit isomorphism. This is an input to Stacks 099X, not
the geometric Picard comparison of 03P8/03DX. -/

@[expose] public noncomputable section
open CategoryTheory CategoryTheory.Limits Opposite AlgebraicGeometry AlgebraicGeometry.Scheme
universe u
namespace Ladic
set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true

/-- The underlying set sheaf of the large Gm sheaf. -/
def proetaleStructuralUnitsSet (X : Scheme.{u}) :
    Sheaf (ProEt.topology X) (Type (u + 1)) :=
  (sheafCompose (ProEt.topology X) (forget Ab.{u + 1})).obj
    (largeProetaleMultiplicativeGroup X)

/-- Sections on an affine scheme identify with units in its coordinate ring. -/
def affineStructuralUnitsEquiv (A : CommRingCat.{u}) :
    ULift.{u + 1} (Additive Γ(Spec A, ⊤)ˣ) ≃ ULift.{u + 1} Aˣ := by
  let e := Units.mapEquiv (ΓSpecIso A).commRingCatIsoToRingEquiv.toMulEquiv
  exact {
    toFun := fun a => ULift.up (e a.down.toMul)
    invFun := fun a => ULift.up (Additive.ofMul (e.symm a.down))
    left_inv := fun a => congrArg (fun b => ULift.up (Additive.ofMul b))
      (e.symm_apply_apply a.down.toMul)
    right_inv := fun a => congrArg ULift.up (e.apply_symm_apply a.down) }

/-- Γ–Spec identifies ind-etale affine sections with the lifted units functor,
including its restriction maps. -/
def structuralUnitsAffineIso (R : Type u) [CommRing R] :
    (indEtaleAlgebraSpec R).rightOp ⋙
      (proetaleStructuralUnitsSet (Spec (.of R))).obj ≅
    indEtaleAlgebraInclusion R ⋙ commAlgUnits R ⋙ uliftFunctor.{u + 1} :=
  NatIso.ofComponents (fun A => (affineStructuralUnitsEquiv (.of A.obj)).toIso)
    (by
      intro A B f
      apply ConcreteCategory.ext_apply
      intro a
      apply ULift.ext
      apply Units.ext
      change (ΓSpecIso (.of B.obj)).hom.hom
        ((Spec.map (CommRingCat.ofHom f.hom.hom.toRingHom)).appTop.hom
          a.down.toMul.val) =
        f.hom.hom ((ΓSpecIso (.of A.obj)).hom.hom a.down.toMul.val)
      exact congrArg (fun k => k.hom a.down.toMul.val)
        (ΓSpecIso_naturality (CommRingCat.ofHom f.hom.hom.toRingHom)))

/-- Filtered presentation continuity of the concrete unit sections. -/
theorem indEtaleUnits_presentationContinuous (R : Type u) [CommRing R] :
    EtalePresentationContinuous R
      (indEtaleAlgebraInclusion R ⋙ commAlgUnits R ⋙ uliftFunctor.{u + 1}) := by
  intro J _ _ F c hc
  exact ⟨isColimitOfPreserves uliftFunctor.{u + 1}
    (commAlgUnits_isColimit R ((indEtaleAlgebraInclusion R).mapCocone c) hc)⟩

/-- The structural Gm set sheaf is in the essential image of the
etale-to-pro-etale inverse image, without a classicality assumption. -/
theorem proetaleStructuralUnitsSet_classical (R : Type u) [CommRing R] :
    ((etaleToProetale (Spec (.of R))).sheafPullback (Type (u + 1))
      (smallEtaleTopology _) (ProEt.topology _)).essImage
        (proetaleStructuralUnitsSet (Spec (.of R))) := by
  apply (etaleInverseImage_essImage_iff_presentationContinuous R _).mpr
  exact EtalePresentationContinuous.of_iso R (structuralUnitsAffineIso R).symm
    (indEtaleUnits_presentationContinuous R)

/-- The structural Gm comparison is the change-of-site counit. -/
theorem proetaleStructuralUnitsSet_counit_isIso (R : Type u) [CommRing R] :
    IsIso ((Functor.sheafAdjunctionContinuous (etaleToProetale (Spec (.of R)))
      (Type (u + 1)) (smallEtaleTopology _) (ProEt.topology _)).counit.app
        (proetaleStructuralUnitsSet (Spec (.of R)))) :=
  (etaleInverseImage_counit_isIso_iff R _).mpr (proetaleStructuralUnitsSet_classical R)

/-- Inverse image recovers the structural multiplicative set sheaf from its etale
restriction. Its group structure and H¹ comparison are subsequent steps. -/
def proetaleStructuralUnitsSetDescentIso (R : Type u) [CommRing R] :
    ((etaleToProetale (Spec (.of R))).sheafPullback (Type (u + 1))
      (smallEtaleTopology _) (ProEt.topology _)).obj
      (((etaleToProetale (Spec (.of R))).sheafPushforwardContinuous (Type (u + 1))
        (smallEtaleTopology _) (ProEt.topology _)).obj
          (proetaleStructuralUnitsSet (Spec (.of R)))) ≅
      proetaleStructuralUnitsSet (Spec (.of R)) := by
  haveI := proetaleStructuralUnitsSet_counit_isIso R
  exact asIso ((Functor.sheafAdjunctionContinuous (etaleToProetale (Spec (.of R)))
    (Type (u + 1)) (smallEtaleTopology _) (ProEt.topology _)).counit.app
      (proetaleStructuralUnitsSet (Spec (.of R))))

end Ladic
