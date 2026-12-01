/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import Ree.GrossPointedFiber
public import Mathlib.AlgebraicGeometry.Morphisms.LocalFlatDescent
public import Mathlib.AlgebraicGeometry.Morphisms.SmoothFiber
public import Mathlib.RingTheory.LocalRing.Module
public import Mathlib.RingTheory.Kaehler.TensorProduct
public import Mathlib.RingTheory.Smooth.Fiber

@[expose] public noncomputable section

/-! The free quotient is finite étale. Its arbitrary field-valued fibers are
obtained by descent from the orbit splittings already constructed in
`GrossPointedFiber`: a point of the fiber supplies its residue field and
a point upstairs. The resulting pointed fiber is a faithfully flat base
change of the original fiber, so étaleness descends. A finite-flat fiber
criterion then globalizes this conclusion.

The criterion is proved using Kähler differentials and support of a
finite module. Neither reducedness nor étaleness of an arbitrary fiber
is an input hypothesis for the Ree quotient. These are standard
finite-algebra and faithfully flat descent arguments, not claims of
original mathematical results.

This file does not identify the free base open with Gm, construct the
global torsor isomorphism, or supply the original `ReeData` fields.
-/

namespace Ree.RationalEquationField

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry TopologicalSpace
open scoped TensorProduct

private theorem field_morphism_fpqc {K L : Type} [Field K] [Field L]
    (s : Spec (.of L) ⟶ Spec (.of K)) :
    ((@Surjective ⊓ @Flat ⊓ @QuasiCompact : MorphismProperty Scheme)) s := by
  letI : Subsingleton (Spec (.of K)) :=
    inferInstanceAs (Subsingleton (PrimeSpectrum K))
  haveI : Surjective s := ⟨fun z =>
    ⟨IsLocalRing.closedPoint L, Subsingleton.elim _ z⟩⟩
  haveI : Flat s := by
    obtain ⟨φ, rfl⟩ := Spec.map_surjective s
    rw [Flat.SpecMap_iff]
    exact RingHom.Flat.of_isField (Field.toIsField K) φ.hom
  exact ⟨⟨inferInstance, inferInstance⟩, inferInstance⟩

/-- Every field-valued fiber of the free quotient is étale, without
choosing or assuming a rational point over that field. -/
theorem reeFreeCover_fieldFiber_etale (n : ℕ) (K : Type) [Field K]
    (y : Spec (.of K) ⟶ (reeFreeBaseOpen n).toScheme) :
    Etale (pullback.snd (reeFreeCover n) y) := by
  let P := pullback (reeFreeCover n) y
  let π : P ⟶ Spec (.of K) := pullback.snd _ _
  let a : P ⟶ (reeFreeSourceOpen n).toScheme := pullback.fst _ _
  obtain ⟨z, _⟩ := π.surjective (IsLocalRing.closedPoint K)
  let L := P.residueField z
  let q : Spec (.of L) ⟶ P := P.fromSpecResidueField z
  let p : Spec (.of L) ⟶ (reeFreeSourceOpen n).toScheme := q ≫ a
  let s : Spec (.of L) ⟶ Spec (.of K) := q ≫ π
  let b : Spec (.of K) ⟶ gluedBaseScheme n := y ≫ (reeFreeBaseOpen n).ι
  have hP : IsPullback (a ≫ (reeFreeSourceOpen n).ι) π (reeQuotientCurve n) b := by
    exact ((IsPullback.of_hasPullback (reeFreeCover n) y).flip.paste_vert
      (isPullback_morphismRestrict (reeQuotientCurve n) (reeFreeBaseOpen n))).flip
  have hb : reePointedBasePoint n L p = s ≫ b := by
    change ((q ≫ a) ≫ (reeFreeSourceOpen n).ι) ≫ reeQuotientCurve n = (q ≫ π) ≫ b
    simpa only [Category.assoc] using congrArg (fun t => q ≫ t) hP.w
  have hQ : IsPullback
      (pullback.fst (reeQuotientCurve n) (reePointedBasePoint n L p))
      (reePointedFiberCover n L p) (reeQuotientCurve n) (s ≫ b) := by
    rw [← hb]
    exact IsPullback.of_hasPullback _ _
  exact MorphismProperty.of_isPullback_of_descendsAlong
    (P := @Etale) (Q := @Surjective ⊓ @Flat ⊓ @QuasiCompact)
    (hQ.of_right' hP).flip (field_morphism_fpqc s)
    (reePointedFiberCover_etale n L p)

/-- In the finite case, vanishing of the differentials on all residue
fibers forces their global vanishing: the differential module is finite
over the base, so its support is detected by residue-field tensors. -/
private theorem finite_algebra_etale_of_etale_fibers
    (R S : Type*) [CommRing R] [CommRing S] [Algebra R S]
    [Module.Finite R S] [Module.Flat R S] [Algebra.FinitePresentation R S]
    (h : ∀ p : PrimeSpectrum R, Algebra.Etale p.asIdeal.ResidueField (p.asIdeal.Fiber S)) :
    Algebra.Etale R S := by
  haveI : Module.Finite R Ω[S⁄R] := Module.Finite.trans S Ω[S⁄R]
  haveI : Subsingleton Ω[S⁄R] :=
    (Module.support_eq_empty_iff (R := R) (M := Ω[S⁄R])).mp (by
    apply Set.eq_empty_iff_forall_notMem.mpr
    intro p hp
    haveI : Algebra.Etale p.asIdeal.ResidueField (p.asIdeal.Fiber S) := h p
    letI : Algebra S (p.asIdeal.Fiber S) := Algebra.TensorProduct.rightAlgebra
    let e := KaehlerDifferential.tensorKaehlerEquivBase
      R p.asIdeal.ResidueField S (p.asIdeal.Fiber S)
    haveI : Subsingleton (p.asIdeal.ResidueField ⊗[R] Ω[S⁄R]) :=
      e.toEquiv.subsingleton_congr.mpr inferInstance
    have hz : ¬ Nontrivial (p.asIdeal.ResidueField ⊗[R] Ω[S⁄R]) :=
      not_nontrivial_iff_subsingleton.mpr inferInstance
    exact hz ((Module.mem_support_iff_nontrivial_residueField_tensorProduct p).mp hp))
  haveI : Algebra.FormallyUnramified R S := ⟨inferInstance⟩
  exact Algebra.Etale.of_formallyUnramified_of_flat

set_option backward.isDefEq.respectTransparency false in
/-- A finite flat morphism of finite presentation with étale residue
fibers is étale. The affine reduction preserves finiteness by using the
whole inverse image of an affine target open. -/
private theorem finite_flat_etale_of_etale_fibers {X Y : Scheme} (f : X ⟶ Y)
    [IsFinite f] [Flat f] [LocallyOfFinitePresentation f]
    (h : ∀ y, Etale (f.fiberToSpecResidueField y)) : Etale f := by
  wlog hY : ∃ R, Y = Spec R
  · rw [IsZariskiLocalAtTarget.iff_of_openCover (P := @Etale) Y.affineCover]
    intro i
    dsimp [Scheme.Cover.pullbackHom]
    refine this _ (fun y => ?_) ⟨_, rfl⟩
    apply MorphismProperty.of_isPullback
    · exact isPullback_fiberToSpecResidueField_of_isPullback
        (IsPullback.of_hasPullback _ _) _
    · exact h _
  obtain ⟨R, rfl⟩ := hY
  haveI : IsAffine X := isAffine_of_isAffineHom f
  wlog hX : ∃ S, X = Spec S generalizing X f
  · haveI : Etale (X.isoSpec.inv ≫ f) := by
      refine this _ (fun y => ?_) (by infer_instance) ⟨_, rfl⟩
      haveI : Etale (pullback.snd f ((Spec R).fromSpecResidueField y)) := h y
      rw [Scheme.Hom.fiberToSpecResidueField, ← pullbackRightPullbackFstIso_inv_snd_snd]
      infer_instance
    exact (MorphismProperty.cancel_left_of_respectsIso (P := @Etale)
      X.isoSpec.inv f).mp inferInstance
  obtain ⟨S, rfl⟩ := hX
  obtain ⟨φ, rfl⟩ := Spec.map_surjective f
  have hf : φ.hom.Finite := (IsFinite.SpecMap_iff φ).mp inferInstance
  have hflat : φ.hom.Flat := Flat.SpecMap_iff.mp inferInstance
  have hfp : φ.hom.FinitePresentation :=
    (HasRingHomProperty.Spec_iff (P := @LocallyOfFinitePresentation)).mp inferInstance
  rw [HasRingHomProperty.Spec_iff (P := @Etale)]
  algebraize [φ.hom]
  apply finite_algebra_etale_of_etale_fibers
  intro p
  rw [← RingHom.etale_algebraMap,
    ← CommRingCat.hom_ofHom (algebraMap p.asIdeal.ResidueField (p.asIdeal.Fiber S)),
    ← HasRingHomProperty.Spec_iff (P := @Etale),
    ← MorphismProperty.arrow_mk_iso_iff (P := @Etale)
      (Spec.fiberToSpecResidueFieldIso R S p)]
  exact h p

/-- The free quotient is étale. Finiteness, flatness and surjectivity
were already proved for this same morphism. -/
instance reeFreeCover_etale (n : ℕ) : Etale (reeFreeCover n) := by
  apply finite_flat_etale_of_etale_fibers
  intro y
  exact reeFreeCover_fieldFiber_etale n
    ((reeFreeBaseOpen n).toScheme.residueField y)
    ((reeFreeBaseOpen n).toScheme.fromSpecResidueField y)

end Ree.RationalEquationField
