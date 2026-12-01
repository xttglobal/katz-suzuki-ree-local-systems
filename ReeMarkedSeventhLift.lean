/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import ReeMarkedFreeFrobenius
import Ree.FullCurveClosedPoints
import Mathlib.AlgebraicGeometry.AlgClosed.Basic

/-! The lift above the point one is built from a closed point on the
original proper curve. Its Weil action is the Ree deck translation. -/
noncomputable section
namespace Ree.RationalEquationField
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry Ladic TopologicalSpace Polynomial
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 600000
private abbrev K (n : ℕ) := LaurentTower.Constants n
variable {n : ℕ} (hn : 1 ≤ n)

private theorem markedPointOne_image (n : ℕ) (z : Spec (.of (K n))) :
    (markedPointOne n ≫ baseStandardGmImmersion n) z = baseFinitePoint n 1 := by
  rw [markedGmImmersion_chart]
  apply congrArg (affineBaseToGlued n)
  apply PrimeSpectrum.ext
  have hz : z = (⊥ : PrimeSpectrum (K n)) := Subsingleton.elim _ _
  subst z
  ext p
  change LaurentPolynomial.eval₂ (RingHom.id (K n)) 1 (Polynomial.toLaurent p) ∈
    (⊥ : Ideal (K n)) ↔ p ∈ polynomialPointIdeal 1
  rw [LaurentPolynomial.eval₂_toLaurent, polynomialPointIdeal, ← Polynomial.ker_evalRingHom,
    RingHom.mem_ker, Submodule.mem_bot]
  simp

private theorem markedPointOne_structure (n : ℕ) :
    (markedPointOne n ≫ baseStandardGmImmersion n) ≫ baseStructure n = 𝟙 _ := by
  rw [Category.assoc, baseStandardGmImmersion_constants]
  change Spec.map (CommRingCat.ofHom (LaurentPolynomial.eval₂ (RingHom.id (K n)) 1)) ≫ Spec.map _ = _
  rw [← Spec.map_comp, ← Spec.map_id]
  apply congrArg Spec.map
  apply CommRingCat.hom_ext
  exact RingHom.ext (fun c => LaurentPolynomial.eval₂_C _ _ c)

private theorem normalized_one {x : gluedScheme n} {c : K n}
    (atMark : orbitCover n x = baseFinitePoint n c) (pos : c - originalOrbitTameValue hn = 1) :
    originalOrbitNormalizedProperCover hn x = baseFinitePoint n 1 := by
  change (baseTranslationAutomorphism n (-originalOrbitTameValue hn)).hom (orbitCover n x) = _
  rw [atMark, baseTranslationAutomorphism_finitePoint, ← sub_eq_add_neg, pos]

private theorem free_at_one {x : gluedScheme n}
    (h : originalOrbitNormalizedProperCover hn x = baseFinitePoint n 1) :
    x ∈ reeFreeSourceOpen n := by
  change reeQuotientCurve n x ∉ reeFixedImageSet n
  rw [reeFixedImageSet_eq_differential_branch, (originalOrbitTameBranch_profile hn).2]
  change (originalOrbitBranchNormalizedCurve hn).hom (reeQuotientCurve n x) = _ at h
  rintro (h' | h')
  · rw [h', originalOrbitBranchNormalizedCurve_wild] at h
    exact baseInfinityPoint_not_mem_affine n (h ▸ ⟨_,rfl⟩)
  · change reeQuotientCurve n x = originalOrbitTameBranch hn at h'
    rw [h', originalOrbitBranchNormalizedCurve_tame] at h
    exact zero_ne_one (baseFinitePoint_injective n h)

private theorem seventhClosed {x : gluedScheme n} (hx : x ∈ originalSeventhLocus n) :
    IsClosed ({x} : Set (gluedScheme n)) := by
  apply reeFullSource_nongeneric_isClosed
  rintro rfl
  exact hx.2 (genericPoint_eq_of_surjective _ (originalEquationQFrobeniusCurve n).hom.surjective)

private abbrev originalPoint {x : gluedScheme n} (hx : x ∈ originalSeventhLocus n) :=
  pointOfClosedPoint (equationStructure n) x (seventhClosed hx)

private def liftedFreePoint {x : gluedScheme n} (hx : x ∈ originalSeventhLocus n)
    (hfree : x ∈ reeFreeSourceOpen n) : Spec (.of (K n)) ⟶ (reeFreeSourceOpen n).toScheme :=
  IsOpenImmersion.lift (reeFreeSourceOpen n).ι (originalPoint hx) (by
    rintro _ ⟨z,rfl⟩
    rw [Scheme.Opens.range_ι, originalPoint, pointOfClosedPoint_apply]
    exact hfree)

private theorem liftedFreePoint_fac {x : gluedScheme n} (hx : x ∈ originalSeventhLocus n)
    (hf : x ∈ reeFreeSourceOpen n) :
    liftedFreePoint hx hf ≫ (reeFreeSourceOpen n).ι = originalPoint hx :=
  IsOpenImmersion.lift_fac _ _ _

private theorem originalPoint_proper {x : gluedScheme n} (hx : x ∈ originalSeventhLocus n)
    (h : originalOrbitNormalizedProperCover hn x = baseFinitePoint n 1) :
    originalPoint hx ≫ originalOrbitNormalizedProperCover hn =
      markedPointOne n ≫ baseStandardGmImmersion n := by
  refine ext_of_apply_closedPoint_eq (baseStructure n) ?_ (markedPointOne_structure n) ?_
  · change (originalPoint hx ≫ (reeQuotientCurve n ≫ (originalOrbitBranchNormalizedCurve hn).hom)) ≫ _ = _
    simp only [Category.assoc, originalOrbitBranchNormalizedCurve_constants, reeQuotientCurve_over_constants]
    exact pointOfClosedPoint_comp _ _ _
  · rw [Scheme.Hom.comp_apply, originalPoint, pointOfClosedPoint_apply, h, markedPointOne_image]

private theorem liftedFreePoint_base {x : gluedScheme n} (hx : x ∈ originalSeventhLocus n)
    (h : originalOrbitNormalizedProperCover hn x = baseFinitePoint n 1) :
    liftedFreePoint hx (free_at_one hn h) ≫ reeFreeCover n =
      markedPointOne n ≫ reeMarkedKummerToFree hn := by
  let G := originalOrbitBranchGmIso hn
  letI : IsOpenImmersion (baseStandardGmImmersion n) :=
    inferInstanceAs (IsOpenImmersion ((baseOverlapGmIso n).inv ≫ baseOverlapImmersion n))
  apply (cancel_mono G.hom).mp
  apply (cancel_mono (baseStandardGmImmersion n)).mp
  change ((liftedFreePoint hx _ ≫ reeFreeCover n) ≫ G.hom) ≫ _ =
    ((markedPointOne n ≫ (fourierDegreeEParameterMap _ n ≫ G.inv)) ≫ G.hom) ≫ _
  simp only [Category.assoc, Iso.inv_hom_id_assoc]
  rw [← Category.assoc (reeFreeCover n)]
  change liftedFreePoint hx _ ≫ originalOrbitBranchMarkedCover hn ≫ baseStandardGmImmersion n = _
  rw [originalOrbitBranchMarkedCover_full,
    ← Category.assoc, liftedFreePoint_fac, ← Category.assoc (markedPointOne n),
    show markedPointOne n ≫ fourierDegreeEParameterMap _ n = _ from markedPointOne_power n (e n)]
  exact originalPoint_proper hn hx h

private theorem liftedFreePoint_deck {x : gluedScheme n} (hx : x ∈ originalSeventhLocus n)
    (hf : x ∈ reeFreeSourceOpen n) (g : ReeMatrixGroup n)
    (hg : (matrixCurveAction n g).hom x = (originalEquationQFrobeniusCurve n).hom x) :
    (markedConstantFrobenius n).inv ≫ liftedFreePoint hx hf ≫ markedFreeFrobenius hn =
      liftedFreePoint hx hf ≫ reeFreeActionHom n g := by
  apply (cancel_mono (reeFreeSourceOpen n).ι).mp
  simp only [Category.assoc, markedFreeFrobenius_fac, reeFreeActionHom_fac]
  rw [← Category.assoc (liftedFreePoint hx hf), liftedFreePoint_fac,
    ← Category.assoc (liftedFreePoint hx hf), liftedFreePoint_fac]
  apply ext_of_apply_closedPoint_eq (equationStructure n)
  · have hsq : (originalEquationQFrobeniusCurve n).hom ≫ equationStructure n =
        equationStructure n ≫ (markedConstantFrobenius n).hom := originalEquationSemilinearCurve_base n _
    simp only [Category.assoc, hsq, originalPoint, pointOfClosedPoint_comp_assoc, Iso.inv_hom_id]
  · rw [Category.assoc, matrixCurveAction_over_constants, originalPoint, pointOfClosedPoint_comp]
  · simpa only [Scheme.Hom.comp_apply, originalPoint, pointOfClosedPoint_apply] using hg.symm

theorem markedSeventhLift {x : gluedScheme n} (hx : x ∈ originalSeventhLocus n)
    (transitive : ∀ y ∈ originalSeventhLocus n, ∃ g : ReeMatrixGroup n, (matrixCurveAction n g).hom x = y)
    (free : ∀ g : ReeMatrixGroup n, (matrixCurveAction n g).hom x = x → g = 1)
    {c : K n} (atMark : orbitCover n x = baseFinitePoint n c)
    (pos : c - originalOrbitTameValue hn = 1) :
    ∃ (p : (finiteEtaleGeometricFiber (markedPointOne n)).obj (markedKummerTorsor hn))
      (g : ReeMatrixGroup n), g^7 = 1 ∧ g ≠ 1 ∧
      MarkedWeil.fiberOperator _ _ _ (markedPointOne_frobenius n) _ _ (markedKummerFrobenius_cover hn) p =
        (finiteEtaleGeometricFiber (markedPointOne n)).map (markedKummerDeck hn g).hom p := by
  have h := normalized_one hn atMark pos
  let f := reeMarkedKummerToFree hn
  let z := liftedFreePoint hx (free_at_one hn h)
  have hz := liftedFreePoint_base hn hx h
  let p : (finiteEtaleGeometricFiber (markedPointOne n)).obj (markedKummerTorsor hn) :=
    (finiteEtaleBaseChangeFiberEquiv f _ _).symm ⟨z,hz⟩
  obtain ⟨g,hg,h7,hne⟩ := seventhDeckFrobenius hx transitive free
  refine ⟨p,g,h7,hne,Subtype.ext ?_⟩
  change (markedConstantFrobenius n).inv ≫ (pullback.lift z (markedPointOne n) hz) ≫
    markedKummerFrobenius hn = (pullback.lift z (markedPointOne n) hz) ≫
    pullback.lift (pullback.fst (reeFreeCover n) f ≫ reeFreeActionHom n g) (pullback.snd _ _) _
  apply pullback.hom_ext
  · simp only [Category.assoc, markedKummerFrobenius, pullback.lift_fst, pullback.lift_fst_assoc]
    have first : pullback.lift z (markedPointOne n) hz ≫ pullback.fst (reeFreeCover n) f = z := pullback.lift_fst _ _ _
    rw [← Category.assoc (pullback.lift z _ _), first]
    exact liftedFreePoint_deck hn hx _ g hg
  · simp only [Category.assoc, markedKummerFrobenius, pullback.lift_snd]
    have second : pullback.lift z (markedPointOne n) hz ≫ pullback.snd (reeFreeCover n) f = markedPointOne n := pullback.lift_snd _ _ _
    change (markedConstantFrobenius n).inv ≫ pullback.lift z (markedPointOne n) hz ≫ pullback.snd (reeFreeCover n) f ≫ _ = _
    rw [← Category.assoc (pullback.lift z _ _), second, markedPointOne_frobenius, Iso.inv_hom_id_assoc]

end Ree.RationalEquationField
