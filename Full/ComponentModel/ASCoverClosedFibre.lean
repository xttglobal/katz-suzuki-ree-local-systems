/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Full.ComponentModel.ASCoverModel
import Full.ComponentModel.ASCoverClosedFibreGeneric

/-! # Base change and the closed fibre of the second Artin–Schreier level `asCover`

For `r : O →+* B` (both nontrivial), the data `(G, G', hG)` of `asCover O p m F hF M G G' hG`
base-change to `(asAffineBaseChange r p F G, asInfinityBaseChange r p m F G',
asCoverBaseChange_compat …)`, and

  `asCoverBaseChangeIso : asCover B p m (F.map r) hFB M Ḡ Ḡ' _ ≅
      pullback (asCoverStructure O p m F hF M G G' hG) (Spec.map (ofHom r))`.

For `O` local and `r` the residue map: `asCoverClosedFibreIso`.
-/
noncomputable section
namespace Katz.ComponentModel
open Polynomial Ladic CategoryTheory CategoryTheory.Limits AlgebraicGeometry
set_option autoImplicit false
set_option linter.unusedSectionVars false

section BaseChange
variable {O B : Type} [CommRing O] [CommRing B] [Nontrivial O] [Nontrivial B] (r : O →+* B)
  (p : ℕ) [Fact p.Prime] (m : ℕ) (F : O[X])
  (hF : F.natDegree ≤ p * m) (hFB : (F.map r).natDegree ≤ p * m) (M : ℕ)
  (G : asAffineRing O p F) (G' : asInfinityRing O p m F)
  (hG : asInfinityOverlap hF G' =
    asInfinityOverlap hF (asInfinityCoordinate O p m F) ^ (p * M) * asAffineOverlap G)

theorem asAffineBaseChange_coordinate :
    asAffineBaseChange r p F (asAffineCoordinate O p F) = asAffineCoordinate B p (F.map r) := by
  change rootMap _ _ _ _ (AdjoinRoot.of _ X) = AdjoinRoot.of _ X
  rw [rootMap_of]
  simp

theorem asInfinityBaseChange_coordinate :
    asInfinityBaseChange r p m F (asInfinityCoordinate O p m F) =
      asInfinityCoordinate B p m (F.map r) := by
  change rootMap _ _ _ _ (AdjoinRoot.of _ X) = AdjoinRoot.of _ X
  rw [rootMap_of]
  simp

include hG in
/-- **The compatibility `hG` is preserved by base change.** -/
theorem asCoverBaseChange_compat :
    asInfinityOverlap hFB (asInfinityBaseChange r p m F G') =
      asInfinityOverlap hFB (asInfinityCoordinate B p m (F.map r)) ^ (p * M) *
        asAffineOverlap (asAffineBaseChange r p F G) := by
  have e1 := RingHom.congr_fun (asInfinityOverlap_baseChange r hF hFB) G'
  have e2 := RingHom.congr_fun (asInfinityOverlap_baseChange r hF hFB)
    (asInfinityCoordinate O p m F)
  have e3 := RingHom.congr_fun (asAffineOverlap_baseChange r (p := p) (F := F)) G
  simp only [RingHom.comp_apply] at e1 e2 e3
  rw [e1, ← asInfinityBaseChange_coordinate, e2, e3, hG, map_mul, map_pow]

/-- **Base change of `asCover`**: `asCover B … ⟶ asCover O …` (chartwise `Spec` of
`coverABaseChange`, `coverBBaseChange` along `asAffineBaseChange`, `asInfinityBaseChange`). -/
def asCoverBaseChangeMap :
    asCover B p m (F.map r) hFB M (asAffineBaseChange r p F G) (asInfinityBaseChange r p m F G')
        (asCoverBaseChange_compat r p m F hF hFB M G G' hG) ⟶
      asCover O p m F hF M G G' hG :=
  coverBaseChangeMap asAffineOverlap (asInfinityOverlap hF) (asAffineCoordinate O p F)
    asAffineOverlap_localization (asInfinityCoordinate O p m F)
    (asInfinityOverlap_localization hF) p (asInfinityCoordinate O p m F)
    (asInfinityCoordinate_isUnit hF) M G G' hG
    (asAffineOverlap (O := B) (p := p) (F := F.map r)) (asInfinityOverlap hFB)
    (asAffineCoordinate B p (F.map r)) asAffineOverlap_localization
    (asInfinityCoordinate B p m (F.map r)) (asInfinityOverlap_localization hFB)
    (asInfinityCoordinate B p m (F.map r)) (asInfinityCoordinate_isUnit hFB)
    (asAffineBaseChange r p F G) (asInfinityBaseChange r p m F G')
    (asCoverBaseChange_compat r p m F hF hFB M G G' hG)
    (asAffineBaseChange r p F) (asInfinityBaseChange r p m F) (asOverlapBaseChange r p F)
    (asAffineOverlap_baseChange r (p := p) (F := F)).symm
    (asInfinityOverlap_baseChange r hF hFB).symm
    (asInfinityBaseChange_coordinate r p m F) rfl rfl

theorem asCoverAffineChart_baseChange_isPullback :
    IsPullback (asCoverAffineChart B p m (F.map r) hFB M (asAffineBaseChange r p F G)
        (asInfinityBaseChange r p m F G') (asCoverBaseChange_compat r p m F hF hFB M G G' hG))
      (Spec.map (CommRingCat.ofHom (coverABaseChange p G (asAffineBaseChange r p F G)
        (asAffineBaseChange r p F) rfl)))
      (asCoverBaseChangeMap r p m F hF hFB M G G' hG) (asCoverAffineChart O p m F hF M G G' hG) :=
  coverAChart_baseChange_isPullback asAffineOverlap (asInfinityOverlap hF)
    (asAffineCoordinate O p F)
    asAffineOverlap_localization (asInfinityCoordinate O p m F)
    (asInfinityOverlap_localization hF) p (asInfinityCoordinate O p m F)
    (asInfinityCoordinate_isUnit hF) M G G' hG
    (asAffineOverlap (O := B) (p := p) (F := F.map r)) (asInfinityOverlap hFB)
    (asAffineCoordinate B p (F.map r)) asAffineOverlap_localization
    (asInfinityCoordinate B p m (F.map r)) (asInfinityOverlap_localization hFB)
    (asInfinityCoordinate B p m (F.map r)) (asInfinityCoordinate_isUnit hFB)
    (asAffineBaseChange r p F G) (asInfinityBaseChange r p m F G')
    (asCoverBaseChange_compat r p m F hF hFB M G G' hG)
    (asAffineBaseChange r p F) (asInfinityBaseChange r p m F) (asOverlapBaseChange r p F)
    (asAffineOverlap_baseChange r (p := p) (F := F)).symm
    (asInfinityOverlap_baseChange r hF hFB).symm
    (asAffineBaseChange_coordinate r p F) (asInfinityBaseChange_coordinate r p m F)
    (asInfinityBaseChange_coordinate r p m F) rfl rfl

theorem asCoverInfinityChart_baseChange_isPullback :
    IsPullback (asCoverInfinityChart B p m (F.map r) hFB M (asAffineBaseChange r p F G)
        (asInfinityBaseChange r p m F G') (asCoverBaseChange_compat r p m F hF hFB M G G' hG))
      (Spec.map (CommRingCat.ofHom (coverBBaseChange p (asInfinityCoordinate O p m F) M G'
        (asInfinityCoordinate B p m (F.map r)) (asInfinityBaseChange r p m F G')
        (asInfinityBaseChange r p m F) (asInfinityBaseChange_coordinate r p m F) rfl)))
      (asCoverBaseChangeMap r p m F hF hFB M G G' hG)
      (asCoverInfinityChart O p m F hF M G G' hG) :=
  coverBChart_baseChange_isPullback asAffineOverlap (asInfinityOverlap hF)
    (asAffineCoordinate O p F)
    asAffineOverlap_localization (asInfinityCoordinate O p m F)
    (asInfinityOverlap_localization hF) p (asInfinityCoordinate O p m F)
    (asInfinityCoordinate_isUnit hF) M G G' hG
    (asAffineOverlap (O := B) (p := p) (F := F.map r)) (asInfinityOverlap hFB)
    (asAffineCoordinate B p (F.map r)) asAffineOverlap_localization
    (asInfinityCoordinate B p m (F.map r)) (asInfinityOverlap_localization hFB)
    (asInfinityCoordinate B p m (F.map r)) (asInfinityCoordinate_isUnit hFB)
    (asAffineBaseChange r p F G) (asInfinityBaseChange r p m F G')
    (asCoverBaseChange_compat r p m F hF hFB M G G' hG)
    (asAffineBaseChange r p F) (asInfinityBaseChange r p m F) (asOverlapBaseChange r p F)
    (asAffineOverlap_baseChange r (p := p) (F := F)).symm
    (asInfinityOverlap_baseChange r hF hFB).symm
    (asAffineBaseChange_coordinate r p F) (asInfinityBaseChange_coordinate r p m F)
    (asInfinityBaseChange_coordinate r p m F) rfl rfl

@[reassoc] theorem asCoverAffineChart_baseChangeMap :
    asCoverAffineChart B p m (F.map r) hFB M (asAffineBaseChange r p F G)
        (asInfinityBaseChange r p m F G') (asCoverBaseChange_compat r p m F hF hFB M G G' hG) ≫
        asCoverBaseChangeMap r p m F hF hFB M G G' hG =
      Spec.map (CommRingCat.ofHom (coverABaseChange p G (asAffineBaseChange r p F G)
        (asAffineBaseChange r p F) rfl)) ≫ asCoverAffineChart O p m F hF M G G' hG :=
  (asCoverAffineChart_baseChange_isPullback r p m F hF hFB M G G' hG).w

@[reassoc] theorem asCoverInfinityChart_baseChangeMap :
    asCoverInfinityChart B p m (F.map r) hFB M (asAffineBaseChange r p F G)
        (asInfinityBaseChange r p m F G') (asCoverBaseChange_compat r p m F hF hFB M G G' hG) ≫
        asCoverBaseChangeMap r p m F hF hFB M G G' hG =
      Spec.map (CommRingCat.ofHom (coverBBaseChange p (asInfinityCoordinate O p m F) M G'
        (asInfinityCoordinate B p m (F.map r)) (asInfinityBaseChange r p m F G')
        (asInfinityBaseChange r p m F) (asInfinityBaseChange_coordinate r p m F) rfl)) ≫
        asCoverInfinityChart O p m F hF M G G' hG :=
  (asCoverInfinityChart_baseChange_isPullback r p m F hF hFB M G G' hG).w

/-- Affine cover chart over `O`, base-changed: a pullback of `Spec` squares. -/
theorem asCoverAffineChart_structure_isPullback :
    IsPullback (Spec.map (CommRingCat.ofHom (coverABaseChange p G (asAffineBaseChange r p F G)
        (asAffineBaseChange r p F) rfl)))
      (asCoverAffineChart B p m (F.map r) hFB M (asAffineBaseChange r p F G)
        (asInfinityBaseChange r p m F G') (asCoverBaseChange_compat r p m F hF hFB M G G' hG) ≫
          asCoverStructure B p m (F.map r) hFB M (asAffineBaseChange r p F G)
            (asInfinityBaseChange r p m F G') (asCoverBaseChange_compat r p m F hF hFB M G G' hG))
      (asCoverAffineChart O p m F hF M G G' hG ≫ asCoverStructure O p m F hF M G G' hG)
      (Spec.map (CommRingCat.ofHom r)) := by
  rw [asCoverAffineChart_structure, asCoverAffineChart_structure]
  have H := (asAffineChart_isPushout r (p := p) (F := F)).paste_vert
    (rootMap_isPushout (asAffineBaseChange r p F) (primeASPolynomial p G)
      (primeASPolynomial p (asAffineBaseChange r p F G)) (by rw [primeASPolynomial_map]))
  have H2 := (isPullback_SpecMap_of_isPushout _ _ _ _ H).flip
  rw [Spec.map_comp, Spec.map_comp] at H2
  exact H2

/-- Infinity cover chart over `O`, base-changed: a pullback of `Spec` squares. -/
theorem asCoverInfinityChart_structure_isPullback :
    IsPullback (Spec.map (CommRingCat.ofHom (coverBBaseChange p (asInfinityCoordinate O p m F) M G'
        (asInfinityCoordinate B p m (F.map r)) (asInfinityBaseChange r p m F G')
        (asInfinityBaseChange r p m F) (asInfinityBaseChange_coordinate r p m F) rfl)))
      (asCoverInfinityChart B p m (F.map r) hFB M (asAffineBaseChange r p F G)
        (asInfinityBaseChange r p m F G') (asCoverBaseChange_compat r p m F hF hFB M G G' hG) ≫
          asCoverStructure B p m (F.map r) hFB M (asAffineBaseChange r p F G)
            (asInfinityBaseChange r p m F G') (asCoverBaseChange_compat r p m F hF hFB M G G' hG))
      (asCoverInfinityChart O p m F hF M G G' hG ≫ asCoverStructure O p m F hF M G G' hG)
      (Spec.map (CommRingCat.ofHom r)) := by
  rw [asCoverInfinityChart_structure, asCoverInfinityChart_structure]
  have H := (asInfinityChart_isPushout r (p := p) (m := m) (F := F)).paste_vert
    (rootMap_isPushout (asInfinityBaseChange r p m F) (coverPoly p (asInfinityCoordinate O p m F) M G')
      (coverPoly p (asInfinityCoordinate B p m (F.map r)) M (asInfinityBaseChange r p m F G'))
      (by simp [coverPoly, asInfinityBaseChange_coordinate]))
  have H2 := (isPullback_SpecMap_of_isPushout _ _ _ _ H).flip
  rw [Spec.map_comp, Spec.map_comp] at H2
  exact H2

theorem asCoverBaseChangeMap_structure :
    asCoverBaseChangeMap r p m F hF hFB M G G' hG ≫ asCoverStructure O p m F hF M G G' hG =
      asCoverStructure B p m (F.map r) hFB M (asAffineBaseChange r p F G)
          (asInfinityBaseChange r p m F G') (asCoverBaseChange_compat r p m F hF hFB M G G' hG) ≫
        Spec.map (CommRingCat.ofHom r) := by
  refine Scheme.Cover.hom_ext (binaryOpenCover _ _ (asCoverCharts_cover B p m (F.map r) hFB M
    (asAffineBaseChange r p F G) (asInfinityBaseChange r p m F G')
    (asCoverBaseChange_compat r p m F hF hFB M G G' hG))) _ _ ?_
  intro b
  cases b
  · change asCoverAffineChart _ _ _ _ _ _ _ _ _ ≫ _ = asCoverAffineChart _ _ _ _ _ _ _ _ _ ≫ _
    rw [← Category.assoc, (asCoverAffineChart_baseChange_isPullback r p m F hF hFB M G G' hG).w,
      Category.assoc, (asCoverAffineChart_structure_isPullback r p m F hF hFB M G G' hG).w,
      Category.assoc]
  · change asCoverInfinityChart _ _ _ _ _ _ _ _ _ ≫ _ = asCoverInfinityChart _ _ _ _ _ _ _ _ _ ≫ _
    rw [← Category.assoc, (asCoverInfinityChart_baseChange_isPullback r p m F hF hFB M G G' hG).w,
      Category.assoc, (asCoverInfinityChart_structure_isPullback r p m F hF hFB M G G' hG).w,
      Category.assoc]

/-- The comparison map into the fibre product. -/
def asCoverBaseChangeLift :
    asCover B p m (F.map r) hFB M (asAffineBaseChange r p F G) (asInfinityBaseChange r p m F G')
        (asCoverBaseChange_compat r p m F hF hFB M G G' hG) ⟶
      pullback (asCoverStructure O p m F hF M G G' hG) (Spec.map (CommRingCat.ofHom r)) :=
  pullback.lift _ _ (asCoverBaseChangeMap_structure r p m F hF hFB M G G' hG)

@[reassoc (attr := simp)] theorem asCoverBaseChangeLift_fst :
    asCoverBaseChangeLift r p m F hF hFB M G G' hG ≫ pullback.fst _ _ =
      asCoverBaseChangeMap r p m F hF hFB M G G' hG :=
  pullback.lift_fst _ _ _

@[reassoc (attr := simp)] theorem asCoverBaseChangeLift_snd :
    asCoverBaseChangeLift r p m F hF hFB M G G' hG ≫ pullback.snd _ _ =
      asCoverStructure B p m (F.map r) hFB M (asAffineBaseChange r p F G)
        (asInfinityBaseChange r p m F G') (asCoverBaseChange_compat r p m F hF hFB M G G' hG) :=
  pullback.lift_snd _ _ _

instance asCoverBaseChangeLift_isIso : IsIso (asCoverBaseChangeLift r p m F hF hFB M G G' hG) :=
  isIso_lift_of_binaryCharts _ _ _ _ _ _ _ (asCoverCharts_cover O p m F hF M G G' hG) _ _ _ _
    (asCoverAffineChart_baseChange_isPullback r p m F hF hFB M G G' hG)
    (asCoverInfinityChart_baseChange_isPullback r p m F hF hFB M G G' hG)
    (asCoverAffineChart_structure_isPullback r p m F hF hFB M G G' hG)
    (asCoverInfinityChart_structure_isPullback r p m F hF hFB M G G' hG)

/-- **`asCover B … ≅ asCover O … ×_{Spec O} Spec B`.** -/
def asCoverBaseChangeIso :
    asCover B p m (F.map r) hFB M (asAffineBaseChange r p F G) (asInfinityBaseChange r p m F G')
        (asCoverBaseChange_compat r p m F hF hFB M G G' hG) ≅
      pullback (asCoverStructure O p m F hF M G G' hG) (Spec.map (CommRingCat.ofHom r)) :=
  asIso (asCoverBaseChangeLift r p m F hF hFB M G G' hG)

/-- The base-change square of `asCover` is cartesian. -/
theorem asCoverBaseChange_isPullback :
    IsPullback (asCoverBaseChangeMap r p m F hF hFB M G G' hG)
      (asCoverStructure B p m (F.map r) hFB M (asAffineBaseChange r p F G)
        (asInfinityBaseChange r p m F G') (asCoverBaseChange_compat r p m F hF hFB M G G' hG))
      (asCoverStructure O p m F hF M G G' hG) (Spec.map (CommRingCat.ofHom r)) :=
  IsPullback.of_iso_pullback ⟨asCoverBaseChangeMap_structure r p m F hF hFB M G G' hG⟩
    (asCoverBaseChangeIso r p m F hF hFB M G G' hG)
    (asCoverBaseChangeLift_fst r p m F hF hFB M G G' hG)
    (asCoverBaseChangeLift_snd r p m F hF hFB M G G' hG)

end BaseChange

/-! ## The closed fibre over a local ring -/

section ClosedFibre
variable (O : Type) [CommRing O] [IsLocalRing O] (p : ℕ) [Fact p.Prime] (m : ℕ) (F : O[X])
  (hF : F.natDegree ≤ p * m) (M : ℕ) (G : asAffineRing O p F) (G' : asInfinityRing O p m F)
  (hG : asInfinityOverlap hF G' =
    asInfinityOverlap hF (asInfinityCoordinate O p m F) ^ (p * M) * asAffineOverlap G)

/-- **The closed fibre of `asCover` is `asCover` of the reduction.** -/
def asCoverClosedFibreIso :
    asCover (IsLocalRing.ResidueField O) p m (F.map (IsLocalRing.residue O))
        (asResidue_natDegree O hF) M (asAffineBaseChange (IsLocalRing.residue O) p F G)
        (asInfinityBaseChange (IsLocalRing.residue O) p m F G')
        (asCoverBaseChange_compat (IsLocalRing.residue O) p m F hF (asResidue_natDegree O hF)
          M G G' hG) ≅
      Ree.ChartImage.closedFibre (asCoverStructure O p m F hF M G G' hG) :=
  asCoverBaseChangeIso (IsLocalRing.residue O) p m F hF (asResidue_natDegree O hF) M G G' hG

theorem asCoverClosedFibreIso_hom :
    (asCoverClosedFibreIso O p m F hF M G G' hG).hom =
      asCoverBaseChangeLift (IsLocalRing.residue O) p m F hF (asResidue_natDegree O hF)
        M G G' hG := rfl

theorem asCoverClosedFibreIso_inclusion :
    (asCoverClosedFibreIso O p m F hF M G G' hG).hom ≫
        Ree.ChartImage.closedFibreInclusion (asCoverStructure O p m F hF M G G' hG) =
      asCoverBaseChangeMap (IsLocalRing.residue O) p m F hF (asResidue_natDegree O hF)
        M G G' hG :=
  asCoverBaseChangeLift_fst _ _ _ _ _ _ _ _ _ _

theorem asCoverClosedFibreIso_structure :
    (asCoverClosedFibreIso O p m F hF M G G' hG).hom ≫
        pullback.snd (asCoverStructure O p m F hF M G G' hG)
          (Spec.map (CommRingCat.ofHom (IsLocalRing.residue O))) =
      asCoverStructure _ p m _ (asResidue_natDegree O hF) M _ _
        (asCoverBaseChange_compat (IsLocalRing.residue O) p m F hF (asResidue_natDegree O hF)
          M G G' hG) :=
  asCoverBaseChangeLift_snd _ _ _ _ _ _ _ _ _ _

theorem asCoverClosedFibreIso_affineChart :
    asCoverAffineChart _ p m _ (asResidue_natDegree O hF) M _ _
          (asCoverBaseChange_compat (IsLocalRing.residue O) p m F hF (asResidue_natDegree O hF)
            M G G' hG) ≫
        (asCoverClosedFibreIso O p m F hF M G G' hG).hom ≫
          Ree.ChartImage.closedFibreInclusion (asCoverStructure O p m F hF M G G' hG) =
      Spec.map (CommRingCat.ofHom (coverABaseChange p G
        (asAffineBaseChange (IsLocalRing.residue O) p F G)
        (asAffineBaseChange (IsLocalRing.residue O) p F) rfl)) ≫
        asCoverAffineChart O p m F hF M G G' hG := by
  rw [asCoverClosedFibreIso_inclusion, asCoverAffineChart_baseChangeMap]

theorem asCoverClosedFibreIso_infinityChart :
    asCoverInfinityChart _ p m _ (asResidue_natDegree O hF) M _ _
          (asCoverBaseChange_compat (IsLocalRing.residue O) p m F hF (asResidue_natDegree O hF)
            M G G' hG) ≫
        (asCoverClosedFibreIso O p m F hF M G G' hG).hom ≫
          Ree.ChartImage.closedFibreInclusion (asCoverStructure O p m F hF M G G' hG) =
      Spec.map (CommRingCat.ofHom (coverBBaseChange p (asInfinityCoordinate O p m F) M G'
        (asInfinityCoordinate _ p m (F.map (IsLocalRing.residue O)))
        (asInfinityBaseChange (IsLocalRing.residue O) p m F G')
        (asInfinityBaseChange (IsLocalRing.residue O) p m F)
        (asInfinityBaseChange_coordinate (IsLocalRing.residue O) p m F) rfl)) ≫
        asCoverInfinityChart O p m F hF M G G' hG := by
  rw [asCoverClosedFibreIso_inclusion, asCoverInfinityChart_baseChangeMap]

/-- The closed-fibre square of `asCover` is cartesian. -/
theorem asCoverClosedFibre_isPullback :
    IsPullback (asCoverBaseChangeMap (IsLocalRing.residue O) p m F hF (asResidue_natDegree O hF)
        M G G' hG)
      (asCoverStructure _ p m _ (asResidue_natDegree O hF) M _ _
        (asCoverBaseChange_compat (IsLocalRing.residue O) p m F hF (asResidue_natDegree O hF)
          M G G' hG))
      (asCoverStructure O p m F hF M G G' hG)
      (Spec.map (CommRingCat.ofHom (IsLocalRing.residue O))) :=
  asCoverBaseChange_isPullback _ _ _ _ _ _ _ _ _ _

end ClosedFibre

end Katz.ComponentModel

#print axioms Katz.ComponentModel.coverBaseChangeMap
#print axioms Katz.ComponentModel.asCoverBaseChangeLift_isIso
#print axioms Katz.ComponentModel.asCoverClosedFibreIso
#print axioms Katz.ComponentModel.asCoverClosedFibreIso_affineChart
#print axioms Katz.ComponentModel.asCoverClosedFibreIso_infinityChart
#print axioms Katz.ComponentModel.asCoverClosedFibre_isPullback
