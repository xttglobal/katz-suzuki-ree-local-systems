/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Full.ComponentModel.ResidueIdentify
import Full.ComponentModel.ASCoverClosedFibre
import Full.ComponentModel.SuzukiCover

/-! # Closed fibre of `asCover` over a field identified with the residue field

As `ResidueIdentify.lean`, for the second level: with `e : κ ≃+* k`, `F₂ = F.map (residueMap e)`
(`hF₂`), and `G₂`, `G'₂` the images of `G`, `G'` (`hGG`, `hGG'`),

  `residueIdentifyCoverIso : asCover k p m F₂ h₂ M G₂ G'₂ hG₂ ≅ closedFibre (asCoverStructure O …)`.

Also the base change of the Witt parameters: `wittCoverG_baseChangeTo`,
`wittCoverG'_baseChangeTo` (`wittCoverG F₀ F₁ ↦ wittCoverG F̄₀ F̄₁`, same for `G'`).
-/
noncomputable section
namespace Katz.ComponentModel
open Polynomial Ladic CategoryTheory CategoryTheory.Limits AlgebraicGeometry
set_option autoImplicit false
set_option linter.unusedSectionVars false

section Generic
variable {O : Type} [CommRing O] [IsLocalRing O] {k : Type} [Field k]
  (e : IsLocalRing.ResidueField O ≃+* k) (p : ℕ) [Fact p.Prime] (m : ℕ) (F : O[X])
  (hF : F.natDegree ≤ p * m) (M : ℕ) (G : asAffineRing O p F) (G' : asInfinityRing O p m F)
  (hG : asInfinityOverlap hF G' =
    asInfinityOverlap hF (asInfinityCoordinate O p m F) ^ (p * M) * asAffineOverlap G)
  (F₂ : k[X]) (hF₂ : F.map (residueMap e) = F₂) (h₂ : F₂.natDegree ≤ p * m)
  (G₂ : asAffineRing k p F₂) (G'₂ : asInfinityRing k p m F₂)
  (hG₂ : asInfinityOverlap h₂ G'₂ =
    asInfinityOverlap h₂ (asInfinityCoordinate k p m F₂) ^ (p * M) * asAffineOverlap G₂)
  (hGG : asAffineBaseChangeTo e p F F₂ hF₂ G = G₂)
  (hGG' : asInfinityBaseChangeTo e p m F F₂ hF₂ G' = G'₂)

theorem asInfinityBaseChangeTo_coordinate :
    asInfinityBaseChangeTo e p m F F₂ hF₂ (asInfinityCoordinate O p m F) =
      asInfinityCoordinate k p m F₂ := by
  change rootMap _ _ _ _ (AdjoinRoot.of _ X) = AdjoinRoot.of _ X
  rw [rootMap_of]
  simp

include hGG hGG' in
/-- The morphism `asCover k … ⟶ asCover O …`. -/
def residueIdentifyCoverMap :
    asCover k p m F₂ h₂ M G₂ G'₂ hG₂ ⟶ asCover O p m F hF M G G' hG := by
  subst hF₂ hGG hGG'
  exact asCoverBaseChangeMap (residueMap e) p m F hF h₂ M G G' hG

theorem asCoverAffineChart_residueIdentifyCoverMap :
    asCoverAffineChart k p m F₂ h₂ M G₂ G'₂ hG₂ ≫
        residueIdentifyCoverMap e p m F hF M G G' hG F₂ hF₂ h₂ G₂ G'₂ hG₂ hGG hGG' =
      Spec.map (CommRingCat.ofHom (coverABaseChange p G G₂ (asAffineBaseChangeTo e p F F₂ hF₂) hGG)) ≫
        asCoverAffineChart O p m F hF M G G' hG := by
  subst hF₂ hGG hGG'
  exact asCoverAffineChart_baseChangeMap (residueMap e) p m F hF h₂ M G G' hG

theorem asCoverInfinityChart_residueIdentifyCoverMap :
    asCoverInfinityChart k p m F₂ h₂ M G₂ G'₂ hG₂ ≫
        residueIdentifyCoverMap e p m F hF M G G' hG F₂ hF₂ h₂ G₂ G'₂ hG₂ hGG hGG' =
      Spec.map (CommRingCat.ofHom (coverBBaseChange p (asInfinityCoordinate O p m F) M G'
        (asInfinityCoordinate k p m F₂) G'₂ (asInfinityBaseChangeTo e p m F F₂ hF₂)
        (asInfinityBaseChangeTo_coordinate e p m F F₂ hF₂) hGG')) ≫
        asCoverInfinityChart O p m F hF M G G' hG := by
  subst hF₂ hGG hGG'
  exact asCoverInfinityChart_baseChangeMap (residueMap e) p m F hF h₂ M G G' hG

theorem residueIdentifyCover_isPullback :
    IsPullback (residueIdentifyCoverMap e p m F hF M G G' hG F₂ hF₂ h₂ G₂ G'₂ hG₂ hGG hGG')
      (asCoverStructure k p m F₂ h₂ M G₂ G'₂ hG₂ ≫
        Spec.map (CommRingCat.ofHom (e : IsLocalRing.ResidueField O →+* k)))
      (asCoverStructure O p m F hF M G G' hG)
      (Spec.map (CommRingCat.ofHom (IsLocalRing.residue O))) := by
  subst hF₂ hGG hGG'
  refine (asCoverBaseChange_isPullback (residueMap e) p m F hF h₂ M G G' hG).of_iso
    (Iso.refl _) (Iso.refl _) (Scheme.Spec.mapIso e.toCommRingCatIso.op) (Iso.refl _) ?_ ?_ ?_ ?_
  · rw [Iso.refl_hom, Iso.refl_hom, Category.comp_id]
    exact (Category.id_comp _).symm
  · rw [Iso.refl_hom]
    exact (Category.id_comp _).symm
  · rw [Iso.refl_hom, Iso.refl_hom, Category.comp_id, Category.id_comp]
  · simp only [Iso.refl_hom, Category.comp_id]
    change _ = Spec.map (CommRingCat.ofHom (e : IsLocalRing.ResidueField O →+* k)) ≫ _
    rw [← Spec.map_comp, ← CommRingCat.ofHom_comp]
    rfl

/-- **`asCover k … ≅ closedFibre (asCoverStructure O …)`.** -/
def residueIdentifyCoverIso :
    asCover k p m F₂ h₂ M G₂ G'₂ hG₂ ≅
      Ree.ChartImage.closedFibre (asCoverStructure O p m F hF M G G' hG) :=
  (residueIdentifyCover_isPullback e p m F hF M G G' hG F₂ hF₂ h₂ G₂ G'₂ hG₂ hGG hGG').isoPullback

theorem residueIdentifyCoverIso_inclusion :
    (residueIdentifyCoverIso e p m F hF M G G' hG F₂ hF₂ h₂ G₂ G'₂ hG₂ hGG hGG').hom ≫
        Ree.ChartImage.closedFibreInclusion (asCoverStructure O p m F hF M G G' hG) =
      residueIdentifyCoverMap e p m F hF M G G' hG F₂ hF₂ h₂ G₂ G'₂ hG₂ hGG hGG' :=
  IsPullback.isoPullback_hom_fst _

theorem residueIdentifyCoverIso_structure :
    (residueIdentifyCoverIso e p m F hF M G G' hG F₂ hF₂ h₂ G₂ G'₂ hG₂ hGG hGG').hom ≫
        pullback.snd (asCoverStructure O p m F hF M G G' hG)
          (Spec.map (CommRingCat.ofHom (IsLocalRing.residue O))) =
      asCoverStructure k p m F₂ h₂ M G₂ G'₂ hG₂ ≫
        Spec.map (CommRingCat.ofHom (e : IsLocalRing.ResidueField O →+* k)) :=
  IsPullback.isoPullback_hom_snd _

theorem residueIdentifyCoverIso_affineChart :
    asCoverAffineChart k p m F₂ h₂ M G₂ G'₂ hG₂ ≫
        (residueIdentifyCoverIso e p m F hF M G G' hG F₂ hF₂ h₂ G₂ G'₂ hG₂ hGG hGG').hom ≫
          Ree.ChartImage.closedFibreInclusion (asCoverStructure O p m F hF M G G' hG) =
      Spec.map (CommRingCat.ofHom (coverABaseChange p G G₂ (asAffineBaseChangeTo e p F F₂ hF₂) hGG)) ≫
        asCoverAffineChart O p m F hF M G G' hG := by
  rw [residueIdentifyCoverIso_inclusion, asCoverAffineChart_residueIdentifyCoverMap]

theorem residueIdentifyCoverIso_infinityChart :
    asCoverInfinityChart k p m F₂ h₂ M G₂ G'₂ hG₂ ≫
        (residueIdentifyCoverIso e p m F hF M G G' hG F₂ hF₂ h₂ G₂ G'₂ hG₂ hGG hGG').hom ≫
          Ree.ChartImage.closedFibreInclusion (asCoverStructure O p m F hF M G G' hG) =
      Spec.map (CommRingCat.ofHom (coverBBaseChange p (asInfinityCoordinate O p m F) M G'
        (asInfinityCoordinate k p m F₂) G'₂ (asInfinityBaseChangeTo e p m F F₂ hF₂)
        (asInfinityBaseChangeTo_coordinate e p m F F₂ hF₂) hGG')) ≫
        asCoverInfinityChart O p m F hF M G G' hG := by
  rw [residueIdentifyCoverIso_inclusion, asCoverInfinityChart_residueIdentifyCoverMap]

end Generic

/-! ## Base change of the Witt parameters -/

section Witt
variable {O : Type} [CommRing O] [IsLocalRing O] {k : Type} [Field k]
  (e : IsLocalRing.ResidueField O ≃+* k) (m M : ℕ) (F₀ F₁ : O[X]) (F₂ F₃ : k[X])
  (hF₂ : F₀.map (residueMap e) = F₂) (hF₃ : F₁.map (residueMap e) = F₃)

theorem asAffineBaseChangeTo_algebraMap (q : O[X]) :
    asAffineBaseChangeTo e 2 F₀ F₂ hF₂ (algebraMap O[X] _ q) =
      algebraMap k[X] (asAffineRing k 2 F₂) (q.map (residueMap e)) :=
  rootMap_of _ _ _ _ _

theorem asAffineBaseChangeTo_root :
    asAffineBaseChangeTo e 2 F₀ F₂ hF₂ (AdjoinRoot.root _) = AdjoinRoot.root _ :=
  rootMap_root _ _ _ _

theorem asInfinityBaseChangeTo_algebraMap (q : O[X]) :
    asInfinityBaseChangeTo e 2 m F₀ F₂ hF₂ (algebraMap O[X] _ q) =
      algebraMap k[X] (asInfinityRing k 2 m F₂) (q.map (residueMap e)) :=
  rootMap_of _ _ _ _ _

theorem asInfinityBaseChangeTo_root :
    asInfinityBaseChangeTo e 2 m F₀ F₂ hF₂ (AdjoinRoot.root _) = AdjoinRoot.root _ :=
  rootMap_root _ _ _ _

include hF₃ in
theorem wittCoverG_baseChangeTo :
    asAffineBaseChangeTo e 2 F₀ F₂ hF₂ (wittCoverG F₀ F₁) = wittCoverG F₂ F₃ := by
  subst hF₃
  simp only [wittCoverG, map_sub, map_pow, asAffineBaseChangeTo_algebraMap,
    asAffineBaseChangeTo_root]

include hF₃ in
theorem wittCoverG'_baseChangeTo :
    asInfinityBaseChangeTo e 2 m F₀ F₂ hF₂ (wittCoverG' m M F₀ F₁) = wittCoverG' m M F₂ F₃ := by
  subst hF₃
  simp only [wittCoverG', map_sub, map_mul, map_pow, asInfinityBaseChangeTo_algebraMap,
    asInfinityBaseChangeTo_root, Polynomial.reflect_map, Polynomial.map_pow, Polynomial.map_X]

end Witt

end Katz.ComponentModel
