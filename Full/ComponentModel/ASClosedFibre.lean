/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Full.ComponentModel.ASClosedFibreRings
import Full.ReeChartImage.ProperModelReduction
import Ladic.SchemeBinaryPullback
import Ladic.SchemeBinaryDescent

/-! # Base change and the closed fibre of the Artin–Schreier model

For a ring map `r : O →+* B` (both nontrivial) the square

```
asModel B p m (F.map r) ──asBaseChangeMap──▶ asModel O p m F
        │ asStructure                          │ asStructure
        ▼                                      ▼
     Spec B ─────────── Spec.map r ─────────▶ Spec O
```

is a pullback (`asBaseChange_isPullback`): the comparison map
`asBaseChangeLift : asModel B … ⟶ pullback (asStructure O …) (Spec.map r)` is an
isomorphism. Proof: the chart squares are cartesian (base change of a monogenic
algebra, `asAffineChart_isPushout`), the overlap squares are cartesian
(localisation), hence `asBaseChangeMap` pulls each chart of `asModel O` back to
the corresponding chart of `asModel B` (`binaryGluing_pullback_left/right`), and
being an isomorphism is local on the target (`property_of_binary_pullbacks`).

Specialising to the residue map of a local ring gives the closed fibre:
`closedFibreIso O p m F hF : asModel κ p m F̄ _ ≅ closedFibre (asStructure O p m F hF)`.
-/
noncomputable section
namespace Katz.ComponentModel
open Polynomial Ladic CategoryTheory CategoryTheory.Limits AlgebraicGeometry
set_option autoImplicit false
set_option linter.unusedSectionVars false


/-! ## A chartwise criterion -/

section Criterion
variable {X Y S S' U V : Scheme.{0}} (φ : Y ⟶ X) (sX : X ⟶ S) (sY : Y ⟶ S') (ρ : S' ⟶ S)
  (w : φ ≫ sX = sY ≫ ρ) (cX : U ⟶ X) (cY : V ⟶ Y) (bc : V ⟶ U)

/-- The chart `V` of `Y`, mapped into the pullback of the chart `U` of `X` along the
fibre product `X ×_S S'`. -/
def chartToFibre (h1 : IsPullback cY bc φ cX) :
    V ⟶ pullback cX (pullback.fst sX ρ) :=
  pullback.lift bc (cY ≫ pullback.lift φ sY w) (by
    rw [Category.assoc, pullback.lift_fst]
    exact h1.w.symm)

/-- If the chart `V` of `Y` is the pullback of the chart `U` of `X` along `φ`, and `V` is
the base change of `U` along `ρ`, then over the open `U ×_X (X ×_S S')` the comparison
map `Y ⟶ X ×_S S'` is (the pullback of) an isomorphism. -/
theorem chartToFibre_spec (h1 : IsPullback cY bc φ cX)
    (h2 : IsPullback bc (cY ≫ sY) (cX ≫ sX) ρ) :
    IsPullback cY (chartToFibre φ sX sY ρ w cX cY bc h1) (pullback.lift φ sY w)
        (pullback.snd cX (pullback.fst sX ρ)) ∧
      IsIso (chartToFibre φ sX sY ρ w cX cY bc h1) := by
  set a := chartToFibre φ sX sY ρ w cX cY bc h1
  have ha1 : a ≫ pullback.fst _ _ = bc := pullback.lift_fst _ _ _
  have ha2 : a ≫ pullback.snd _ _ = cY ≫ pullback.lift φ sY w := pullback.lift_snd _ _ _
  have hE : IsPullback (pullback.fst cX (pullback.fst sX ρ))
      (pullback.snd cX (pullback.fst sX ρ) ≫ pullback.snd sX ρ) (cX ≫ sX) ρ :=
    (IsPullback.of_hasPullback cX (pullback.fst sX ρ)).paste_vert
      (IsPullback.of_hasPullback sX ρ)
  refine ⟨?_, ?_⟩
  · refine IsPullback.of_bot ?_ ha2.symm (IsPullback.of_hasPullback cX (pullback.fst sX ρ)).flip
    rw [ha1, pullback.lift_fst]
    exact h1
  · have : a = (h2.isoIsPullback _ _ hE).hom := by
      apply hE.hom_ext
      · rw [ha1, IsPullback.isoIsPullback_hom_fst]
      · rw [IsPullback.isoIsPullback_hom_snd, ← Category.assoc, ha2, Category.assoc,
          pullback.lift_snd]
    rw [this]
    infer_instance

end Criterion

section BaseChange
variable {O B : Type} [CommRing O] [CommRing B] [Nontrivial O] [Nontrivial B] (r : O →+* B)
  (p : ℕ) [Fact p.Prime] (m : ℕ) (F : O[X])
  (hF : F.natDegree ≤ p * m) (hFB : (F.map r).natDegree ≤ p * m)

theorem asToAffine_baseChange :
    asToAffine (O := B) (p := p) (F := F.map r) ≫
        Spec.map (CommRingCat.ofHom (asAffineBaseChange r p F)) =
      Spec.map (CommRingCat.ofHom (asOverlapBaseChange r p F)) ≫
        asToAffine (O := O) (p := p) (F := F) := by
  simp only [asToAffine, ← Spec.map_comp, ← CommRingCat.ofHom_comp, asAffineOverlap_baseChange]

theorem asToInfinity_baseChange :
    asToInfinity hFB ≫ Spec.map (CommRingCat.ofHom (asInfinityBaseChange r p m F)) =
      Spec.map (CommRingCat.ofHom (asOverlapBaseChange r p F)) ≫ asToInfinity hF := by
  simp only [asToInfinity, ← Spec.map_comp, ← CommRingCat.ofHom_comp,
    asInfinityOverlap_baseChange r hF hFB]

/-- **The base-change morphism** `asModel B p m (F.map r) ⟶ asModel O p m F`, chartwise
`Spec` of `asAffineBaseChange`, `asInfinityBaseChange`. -/
def asBaseChangeMap : asModel B p m (F.map r) hFB ⟶ asModel O p m F hF :=
  pushout.desc (Spec.map (CommRingCat.ofHom (asAffineBaseChange r p F)) ≫ asAffineChart O p m F hF)
    (Spec.map (CommRingCat.ofHom (asInfinityBaseChange r p m F)) ≫ asInfinityChart O p m F hF)
    (by
      rw [← Category.assoc, ← Category.assoc, asToAffine_baseChange, asToInfinity_baseChange r p m F hF hFB,
        Category.assoc, Category.assoc, asCharts_agree])

@[reassoc (attr := simp)] theorem asAffineChart_baseChangeMap :
    asAffineChart B p m (F.map r) hFB ≫ asBaseChangeMap r p m F hF hFB =
      Spec.map (CommRingCat.ofHom (asAffineBaseChange r p F)) ≫ asAffineChart O p m F hF :=
  pushout.inl_desc _ _ _

@[reassoc (attr := simp)] theorem asInfinityChart_baseChangeMap :
    asInfinityChart B p m (F.map r) hFB ≫ asBaseChangeMap r p m F hF hFB =
      Spec.map (CommRingCat.ofHom (asInfinityBaseChange r p m F)) ≫ asInfinityChart O p m F hF :=
  pushout.inr_desc _ _ _

theorem asBaseChangeMap_structure :
    asBaseChangeMap r p m F hF hFB ≫ asStructure O p m F hF =
      asStructure B p m (F.map r) hFB ≫ Spec.map (CommRingCat.ofHom r) := by
  apply pushout.hom_ext
  · change asAffineChart B p m (F.map r) hFB ≫ _ ≫ _ = asAffineChart B p m (F.map r) hFB ≫ _ ≫ _
    rw [asAffineChart_baseChangeMap_assoc, asAffineChart_structure, ← Category.assoc,
      asAffineChart_structure]
    simp only [asAffineStructure, ← Spec.map_comp, ← CommRingCat.ofHom_comp,
      asAffineBaseChange_constants]
  · change asInfinityChart B p m (F.map r) hFB ≫ _ ≫ _ = asInfinityChart B p m (F.map r) hFB ≫ _ ≫ _
    rw [asInfinityChart_baseChangeMap_assoc, asInfinityChart_structure, ← Category.assoc,
      asInfinityChart_structure]
    simp only [asInfinityStructure, ← Spec.map_comp, ← CommRingCat.ofHom_comp,
      asInfinityBaseChange_constants]

/-- The comparison map into the fibre product. -/
def asBaseChangeLift :
    asModel B p m (F.map r) hFB ⟶ pullback (asStructure O p m F hF) (Spec.map (CommRingCat.ofHom r)) :=
  pullback.lift _ _ (asBaseChangeMap_structure r p m F hF hFB)

@[reassoc (attr := simp)] theorem asBaseChangeLift_fst :
    asBaseChangeLift r p m F hF hFB ≫ pullback.fst _ _ = asBaseChangeMap r p m F hF hFB :=
  pullback.lift_fst _ _ _

@[reassoc (attr := simp)] theorem asBaseChangeLift_snd :
    asBaseChangeLift r p m F hF hFB ≫ pullback.snd _ _ = asStructure B p m (F.map r) hFB :=
  pullback.lift_snd _ _ _

/-- The affine chart of `asModel B` is the pullback of the affine chart of `asModel O`. -/
theorem asAffineChart_isPullback :
    IsPullback (asAffineChart B p m (F.map r) hFB)
      (Spec.map (CommRingCat.ofHom (asAffineBaseChange r p F)))
      (asBaseChangeMap r p m F hF hFB) (asAffineChart O p m F hF) :=
  binaryGluing_pullback_left _ _ _ _ _ _ _ _ (pushout.inl_desc _ _ _) (pushout.inr_desc _ _ _)
    (isPullback_SpecMap_of_isPushout _ _ _ _ (asInfinityOverlap_isPushout r hF hFB))

/-- The infinity chart of `asModel B` is the pullback of the infinity chart of `asModel O`. -/
theorem asInfinityChart_isPullback :
    IsPullback (asInfinityChart B p m (F.map r) hFB)
      (Spec.map (CommRingCat.ofHom (asInfinityBaseChange r p m F)))
      (asBaseChangeMap r p m F hF hFB) (asInfinityChart O p m F hF) :=
  binaryGluing_pullback_right _ _ _ _ _ _ _ _ (pushout.inl_desc _ _ _) (pushout.inr_desc _ _ _)
    (isPullback_SpecMap_of_isPushout _ _ _ _ (asAffineOverlap_isPushout r (p := p) (F := F)))

/-- **Base change of the Artin–Schreier model**: the comparison map is an isomorphism. -/
instance asBaseChangeLift_isIso : IsIso (asBaseChangeLift r p m F hF hFB) := by
  set φ := asBaseChangeMap r p m F hF hFB
  set sX := asStructure O p m F hF
  set sY := asStructure B p m (F.map r) hFB
  set ρ := Spec.map (CommRingCat.ofHom r)
  have w := asBaseChangeMap_structure r p m F hF hFB
  have hA2 : IsPullback (Spec.map (CommRingCat.ofHom (asAffineBaseChange r p F)))
      (asAffineChart B p m (F.map r) hFB ≫ sY) (asAffineChart O p m F hF ≫ sX) ρ := by
    rw [asAffineChart_structure, asAffineChart_structure]
    exact (isPullback_SpecMap_of_isPushout _ _ _ _ (asAffineChart_isPushout r (p := p) (F := F))).flip
  have hI2 : IsPullback (Spec.map (CommRingCat.ofHom (asInfinityBaseChange r p m F)))
      (asInfinityChart B p m (F.map r) hFB ≫ sY) (asInfinityChart O p m F hF ≫ sX) ρ := by
    rw [asInfinityChart_structure, asInfinityChart_structure]
    exact (isPullback_SpecMap_of_isPushout _ _ _ _ (asInfinityChart_isPushout r (p := p) (m := m) (F := F))).flip
  obtain ⟨hl, ha⟩ := chartToFibre_spec φ sX sY ρ w _ _ _
    (asAffineChart_isPullback r p m F hF hFB) hA2
  obtain ⟨hr, hb⟩ := chartToFibre_spec φ sX sY ρ w _ _ _
    (asInfinityChart_isPullback r p m F hF hFB) hI2
  have cover : ∀ z : (pullback sX ρ : Scheme),
      (∃ x, pullback.snd (asAffineChart O p m F hF) (pullback.fst sX ρ) x = z) ∨
        (∃ y, pullback.snd (asInfinityChart O p m F hF) (pullback.fst sX ρ) y = z) := by
    intro z
    rcases asCharts_cover O p m F hF (pullback.fst sX ρ z) with ⟨x, hx⟩ | ⟨y, hy⟩
    · obtain ⟨e, -, he⟩ := Scheme.Pullback.exists_preimage_pullback x z hx
      exact Or.inl ⟨e, he⟩
    · obtain ⟨e, -, he⟩ := Scheme.Pullback.exists_preimage_pullback y z hy
      exact Or.inr ⟨e, he⟩
  exact property_of_binary_pullbacks (MorphismProperty.isomorphisms Scheme) _ _ cover
    (asBaseChangeLift r p m F hF hFB) _ _ _ _ hl hr ha hb

/-- **`asModel B p m (F.map r) ≅ asModel O p m F ×_{Spec O} Spec B`.** -/
def asBaseChangeIso :
    asModel B p m (F.map r) hFB ≅ pullback (asStructure O p m F hF) (Spec.map (CommRingCat.ofHom r)) :=
  asIso (asBaseChangeLift r p m F hF hFB)

/-- The base-change square of the Artin–Schreier model is cartesian. -/
theorem asBaseChange_isPullback :
    IsPullback (asBaseChangeMap r p m F hF hFB) (asStructure B p m (F.map r) hFB)
      (asStructure O p m F hF) (Spec.map (CommRingCat.ofHom r)) :=
  IsPullback.of_iso_pullback ⟨asBaseChangeMap_structure r p m F hF hFB⟩
    (asBaseChangeIso r p m F hF hFB) (asBaseChangeLift_fst r p m F hF hFB)
    (asBaseChangeLift_snd r p m F hF hFB)

end BaseChange

/-! ## The closed fibre over a local ring -/

section ClosedFibre
variable (O : Type) [CommRing O] [IsLocalRing O] (p : ℕ) [Fact p.Prime] (m : ℕ) (F : O[X])

theorem asResidue_natDegree {F : O[X]} {p m : ℕ} (hF : F.natDegree ≤ p * m) :
    (F.map (IsLocalRing.residue O)).natDegree ≤ p * m :=
  (natDegree_map_le).trans hF

/-- **The closed fibre of the Artin–Schreier model is the Artin–Schreier model of the
reduction**: `asModel κ p m F̄ ≅ closedFibre (asStructure O p m F hF)`. -/
def closedFibreIso (hF : F.natDegree ≤ p * m) :
    asModel (IsLocalRing.ResidueField O) p m (F.map (IsLocalRing.residue O))
        (asResidue_natDegree O hF) ≅ Ree.ChartImage.closedFibre (asStructure O p m F hF) :=
  asBaseChangeIso (IsLocalRing.residue O) p m F hF (asResidue_natDegree O hF)

theorem closedFibreIso_hom (hF : F.natDegree ≤ p * m) :
    (closedFibreIso O p m F hF).hom =
      asBaseChangeLift (IsLocalRing.residue O) p m F hF (asResidue_natDegree O hF) := rfl

/-- `ν = iso.hom ≫ closedFibreInclusion` is the base-change morphism. -/
theorem closedFibreIso_inclusion (hF : F.natDegree ≤ p * m) :
    (closedFibreIso O p m F hF).hom ≫ Ree.ChartImage.closedFibreInclusion (asStructure O p m F hF) =
      asBaseChangeMap (IsLocalRing.residue O) p m F hF (asResidue_natDegree O hF) :=
  asBaseChangeLift_fst _ _ _ _ _ _

/-- Over `Spec κ`. -/
theorem closedFibreIso_structure (hF : F.natDegree ≤ p * m) :
    (closedFibreIso O p m F hF).hom ≫
        pullback.snd (asStructure O p m F hF)
          (Spec.map (CommRingCat.ofHom (IsLocalRing.residue O))) =
      asStructure _ p m _ (asResidue_natDegree O hF) :=
  asBaseChangeLift_snd _ _ _ _ _ _

/-- Affine-chart compatibility. -/
theorem closedFibreIso_affineChart (hF : F.natDegree ≤ p * m) :
    asAffineChart (IsLocalRing.ResidueField O) p m (F.map (IsLocalRing.residue O))
          (asResidue_natDegree O hF) ≫ (closedFibreIso O p m F hF).hom ≫
        Ree.ChartImage.closedFibreInclusion (asStructure O p m F hF) =
      Spec.map (CommRingCat.ofHom (asAffineBaseChange (IsLocalRing.residue O) p F)) ≫
        asAffineChart O p m F hF := by
  rw [closedFibreIso_inclusion, asAffineChart_baseChangeMap]

/-- Infinity-chart compatibility. -/
theorem closedFibreIso_infinityChart (hF : F.natDegree ≤ p * m) :
    asInfinityChart (IsLocalRing.ResidueField O) p m (F.map (IsLocalRing.residue O))
          (asResidue_natDegree O hF) ≫ (closedFibreIso O p m F hF).hom ≫
        Ree.ChartImage.closedFibreInclusion (asStructure O p m F hF) =
      Spec.map (CommRingCat.ofHom (asInfinityBaseChange (IsLocalRing.residue O) p m F)) ≫
        asInfinityChart O p m F hF := by
  rw [closedFibreIso_inclusion, asInfinityChart_baseChangeMap]

/-- The closed fibre square is cartesian. -/
theorem closedFibre_isPullback (hF : F.natDegree ≤ p * m) :
    IsPullback (asBaseChangeMap (IsLocalRing.residue O) p m F hF (asResidue_natDegree O hF))
      (asStructure _ p m _ (asResidue_natDegree O hF)) (asStructure O p m F hF)
      (Spec.map (CommRingCat.ofHom (IsLocalRing.residue O))) :=
  asBaseChange_isPullback _ _ _ _ _ _

end ClosedFibre

end Katz.ComponentModel

#print axioms Katz.ComponentModel.asBaseChangeLift_isIso
#print axioms Katz.ComponentModel.closedFibreIso
#print axioms Katz.ComponentModel.closedFibreIso_affineChart
#print axioms Katz.ComponentModel.closedFibreIso_infinityChart
#print axioms Katz.ComponentModel.closedFibre_isPullback
