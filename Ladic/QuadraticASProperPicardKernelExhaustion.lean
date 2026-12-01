/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Ladic.QuadraticASProperInfinityCartier
import Ladic.QuadraticASProperPicardRestriction
import Ladic.NativeGeometricLinePointFrame
import Ladic.NativeOverLineFrameTransition
import Ladic.OpenChartRankOne
import Ladic.NativeOverNormalizedPositiveFrameSection
import Ladic.NativeTensorInverseFrameNormalization
import Ladic.NativeOverFrameCartierPowerClass
import Mathlib.Algebra.Group.Subgroup.ZPowers.Basic

/- Full exhaustion of the same proper Gaussian Picard restriction kernel.
Unit frames, the infinity Cartier equation, the DVR unit normalization,
and signed sections are constructed. The zero ideal calculation
identifies every kernel class with an integer power of the infinity line.
No kernel or degree-zero hypothesis is assumed. -/
noncomputable section
namespace Ladic.GaussianProper
open CategoryTheory AlgebraicGeometry TopologicalSpace
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true
variable {K : Type} [Field K] [CharP K 3]

theorem picardRestriction_line_zero_iff
    (M : NativeGeometricLine (curve (K := K))) :
    picardRestriction (nativeGeometricPicardMk _ M) = 0 ↔
    Nonempty (((Scheme.Modules.pullback (affineInclusion (K := K))).obj M.val) ≅
      (nativeGeometricLineUnit (affine (K := K))).val) := by
  rw [picardRestriction_zero_iff, nativeGeometricPicardPullback_mk]
  exact nativeGeometricPicardMk_eq_iff _ _ _

theorem infinityRestriction_zsmul_zero (m : ℤ) :
    picardRestriction (m • nativeGeometricPicardMk (curve (K := K)) infinityLine) = 0 := by
  rw [map_zsmul]
  have hz : picardRestriction (nativeGeometricPicardMk (curve (K := K)) infinityLine) = 0 :=
    (picardRestriction_zero_iff _).mpr infinityLine_affine_zero
  rw [hz, smul_zero]

theorem affineInfinityNeighborhood_cover 
    (U : (curve (K := K) ).Opens)
    (hU : infinityPoint  ∈ U) :
    (affineInclusion (K := K) ).opensRange ⊔ U = ⊤ := by
  apply top_le_iff.mp
  intro y _
  change y ∈ (affineInclusion (K := K) ).opensRange ∨ y ∈ U
  by_cases hy : y ∈ Set.range (affineInclusion (K := K) )
  · exact Or.inl hy
  · exact Or.inr ((curve_eq_infinity_of_not_affine (K := K)  y hy).symm ▸ hU)

theorem picardKernel_frames 
    (x : NativeGeometricPicard (curve (K := K) ))
    (hx : picardRestriction  x = 0) :
    ∃ L : NativeGeometricLine (curve (K := K) ),
      nativeGeometricPicardMk (curve ) L = x ∧
      Nonempty (L.val.restrict (affineInclusion ) ≅
        SheafOfModules.unit (affine ).ringCatSheaf) ∧
      ∃ U : (curve (K := K) ).affineOpens,
        infinityPoint  ∈ U.1 ∧
        Nonempty (L.val.over U.1 ≅
          SheafOfModules.unit ((curve ).ringCatSheaf.over U.1)) := by
  obtain ⟨L, hL⟩ := Quotient.exists_rep x
  have hclass : nativeGeometricPicardMk (curve (K := K) ) L = x := hL
  have hz : picardRestriction 
      (nativeGeometricPicardMk (curve (K := K) ) L) = 0 := by
    rw [hclass]
    exact hx
  obtain ⟨e⟩ := (picardRestriction_line_zero_iff (K := K)  L).mp hz
  let j := affineInclusion (K := K) 
  letI : IsOpenImmersion j := inferInstance
  let eA : L.val.restrict j ≅ SheafOfModules.unit (affine ).ringCatSheaf :=
    (Scheme.Modules.restrictFunctorIsoPullback j).app L.val ≪≫ e
  obtain ⟨U, hU, hframe⟩ :=
    nativeGeometricLine_affinePointFrame L (infinityPoint (K := K) )
  exact ⟨L, hclass, ⟨eA⟩, U, hU, hframe⟩

theorem picardKernel_overlapFrames 
    (x : NativeGeometricPicard (curve (K := K) ))
    (hx : picardRestriction  x = 0) :
    ∃ L : NativeGeometricLine (curve (K := K) ),
      nativeGeometricPicardMk (curve ) L = x ∧
      ∃ U : (curve (K := K) ).affineOpens,
        infinityPoint  ∈ U.1 ∧
        let A := (affineInclusion (K := K) ) ''ᵁ ⊤
        let W := A ⊓ U.1
        Nonempty W ∧
        Nonempty (L.val.over A ≅
          SheafOfModules.unit ((curve ).ringCatSheaf.over A)) ∧
        Nonempty (L.val.over U.1 ≅
          SheafOfModules.unit ((curve ).ringCatSheaf.over U.1)) ∧
        Nonempty (L.val.over W ≅
          SheafOfModules.unit ((curve ).ringCatSheaf.over W)) := by
  obtain ⟨L, hL, ⟨e⟩, U, hU, ⟨eU⟩⟩ :=
    picardKernel_frames (K := K)  x hx
  let j := affineInclusion (K := K) 
  letI : IsOpenImmersion j := inferInstance
  let A := j ''ᵁ ⊤
  let W := A ⊓ U.1
  let eA := schemeModuleOverUnitIso L.val A (openChartImageUnitIso j L.val e)
  have hA : (A : Set (curve (K := K) )).Nonempty := by
    haveI : Nonempty (affine (K := K) ) := by
      change Nonempty (Spec (CommRingCat.of (AffineAlgebra K)))
      infer_instance
    obtain ⟨y⟩ := (inferInstance : Nonempty (affine (K := K) ))
    exact ⟨j y, ⟨y, trivial, rfl⟩⟩
  have hW : (W : Set (curve (K := K) )).Nonempty :=
    nonempty_preirreducible_inter A.isOpen U.1.isOpen hA ⟨_, hU⟩
  obtain ⟨y, hy⟩ := hW
  exact ⟨L, hL, U, hU, ⟨⟨y, hy⟩⟩, ⟨eA⟩, ⟨eU⟩,
    ⟨localLineRefinementIso L.val (homOfLE (inf_le_left : W ≤ A)) eA⟩⟩

theorem picardKernel_signedSection 
    (x : NativeGeometricPicard (curve (K := K) ))
    (hx : picardRestriction  x = 0) :
    ∃ L : NativeGeometricLine (curve (K := K) ),
      nativeGeometricPicardMk (curve ) L = x ∧
      ∃ B : (curve (K := K) ).affineOpens,
        infinityPoint  ∈ B.1 ∧
        ∃ (eA : L.val.over ((affineInclusion ) ''ᵁ ⊤) ≅
            SheafOfModules.unit ((curve ).ringCatSheaf.over
              ((affineInclusion ) ''ᵁ ⊤)))
          (eB : L.val.over B.1 ≅
            SheafOfModules.unit ((curve ).ringCatSheaf.over B.1))
          (eNA : (nativeGeometricLineInverse (curve ) L).val.over
            ((affineInclusion ) ''ᵁ ⊤) ≅
            SheafOfModules.unit ((curve ).ringCatSheaf.over
              ((affineInclusion ) ''ᵁ ⊤)))
          (eNB : (nativeGeometricLineInverse (curve ) L).val.over B.1 ≅
            SheafOfModules.unit ((curve ).ringCatSheaf.over B.1))
          (g v w : Γ(curve , B.1)) (k : ℤ),
          IsUnit v ∧ IsUnit w ∧
          (infinityIdeal ).ideal B = Ideal.span {g} ∧
          ((∃ s : Γ(L.val, ⊤), Mono (nativeGlobalSectionUnitMap L.val s) ∧
            nativeOverUnitEndomorphismCoefficient ((affineInclusion ) ''ᵁ ⊤)
              ((nativeGlobalSectionUnitMap L.val s).over
                ((affineInclusion ) ''ᵁ ⊤) ≫ eA.hom) = 1 ∧
            nativeOverUnitEndomorphismCoefficient B.1
              ((nativeGlobalSectionUnitMap L.val s).over B.1 ≫ eB.hom) =
                v * g ^ k.toNat) ∨
           (∃ s : Γ((nativeGeometricLineInverse (curve ) L).val, ⊤),
            Mono (nativeGlobalSectionUnitMap
              (nativeGeometricLineInverse (curve ) L).val s) ∧
            nativeOverUnitEndomorphismCoefficient ((affineInclusion ) ''ᵁ ⊤)
              ((nativeGlobalSectionUnitMap
                (nativeGeometricLineInverse (curve ) L).val s).over
                ((affineInclusion ) ''ᵁ ⊤) ≫ eNA.hom) = 1 ∧
            nativeOverUnitEndomorphismCoefficient B.1
              ((nativeGlobalSectionUnitMap
                (nativeGeometricLineInverse (curve ) L).val s).over B.1 ≫
                  eNB.hom) = w * g ^ (-k).toNat)) := by
  obtain ⟨L, hL, U, hU, hW, ⟨eA⟩, ⟨eU⟩, _⟩ :=
    picardKernel_overlapFrames (K := K)  x hx
  let X := curve (K := K) 
  let A : X.Opens := (affineInclusion (K := K) ) ''ᵁ ⊤
  let W : X.Opens := A ⊓ U.1
  letI : Nonempty W := hW
  letI : Nonempty A := ⟨⟨(Classical.choice hW).1, (Classical.choice hW).2.1⟩⟩
  letI : Nonempty U.1 := ⟨⟨infinityPoint , hU⟩⟩
  let eW := (localLineRefinementIso L.val (homOfLE (inf_le_left : W ≤ A)) eA).symm ≪≫
    localLineRefinementIso L.val (homOfLE (inf_le_right : W ≤ U.1)) eU
  let c : Γ(X, W) := nativeOverUnitEndomorphismCoefficient W eW.hom
  have hcUnit : IsUnit c := nativeOverUnitIsoCoefficient_isUnit W eW
  have hc : X.germToFunctionField W c ≠ 0 :=
    (hcUnit.map (X.germToFunctionField W).hom).ne_zero
  obtain ⟨G, hG, g, hg, hIg, k, V, hV, v, hv, hn⟩ :=
    cartierTransition_normalization (K := K) 
      (X.germToFunctionField W c) hc
  letI : Nonempty G.1 := ⟨⟨infinityPoint , hG⟩⟩
  letI : Nonempty V := ⟨⟨infinityPoint , hV⟩⟩
  have hn' : X.germToFunctionField W c =
      X.germToFunctionField V v * (X.germToFunctionField G.1 g) ^ k := by
    simpa only [Scheme.algebraMap_germ_eq_germToFunctionField] using hn
  obtain ⟨B, hB, hxB, hsub⟩ :=
    exists_isAffineOpen_mem_and_subset (show infinityPoint  ∈
      U.1 ⊓ G.1 ⊓ V from ⟨⟨hU, hG⟩, hV⟩)
  let Baff : X.affineOpens := ⟨B, hB⟩
  have hBU : B ≤ U.1 := hsub.trans (inf_le_left.trans inf_le_left)
  have hBG : B ≤ G.1 := hsub.trans (inf_le_left.trans inf_le_right)
  have hBV : B ≤ V := hsub.trans inf_le_right
  letI : Nonempty B := ⟨⟨infinityPoint , hxB⟩⟩
  have hAB : (A ⊓ B : Set X).Nonempty :=
    nonempty_preirreducible_inter A.isOpen B.isOpen
      ⟨(Classical.choice (inferInstance : Nonempty A)).1,
        (Classical.choice (inferInstance : Nonempty A)).2⟩ ⟨_, hxB⟩
  letI : Nonempty (A ⊓ B : X.Opens) := ⟨⟨hAB.choose, hAB.choose_spec⟩⟩
  let eB := localLineRefinementIso L.val (homOfLE hBU) eU
  let gB := X.presheaf.map (homOfLE hBG).op g
  let vB := X.presheaf.map (homOfLE hBV).op v
  have hIB : (infinityIdeal ).ideal Baff = Ideal.span {gB} := by
    rw [← (infinityIdeal ).map_ideal (U := Baff) (V := G) hBG,
      hIg, Ideal.map_span, Set.image_singleton]
    rfl
  let N := (nativeGeometricLineInverse X L).val
  let P := nativeGeometricLineInverseTensorIso X L
  let eNA := nativeTensorInverseFrame L.val N A P eA
  let eNU := nativeTensorInverseFrame L.val N U.1 P eU
  let eNB := localLineRefinementIso N (homOfLE hBU) eNU
  let w : Γ(X, V) := ((hv.unit⁻¹ : Γ(X, V)ˣ) : Γ(X, V))
  let wB := X.presheaf.map (homOfLE hBV).op w
  have hw : IsUnit w := (hv.unit⁻¹).isUnit
  have cover : A ⊔ B = ⊤ := by
    simpa only [A, Scheme.Hom.image_top_eq_opensRange] using
      affineInfinityNeighborhood_cover (K := K)  B hxB
  refine ⟨L, hL, Baff, hxB, eA, eB, eNA, eNB, gB, vB, wB, k,
    hv.map (X.presheaf.map (homOfLE hBV).op).hom,
    hw.map (X.presheaf.map (homOfLE hBV).op).hom, hIB, ?_⟩
  by_cases hk : 0 ≤ k
  · left
    have hnNat : X.germToFunctionField W c =
        X.germToFunctionField V v * (X.germToFunctionField G.1 g) ^ (k.toNat : ℤ) := by
      simpa only [Int.toNat_of_nonneg hk] using hn'
    exact nativeOverFrames_normalizedPositiveSection L.val A U.1 G.1 V eA eU B
      hBU hBG hBV cover g (nonZeroDivisors.ne_zero hg) v hv k.toNat hnNat
  · right
    have hkn : 0 ≤ -k := neg_nonneg.mpr (le_of_lt (lt_of_not_ge hk))
    have hnInv := nativeTensorInverseFrameTransition_normalization L.val N P
      (homOfLE (inf_le_left : W ≤ A)) (homOfLE (inf_le_right : W ≤ U.1))
      eA eU g v hv k hn'
    have hnNat : X.germToFunctionField W
        (nativeOverUnitEndomorphismCoefficient W
          ((localLineRefinementIso N (homOfLE inf_le_left) eNA).inv ≫
            (localLineRefinementIso N (homOfLE inf_le_right) eNU).hom)) =
        X.germToFunctionField V w *
          (X.germToFunctionField G.1 g) ^ ((-k).toNat : ℤ) := by
      simpa only [Int.toNat_of_nonneg hkn] using hnInv
    exact nativeOverFrames_normalizedPositiveSection N A U.1 G.1 V eNA eNU B
      hBU hBG hBV cover g (nonZeroDivisors.ne_zero hg) w hw (-k).toNat hnNat

theorem picardKernel_integer_class 
    (x : NativeGeometricPicard (curve (K := K) ))
    (hx : picardRestriction  x = 0) :
    ∃ k : ℤ, x = k • nativeGeometricPicardMk (curve )
      (infinityLine ) := by
  obtain ⟨L, hL, B, hB, eA, eB, eNA, eNB, g, v, w, k, hv, hw, hI, hs⟩ :=
    picardKernel_signedSection (K := K)  x hx
  let X := curve (K := K) 
  let j := affineInclusion (K := K) 
  letI : IsOpenImmersion j := inferInstance
  letI : IsAffine (affine (K := K) ) := by
    change IsAffine (Spec (CommRingCat.of (AffineAlgebra K)))
    infer_instance
  let A : X.affineOpens := ⟨j ''ᵁ ⊤, (isAffineOpen_top (affine (K := K) )).image_of_isOpenImmersion j⟩
  let D := infinityCartier (K := K) 
  have cover : A.1 ⊔ B.1 = ⊤ := by
    simpa only [A, Scheme.Hom.image_top_eq_opensRange] using
      affineInfinityNeighborhood_cover (K := K)  B.1 hB
  have hA : ∀ y : A.1, idealSheafStalk D.idealSheaf y.1 = ⊤ := by
    intro y
    apply not_not.mp
    intro hy
    have hs := (idealSheaf_support_iff_stalk_ne_top D.idealSheaf y.1).mpr hy
    change y.1 ∈ (↑(infinityIdeal (K := K) ).support : Set X) at hs
    rw [infinityIdeal_support, Set.mem_singleton_iff] at hs
    have ha : y.1 ∈ Set.range j := by
      rcases y.2 with ⟨z, _, hz⟩
      exact ⟨z, hz⟩
    exact infinityPoint_not_mem_affine  (hs ▸ ha)
  rcases hs with ⟨s, hm, cA, cB⟩ | ⟨s, hm, cA, cB⟩
  · letI : Mono (nativeGlobalSectionUnitMap L.val s) := hm
    have hclass := nativeOverFrames_cartierPower_class D L A B cover hA eA eB
      s v g hv k.toNat hI cA cB
    change nativeGeometricPicardMk X L =
      -(k.toNat • nativeGeometricPicardMk X (infinityLine )) at hclass
    refine ⟨-(k.toNat : ℤ), hL.symm.trans ?_⟩
    simpa only [neg_zsmul, natCast_zsmul] using hclass
  · let N := nativeGeometricLineInverse X L
    letI : Mono (nativeGlobalSectionUnitMap N.val s) := hm
    have hclass := nativeOverFrames_cartierPower_class D N A B cover hA eNA eNB
      s w g hw (-k).toNat hI cA cB
    change -nativeGeometricPicardMk X L =
      -((-k).toNat • nativeGeometricPicardMk X (infinityLine )) at hclass
    refine ⟨((-k).toNat : ℤ), hL.symm.trans ?_⟩
    simpa only [natCast_zsmul] using neg_injective hclass

theorem picardRestriction_kernel  :
    (picardRestriction (K := K) ).ker =
      AddSubgroup.zmultiples (nativeGeometricPicardMk (curve )
        (infinityLine )) := by
  ext x
  change picardRestriction  x = 0 ↔ x ∈ _
  constructor
  · intro hx
    obtain ⟨k, hk⟩ := picardKernel_integer_class (K := K)  x hx
    exact AddSubgroup.mem_zmultiples_iff.mpr ⟨k, hk.symm⟩
  · intro hx
    obtain ⟨k, hk⟩ := AddSubgroup.mem_zmultiples_iff.mp hx
    rw [← hk]
    exact infinityRestriction_zsmul_zero (K := K)  k

end Ladic.GaussianProper
