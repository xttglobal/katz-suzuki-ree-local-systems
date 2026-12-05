/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Full.ComponentModel.NormalizationExtendCurve
import Mathlib.AlgebraicGeometry.ZariskisMainTheorem
import Mathlib.AlgebraicGeometry.Noetherian

/-! # Extending maps from an affine curve to its normalization in a proper model

Let `A` be the affine chart ring of the complete curve `C = pcCurve k L` over the coordinate
`X` (i.e. `A ≅ integralClosure k[X] L`, `L/k(X)` finite separable), `P` proper over `k`, and
`J : Spec A → P` an open immersion over `k`. Let `Q = J.normalization`. Then every morphism
`f : Spec A → Y` over `Spec O` (`O → k`) into a locally finite type, separated `Y → Spec O`
satisfying the existence part of the valuative criterion extends along
`J.toNormalization : Spec A → Q` (`normalization_extend`).

Route: the inclusion `ι : Spec A → C` extends to `h : C → P` (`Full.CurveModel.exists_extension`;
every local ring of `C` is a valuation ring); `h` is proper and quasi-finite (fibres of a
nonconstant map from a curve are finite), hence finite (`IsFinite.of_isProper_of_locallyQuasiFinite`),
so the universal property of `Q` gives `Q → C`; compose with the extension `C → Y` of `f`.
-/
noncomputable section
namespace Katz.ComponentModel
open Ladic CategoryTheory CategoryTheory.Limits AlgebraicGeometry Polynomial TopologicalSpace
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 650000

/-! ## Topology of curves -/

theorem nx_eq_genericPoint {X : Scheme} [IrreducibleSpace X] {a : X}
    (hs : a ⤳ genericPoint X) : a = genericPoint X := by
  have hgen : IsGenericPoint a (⊤ : Set X) :=
    le_antisymm (fun _ _ => trivial)
      ((genericPoint_spec X).def.symm.trans_le (specializes_iff_closure_subset.mp hs))
  exact hgen.eq (genericPoint_spec X)

theorem nx_isClosed_singleton {C : Scheme} [IsIntegral C] (hC : Full.CurveModel.CurveLike C)
    (c : C) (hc : c ≠ genericPoint C) : IsClosed ({c} : Set C) := by
  rw [← closure_subset_iff_isClosed]
  intro d hd
  have hs : c ⤳ d := specializes_iff_mem_closure.mpr hd
  by_contra hne
  exact hc (hC c d hs (fun e => hne (e ▸ rfl)))

theorem nx_finite_of_isClosed {C : Scheme} [IsIntegral C] [NoetherianSpace C]
    (hC : Full.CurveModel.CurveLike C) (Z : Set C) (hZ : IsClosed Z)
    (hη : genericPoint C ∉ Z) : Z.Finite := by
  obtain ⟨S, hSf, hSc, hSi, rfl⟩ := NoetherianSpace.exists_finite_set_isClosed_irreducible hZ
  refine hSf.sUnion fun t ht => ?_
  obtain ⟨z, hz⟩ := QuasiSober.sober (hSi t ht) (hSc t ht)
  have hzt : z ∈ t := hz.mem
  have hzη : z ≠ genericPoint C := fun e => hη (Set.mem_sUnion.mpr ⟨t, ht, e ▸ hzt⟩)
  rw [← hz.def, (nx_isClosed_singleton hC z hzη).closure_eq]
  exact Set.finite_singleton z

theorem nx_locallyQuasiFinite {U C P : Scheme} [IsIntegral C] [NoetherianSpace C]
    (hC : Full.CurveModel.CurveLike C) (ι : U ⟶ C) [IsOpenImmersion ι] (h : C ⟶ P)
    [IsOpenImmersion (ι ≫ h)] [LocallyOfFiniteType h] [QuasiCompact h] (hcl : IsClosedMap h)
    (a b : U) (hab : a ≠ b) : LocallyQuasiFinite h := by
  rw [locallyQuasiFinite_iff_finite_preimage_singleton]
  intro p
  have hηU : genericPoint C ∈ Set.range ι :=
    ((genericPoint_spec C).mem_open_set_iff ι.isOpenEmbedding.isOpen_range).mpr
      ⟨ι a, trivial, a, rfl⟩
  obtain ⟨u0, hu0⟩ := hηU
  by_cases hp : p = h (genericPoint C)
  · apply (Set.finite_singleton (genericPoint C)).subset
    intro c hc
    have hc' : h c = p := hc
    by_contra hcη
    have hcl1 : IsClosed ({p} : Set P) := by
      have := hcl _ (nx_isClosed_singleton hC c hcη)
      rwa [Set.image_singleton, hc'] at this
    have hall : ∀ x : C, h x = p := by
      intro x
      have hx : genericPoint C ⤳ x := (genericPoint_spec C).specializes (Set.mem_univ x)
      have hx' := hx.map h.continuous
      rw [← hp] at hx'
      have hm := specializes_iff_mem_closure.mp hx'
      rw [hcl1.closure_eq] at hm
      exact hm
    apply hab
    apply (ι ≫ h).isOpenEmbedding.injective
    rw [Scheme.Hom.comp_apply, Scheme.Hom.comp_apply, hall, hall]
  · refine (nx_finite_of_isClosed hC (h ⁻¹' closure {p}) (isClosed_closure.preimage h.continuous)
      ?_).subset ?_
    · intro hη
      have hs : p ⤳ h (genericPoint C) := specializes_iff_mem_closure.mpr hη
      have hJ : h (genericPoint C) ∈ Set.range (ι ≫ h) :=
        ⟨u0, by rw [Scheme.Hom.comp_apply, hu0]⟩
      obtain ⟨u1, hu1⟩ := hs.mem_open (ι ≫ h).isOpenEmbedding.isOpen_range hJ
      have hsp : (ι ≫ h) u1 ⤳ (ι ≫ h) u0 := by
        rw [hu1, Scheme.Hom.comp_apply, hu0]; exact hs
      have hsu : u1 ⤳ u0 := (ι ≫ h).isOpenEmbedding.isInducing.specializes_iff.mp hsp
      have hsι := hsu.map ι.continuous
      rw [hu0] at hsι
      have he := nx_eq_genericPoint hsι
      apply hp
      rw [← hu1, Scheme.Hom.comp_apply, he]
    · intro c hc
      exact subset_closure hc

/-! ## The complete curve `pcCurve` -/

section Extend
variable (k : Type) [Field k] (L : Type) [Field L] [Algebra (RatFunc k) L]
  [FiniteDimensional (RatFunc k) L] [Algebra.IsSeparable (RatFunc k) L]

theorem pcCurve_curveLike : Full.CurveModel.CurveLike (pcCurve k L) :=
  Full.CurveModel.curveLike_of_stalk fun x q hq hne => by
    haveI := pcCurve_stalk_isDedekindDomain k L x
    exact Full.CurveModel.dedekind_oneDim q hq hne

instance pcCurve_noetherianSpace : NoetherianSpace (pcCurve k L) := by
  haveI := pcChart_isDedekindDomain k L (AlgEquiv.refl : RatFunc k ≃ₐ[k] RatFunc k)
  haveI := pcChart_isDedekindDomain k L (RationalInversion.coordinateInversion k)
  let f : Bool → Set (pcCurve k L) := fun i =>
    if i then Set.range (pcAffineChart k L) else Set.range (pcInfinityChart k L)
  haveI : ∀ i, NoetherianSpace (f i) := by
    intro i
    cases i
    · exact NoetherianSpace.range (α := PrimeSpectrum _) _ (pcInfinityChart k L).continuous
    · exact NoetherianSpace.range (α := PrimeSpectrum _) _ (pcAffineChart k L).continuous
  have hU : (⋃ i, f i) = Set.univ := by
    ext x
    simp only [Set.mem_iUnion, Set.mem_univ, iff_true]
    rcases pcCharts_cover k L x with ⟨z, hz⟩ | ⟨z, hz⟩
    · exact ⟨true, z, hz⟩
    · exact ⟨false, z, hz⟩
  have := NoetherianSpace.iUnion f
  rw [hU] at this
  exact noetherian_univ_iff.mp this

/-- The ring of the affine chart of `pcCurve k L`: `integralClosure k[X] L`. -/
abbrev pcAffineRing : Type :=
  letI := (pcChartMap k L (AlgEquiv.refl : RatFunc k ≃ₐ[k] RatFunc k)).toAlgebra
  ↥(integralClosure k[X] L)

theorem pcAffineRing_not_isField : ¬ IsField (pcAffineRing k L) := by
  letI := (pcChartMap k L (AlgEquiv.refl : RatFunc k ≃ₐ[k] RatFunc k)).toAlgebra
  intro hN
  have hinj : Function.Injective (algebraMap k[X] (integralClosure k[X] L)) := by
    intro a b hab
    have h1 := congrArg Subtype.val hab
    change (algebraMap (RatFunc k) L) (algebraMap k[X] (RatFunc k) a) =
      (algebraMap (RatFunc k) L) (algebraMap k[X] (RatFunc k) b) at h1
    exact IsFractionRing.injective k[X] (RatFunc k) ((algebraMap (RatFunc k) L).injective h1)
  exact Polynomial.not_isField k (isField_of_isIntegral_of_isField hinj hN)

theorem universallyClosed_existence {X Y : Scheme} (f : X ⟶ Y) [UniversallyClosed f] :
    ValuativeCriterion.Existence f := by
  have h : UniversallyClosed f := inferInstance
  rw [UniversallyClosed.eq_valuativeCriterion] at h
  exact h.1

/-- **Extension to the relative normalization.** -/
theorem normalization_extend (A : Type) [CommRing A] [Algebra k[X] A]
    (e : A ≃+* pcAffineRing k L)
    (he : ∀ q : k[X], (e (algebraMap k[X] A q)).1 =
      pcChartMap k L (AlgEquiv.refl : RatFunc k ≃ₐ[k] RatFunc k) q)
    {P : Scheme} (pP : P ⟶ Spec (.of k)) [IsProper pP]
    (J : Spec (.of A) ⟶ P) [IsOpenImmersion J] [QuasiCompact J] [QuasiSeparated J]
    (hJ : J ≫ pP = Spec.map (CommRingCat.ofHom ((algebraMap k[X] A).comp C)))
    {O : Type} [CommRing O] (ψ : O →+* k)
    {Y : Scheme} (π : Y ⟶ Spec (.of O)) [LocallyOfFiniteType π] [IsSeparated π]
    (hY : ValuativeCriterion.Existence π) (f : Spec (.of A) ⟶ Y)
    (hf : f ≫ π = Spec.map (CommRingCat.ofHom ((algebraMap k[X] A).comp C)) ≫
      Spec.map (CommRingCat.ofHom ψ)) :
    ∃ g : J.normalization ⟶ Y, J.toNormalization ≫ g = f ∧
      g ≫ π = J.fromNormalization ≫ pP ≫ Spec.map (CommRingCat.ofHom ψ) := by
  letI := (pcChartMap k L (AlgEquiv.refl : RatFunc k ≃ₐ[k] RatFunc k)).toAlgebra
  let structA : Spec (.of A) ⟶ Spec (.of k) :=
    Spec.map (CommRingCat.ofHom ((algebraMap k[X] A).comp C))
  let ι : Spec (.of A) ⟶ pcCurve k L := Spec.map e.toCommRingCatIso.inv ≫ pcAffineChart k L
  haveI : IsOpenImmersion ι := by
    haveI : IsIso (Spec.map e.toCommRingCatIso.inv) := inferInstance
    infer_instance
  -- the chart is over `Spec k`
  have hering : (e.symm.toRingHom.comp (algebraMap k[X] (integralClosure k[X] L))).comp C =
      (algebraMap k[X] A).comp C := by
    ext a
    have h1 : algebraMap k[X] (integralClosure k[X] L) (C a) = e (algebraMap k[X] A (C a)) :=
      Subtype.ext (he (C a)).symm
    simp only [RingHom.comp_apply, RingEquiv.toRingHom_eq_coe, RingHom.coe_coe, h1,
      RingEquiv.symm_apply_apply]
  have hι : ι ≫ pcStructure k L = structA := by
    change (Spec.map e.toCommRingCatIso.inv ≫ pcAffineChart k L) ≫
      (pcGenericMorphism k L).fromNormalization ≫ P1.structure k = _
    rw [Category.assoc, ← Category.assoc (pcAffineChart k L),
      Katz.NormalizedCurve.affineChart_over, Category.assoc, P1.affine_structure]
    simp only [P1.constants, structA, ← Spec.map_comp]
    congr 1
    rw [← hering]
    rfl
  -- two distinct points of `Spec A`
  haveI : IsDomain (pcAffineRing k L) := inferInstance
  haveI : IsDomain A := e.injective.isDomain (e : A →+* pcAffineRing k L)
  have hA : ¬ IsField A := fun h =>
    pcAffineRing_not_isField k L (MulEquiv.isField h e.symm.toMulEquiv)
  obtain ⟨M, hM⟩ := Ideal.exists_maximal A
  have hMbot : M ≠ ⊥ := Ring.ne_bot_of_isMaximal_of_not_isField hM hA
  let a : Spec (.of A) := ⟨⊥, Ideal.isPrime_bot⟩
  let b : Spec (.of A) := ⟨M, hM.isPrime⟩
  have hab : a ≠ b := fun h => hMbot (congrArg PrimeSpectrum.asIdeal h).symm
  have hV : ((ι.opensRange : (pcCurve k L).Opens) : Set (pcCurve k L)).Nonempty :=
    ⟨ι a, a, rfl⟩
  -- extend `J` to `h : pcCurve → P`
  obtain ⟨h, hιh, hh⟩ := Full.CurveModel.exists_extension (pcStructure k L) pP
    (universallyClosed_existence pP) ι.opensRange hV (ι.isoOpensRange.inv ≫ J)
    (by rw [Category.assoc, hJ, ← Scheme.Hom.isoOpensRange_inv_comp ι, Category.assoc, hι])
    (fun x _ => pcCurve_stalk_valuationRing k L x)
  have hJh : ι ≫ h = J := by
    rw [← Scheme.Hom.isoOpensRange_hom_ι ι, Category.assoc, hιh, Iso.hom_inv_id_assoc]
  haveI : IsOpenImmersion (ι ≫ h) := by rw [hJh]; infer_instance
  haveI : IsProper (h ≫ pP) := by rw [hh]; infer_instance
  haveI : IsProper h := IsProper.of_comp h pP
  haveI : LocallyQuasiFinite h :=
    nx_locallyQuasiFinite (pcCurve_curveLike k L) ι h h.isClosedMap a b hab
  haveI : IsFinite h := IsFinite.of_isProper_of_locallyQuasiFinite h
  -- the map `Q → pcCurve`
  let d := J.normalizationDesc ι h hJh.symm
  -- extend `f` to `pcCurve → Y`
  obtain ⟨gC, hιg, hg⟩ := Full.CurveModel.exists_extension (pcStructure k L ≫
      Spec.map (CommRingCat.ofHom ψ)) π hY ι.opensRange hV (ι.isoOpensRange.inv ≫ f)
    (by rw [Category.assoc, hf, ← Scheme.Hom.isoOpensRange_inv_comp ι, Category.assoc,
      ← Category.assoc ι, hι])
    (fun x _ => pcCurve_stalk_valuationRing k L x)
  have hfg : ι ≫ gC = f := by
    rw [← Scheme.Hom.isoOpensRange_hom_ι ι, Category.assoc, hιg, Iso.hom_inv_id_assoc]
  refine ⟨d ≫ gC, ?_, ?_⟩
  · rw [← Category.assoc, Scheme.Hom.toNormalization_normalizationDesc, hfg]
  · rw [Category.assoc, hg, ← hh, ← Category.assoc, ← Category.assoc,
      Scheme.Hom.normalizationDesc_comp, Category.assoc]

end Extend

end Katz.ComponentModel
#print axioms Katz.ComponentModel.normalization_extend
