/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import ReeCohomologyRelativeComplement

/-! The open/closed localization sequence for nested compact supports,
with the geometric direct image on the ambient scheme. -/
noncomputable section
namespace Katz.FiniteBoundary
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry AlgebraicGeometry.Scheme Ladic
set_option autoImplicit false
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true
set_option maxHeartbeats 950000

variable (E : Type) [Field E] [TopologicalSpace E] [IsTopologicalRing E] [T1Space E]
  {W V Z P : Scheme} (i : W ⟶ V) [IsOpenImmersion i] (j : V ⟶ P) [IsOpenImmersion j]
  (z : Z ⟶ V) (hc : Set.range z = (Set.range i)ᶜ)
local notation "q" => z ≫ j
local notation "M" => SheafOfModules.unit (largeCoefficientRing P E)
local notation "small" => largeCoefficientOpenBoundarySequence E (i ≫ j) M
local notation "big" => largeCoefficientOpenBoundarySequence E j M
local notation "f" => includeSupports E i j M
local notation "g" => (big).f ≫ largeCoefficientUnitForward E q

include hc in
theorem relativeDisjoint : Disjoint (Set.range (i ≫ j)) (Set.range q) := by
  apply Set.disjoint_left.mpr
  rintro _ ⟨x,rfl⟩ ⟨b,hb⟩
  have he : z b = i x := j.isOpenEmbedding.injective hb
  exact (hc ▸ Set.mem_range_self b) (he ▸ Set.mem_range_self x)

def relativeClosedSequence : ShortComplex (SheafOfModules.{1} (largeCoefficientRing P E)) :=
  ShortComplex.mk f g (by
    rw [← Category.assoc, includeSupports_counit]
    apply ((largeCoefficientOpenExtensionAdjunction E (i ≫ j)).homEquiv _ _).injective
    exact (largeCoefficientOpenRestriction_pushforward_isZero E (i ≫ j) q (relativeDisjoint i j z hc) _).eq_of_tgt _ _)

theorem relativeClosedSequence_shortExact [IsClosedImmersion (z ≫ j)] [IsLocallyNoetherian P] : (relativeClosedSequence E i j z hc).ShortExact := by
  let v := (closedImmersionOpenComplement q).ι
  let A := largeCoefficientPullback E v
  let I := largeCoefficientPullback E q
  let B := (largeCoefficientPushforward E q).obj (SheafOfModules.unit (largeCoefficientRing Z E))
  have comp : Set.range q = (Set.range v)ᶜ := by
    rw [Scheme.Opens.range_ι]; exact (compl_compl _).symm
  have hi : Set.range i = j ⁻¹' Set.range v := by
    rw [Scheme.Opens.range_ι]
    change Set.range i = j ⁻¹' (Set.range (j ∘ z))ᶜ
    rw [Set.range_comp, Set.preimage_compl, Set.preimage_image_eq _ j.isOpenEmbedding.injective, hc, compl_compl]
  let S := relativeClosedSequence E i j z hc
  let Q := ShortComplex.mk f (cokernel.π f) (cokernel.condition f)
  have hQ : Q.ShortExact := ShortComplex.ShortExact.mk'
    (ShortComplex.exact_of_g_is_cokernel Q (cokernelIsCokernel f)) inferInstance inferInstance
  let φ := cokernel.desc f g S.zero
  have he : cokernel.π f ≫ φ = g := cokernel.π_desc _ _ _
  letI : I.IsLeftAdjoint := (largeCoefficientPullbackAdjunction E q).isLeftAdjoint
  letI : PreservesFiniteLimits I := closedPullback_preservesFiniteLimits E q
  letI : I.Additive := Functor.additive_of_preserves_binary_products _
  letI : I.PreservesHomology := Functor.preservesHomology_of_preservesEpis_and_kernels I
  haveI : IsIso φ := by
    apply openClosed_reflectIso E q v comp
    · letI : IsIso (A.map f) := includeSupports_onComplement E i j v hi M
      have hzero : IsZero (A.obj (cokernel f)) :=
        (isZero_cokernel_of_epi (A.map f)).of_iso (PreservesCokernel.iso A f)
      exact hzero.isIso (largeCoefficientOpenPullback_pushforward_isZero E v q
        (closedImmersionOpenComplement_disjoint q) _) _
    · have hz : IsZero (I.obj (small).X₁) :=
        largeCoefficientPullback_openExtension_isZero E (i ≫ j) q (relativeDisjoint i j z hc) _
      haveI : IsIso (I.map (cokernel.π f)) := (hQ.map_of_exact I).isIso_g_iff.mpr hz
      letI : IsIso (I.map (big).f) := pullbackCounitOn E j z M
      letI : IsIso (I.map (largeCoefficientUnitForward E q)) := closedUnitForward_pullback_isIso E q
      haveI : IsIso (I.map g) := by rw [I.map_comp]; infer_instance
      have hI := congrArg I.map he
      rw [I.map_comp] at hI
      haveI : IsIso (I.map (cokernel.π f) ≫ I.map φ) := hI ▸ inferInstanceAs (IsIso (I.map g))
      exact (isIso_comp_left_iff (I.map (cokernel.π f)) (I.map φ)).mp inferInstance
  let e : Q ≅ S := ShortComplex.isoMk (Iso.refl _) (Iso.refl _) (asIso φ) (by simp [S,Q,relativeClosedSequence])
    (by simpa only [Iso.refl_hom,Category.id_comp,asIso_hom,S,Q,relativeClosedSequence] using he.symm)
  exact ShortComplex.shortExact_of_iso e hQ

end Katz.FiniteBoundary
