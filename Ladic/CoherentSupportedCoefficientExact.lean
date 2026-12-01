/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import Ladic.CoefficientOpenPushforwardFullyFaithful
public import Ladic.ModuleLocalEpi
public import Ladic.ProetaleEtaleFamily
public import Ladic.ContinuousCoefficientSurjectivity
public import Ladic.CoefficientDisjointSupport
public import Ladic.CoefficientOpenComposition

/-! Exactness of a supported direct image is detected on two open
charts. Restriction to its own chart uses the open counit; the opposite
restriction is zero by geometric disjointness. No exactness of open
direct image is assumed. -/

@[expose] public noncomputable section
namespace Ladic
open CategoryTheory Limits AlgebraicGeometry AlgebraicGeometry.Scheme
universe u
set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true
variable (L : Type u) [CommRing L] [TopologicalSpace L] [IsTopologicalRing L]
  {Z V W X : Scheme.{u}} (q : Z ⟶ V) (j : V ⟶ X) [IsOpenImmersion j]

theorem coherentLargeCoefficient_epi_of_etale_cover
    {X : Scheme.{u}} (K : Type u) [CommRing K]
    [TopologicalSpace K] [IsTopologicalRing K]
    {I : Type v} (U : I → X.ProEt) [∀ i, Etale (U i).hom]
    (hs : ∀ x : X, ∃ i, x ∈ Set.range (U i).hom)
    {M N : SheafOfModules.{u + 1} (largeCoefficientRing X K)} (f : M ⟶ N)
    (h : ∀ i, Epi ((largeCoefficientPullback K (U i).hom).map f)) : Epi f := by
  apply module_epi_of_coversTop (proetale_etale_family_coversTop U hs)
  intro i
  let E := (proetaleSliceModuleEquivalence.{u,u + 1,u + 1}
    (U i) (ULift.{u + 1} K)).functor
  letI := h i
  haveI : Epi ((largeCoefficientSliceRestriction K (U i)).map f) :=
    epi_map_of_natIso (largeCoefficientSliceRestrictionIsoPullback K (U i)) f
  haveI : Epi (E.map (f.over (U i))) :=
    inferInstanceAs (Epi ((largeCoefficientSliceRestriction K (U i)).map f))
  exact E.epi_of_epi_map inferInstance

def coherentLargeCoefficientSupportedOpenRestrictionIso :
    largeCoefficientPushforward L (q ≫ j) ⋙ largeCoefficientPullback L j ≅
      largeCoefficientPushforward L q := by
  let a := largeCoefficientPullbackAdjunction L j
  letI : ∀ M, IsIso (a.counit.app M) :=
    fun M => largeCoefficientOpenPushforward_counit_isIso L j M
  letI : IsIso a.counit := NatIso.isIso_of_isIso_app _
  exact Functor.isoWhiskerRight (largeCoefficientPushforwardCompIso L q j).symm
      (largeCoefficientPullback L j) ≪≫
    Functor.associator _ _ _ ≪≫
    Functor.isoWhiskerLeft (largeCoefficientPushforward L q) (asIso a.counit) ≪≫
    Functor.rightUnitor _

theorem coherentLargeCoefficientSupportedOpenPushforward_preservesEpimorphisms
    (j' : W ⟶ X) [IsOpenImmersion j']
    (hc : ∀ x : X, x ∈ Set.range j ∨ x ∈ Set.range j')
    (hd : Disjoint (Set.range j') (Set.range (q ≫ j)))
    [(largeCoefficientPushforward L q).PreservesHomology] :
    (largeCoefficientPushforward L (q ≫ j)).PreservesEpimorphisms where
  preserves {M N} φ hφ := by
    letI := hφ
    letI : (largeCoefficientPushforward L q).PreservesEpimorphisms :=
      Functor.preservesEpimorphisms_of_map_exact _ (fun _ h => h.map _)
    let U : Bool → X.ProEt
      | false => ProEt.mk j
      | true => ProEt.mk j'
    letI : ∀ b, Etale (U b).hom := by
      intro b
      cases b with
      | false => exact inferInstanceAs (Etale j)
      | true => exact inferInstanceAs (Etale j')
    have hU : ∀ x : X, ∃ b, x ∈ Set.range (U b).hom := by
      intro x
      rcases hc x with h | h
      · exact ⟨false, h⟩
      · exact ⟨true, h⟩
    apply coherentLargeCoefficient_epi_of_etale_cover L U hU
    intro b
    cases b with
    | false =>
      haveI : Epi ((largeCoefficientPushforward L q).map φ) := inferInstance
      exact epi_map_of_natIso (coherentLargeCoefficientSupportedOpenRestrictionIso L q j) φ
    | true =>
      exact (largeCoefficientOpenPullback_pushforward_isZero L j' (q ≫ j) hd N).epi _

theorem coherentLargeCoefficientSupportedOpenPushforward_preservesHomology
    (j' : W ⟶ X) [IsOpenImmersion j']
    (hc : ∀ x : X, x ∈ Set.range j ∨ x ∈ Set.range j')
    (hd : Disjoint (Set.range j') (Set.range (q ≫ j)))
    [(largeCoefficientPushforward L q).PreservesHomology] :
    (largeCoefficientPushforward L (q ≫ j)).PreservesHomology := by
  letI := coherentLargeCoefficientSupportedOpenPushforward_preservesEpimorphisms L q j j' hc hd
  exact Functor.preservesHomology_of_preservesEpis_and_kernels _

end Ladic
