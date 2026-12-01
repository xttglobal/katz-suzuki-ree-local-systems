/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import Ladic.IndEtaleSplitCoverBasis
public import Ladic.IndEtaleGeometricPushforward
public import Ladic.SplitCoverEvaluation
public import Ladic.ClosedQuotientSplitCover
public import Ladic.CoefficientHigherDirectImageCore
public import Ladic.ModuleSheafExact
public import Ladic.TorsorHigherDirectImage
public import Ladic.ContinuousCoefficientSurjectivity
public import Mathlib.RingTheory.TensorProduct.Quotient

/-! This combines the split-cover proofs with the continuous-coefficient
natural-isomorphism epi lemma. -/

@[expose] public noncomputable section
namespace Ladic
open CategoryTheory Limits Opposite AlgebraicGeometry AlgebraicGeometry.Scheme
open scoped TensorProduct
universe u v
set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true

theorem coherentLocallySurjective_of_surjective_wStrictCovers (R : Type u) [CommRing R]
    {P Q : (IndEtaleAlgebra R)ᵒᵖᵒᵖ ⥤ Type v} (φ : P ⟶ Q)
    (h : ∀ A : IndEtaleAlgebra R,
      Function.Surjective (φ.app (op (op (indEtaleSplitCover R A))))) :
    Presheaf.IsLocallySurjective (indEtaleAlgebraTopology R) φ where
  imageSieve_mem {U} s := by
    let A := U.unop
    let q := indEtaleSplitCoverMap R A
    apply (indEtaleAlgebraTopology R).superset_covering ?_ (indEtaleSplitCoverMap_cover R A)
    apply (Sieve.generate_le_iff _ _).mpr
    intro V f hf
    cases hf
    exact h A (Q.map q.op.op s)

/-- The geometric content of finite direct-image exactness: its pullbacks
to the specified acyclic affine covers split weakly étale covers. The
finite-free stability theorem supplies precisely this hypothesis. -/
theorem coherentAffineTypePushforward_preservesEpimorphisms
    (R S : Type u) [CommRing R] [CommRing S] [Algebra R S]
    (h : ∀ A : IndEtaleAlgebra R,
      HasSplitWeaklyEtaleCovers
        ((indEtaleBaseChangeFunctor R S).obj (indEtaleSplitCover R A)).obj) :
    ((proetaleBaseChange (Spec.map (CommRingCat.ofHom (algebraMap R S)))).sheafPushforwardContinuous
      (Type (u + 1)) (ProEt.topology (Spec (.of R)))
        (ProEt.topology (Spec (.of S)))).PreservesEpimorphisms where
  preserves {F G} φ hφ := by
    haveI := hφ
    haveI : Sheaf.IsLocallySurjective φ :=
      (Sheaf.isLocallySurjective_iff_epi' (Type (u + 1)) φ).mpr hφ
    let P := (indEtaleBaseChangeFunctor R S).op.sheafPushforwardContinuous
      (Type (u + 1)) (indEtaleAlgebraTopology R) (indEtaleAlgebraTopology S)
    let ψ := P.map ((indEtaleAlgebraSheafEquiv S).inverse.map φ)
    haveI : Sheaf.IsLocallySurjective ψ :=
      coherentLocallySurjective_of_surjective_wStrictCovers R ψ.hom (fun A =>
        splitWeaklyEtaleCovers_surjective_sections S
          ((indEtaleBaseChangeFunctor R S).obj (indEtaleSplitCover R A)) (h A) φ)
    haveI : Epi ψ := inferInstance
    let e := indEtaleGeometricPushforwardComparison R S
    haveI : Epi (((indEtaleAlgebraSheafEquiv S).inverse ⋙ P).map φ) := by
      change Epi ψ
      infer_instance
    apply (indEtaleAlgebraSheafEquiv R).inverse.epi_of_epi_map
    exact epi_map_of_natIso e φ

theorem coherentCoefficientPushforward_preservesEpimorphisms_of_type
    {X Y : Scheme.{u}} (f : X ⟶ Y)
    (K : Type u) [CommRing K] [TopologicalSpace K] [IsTopologicalRing K]
    [((proetaleBaseChange f).sheafPushforwardContinuous (Type (u + 1))
      (ProEt.topology Y) (ProEt.topology X)).PreservesEpimorphisms] :
    (largeCoefficientPushforward K f).PreservesEpimorphisms where
  preserves {M N} φ hφ := by
    haveI := hφ
    let ψ := (SheafOfModules.toSheaf (largeCoefficientRing X K)).map φ
    haveI : Epi ψ := (moduleToSheaf_epi_iff (largeCoefficientRing X K) φ).mpr hφ
    haveI : Sheaf.IsLocallySurjective ψ :=
      (Sheaf.isLocallySurjective_iff_epi' Ab.{u + 1} ψ).mpr inferInstance
    let χ := (sheafCompose (ProEt.topology X) (forget Ab.{u + 1})).map ψ
    haveI : Epi χ := inferInstance
    let P := (proetaleBaseChange f).sheafPushforwardContinuous
      (Type (u + 1)) (ProEt.topology Y) (ProEt.topology X)
    haveI : Epi (P.map χ) := P.map_epi χ
    haveI : Sheaf.IsLocallySurjective (P.map χ) :=
      (Sheaf.isLocallySurjective_iff_epi' (Type (u + 1)) (P.map χ)).mpr inferInstance
    let θ := (SheafOfModules.toSheaf (largeCoefficientRing Y K)).map
      ((largeCoefficientPushforward K f).map φ)
    haveI : Sheaf.IsLocallySurjective θ :=
      (Presheaf.isLocallySurjective_iff_whisker_forget (ProEt.topology Y) θ.hom).mpr
        (show Sheaf.IsLocallySurjective (P.map χ) from inferInstance)
    exact (moduleToSheaf_epi_iff (largeCoefficientRing Y K)
      ((largeCoefficientPushforward K f).map φ)).mp inferInstance

variable (R : Type u) [CommRing R] (I : Ideal R) (hI : I.FG)

include hI

theorem coherentFgClosed_indEtaleSplitCover_baseChange_splits (A : IndEtaleAlgebra R) :
    HasSplitWeaklyEtaleCovers
      ((indEtaleBaseChangeFunctor R (R ⧸ I)).obj (indEtaleSplitCover R A)).obj := by
  let W := (indEtaleSplitCover R A).obj
  have hW : HasSplitWeaklyEtaleCovers
      (W ⧸ I.map (algebraMap R W)) :=
    splitCovers_quotient_of_fg W (indEtaleSplitCover_splits R A)
      (I.map (algebraMap R W)) (hI.map _)
  change HasSplitWeaklyEtaleCovers ((R ⧸ I) ⊗[R] W)
  exact splitWeaklyEtaleCovers_of_ringEquiv
    (Algebra.TensorProduct.quotIdealMapEquivQuotTensor W I).toRingEquiv hW

theorem coherentFgClosedCoefficientPushforward_preservesHomology
    (L : Type u) [CommRing L] [TopologicalSpace L] [IsTopologicalRing L] :
    (largeCoefficientPushforward L
      (Spec.map (CommRingCat.ofHom (Ideal.Quotient.mk I)))).PreservesHomology := by
  letI := coherentAffineTypePushforward_preservesEpimorphisms R (R ⧸ I)
    (coherentFgClosed_indEtaleSplitCover_baseChange_splits R I hI)
  letI := coherentCoefficientPushforward_preservesEpimorphisms_of_type
    (Spec.map (CommRingCat.ofHom (Ideal.Quotient.mk I))) L
  exact Functor.preservesHomology_of_preservesEpis_and_kernels _

end Ladic
