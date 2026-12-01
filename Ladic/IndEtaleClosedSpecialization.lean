/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import Ladic.IndEtaleAlgebraSpec
public import Ladic.CoefficientClosedComparison
public import Ladic.CoefficientClosedNeighborhoodVanishing
public import Ladic.JacobsonContinuousCoefficients

@[expose] public section
open CategoryTheory CategoryTheory.Limits Opposite
open AlgebraicGeometry AlgebraicGeometry.Scheme
universe u
namespace Ladic
set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true

/-- The quotient closed immersion with an unbundled base ring. -/
instance quotientSpecMap_isClosedImmersion (R : Type u) [CommRing R] (I : Ideal R) :
    IsClosedImmersion (Spec.map (CommRingCat.ofHom (Ideal.Quotient.mk I))) :=
  IsClosedImmersion.spec_of_surjective _ Ideal.Quotient.mk_surjective

/-- Every point of an affine object whose extended closed ideal is
Jacobson specializes to the inverse image of the closed locus. -/
theorem indEtaleJacobson_specializes_to_closed
    (R : Type u) [CommRing R] (I : Ideal R) (A : IndEtaleAlgebra R)
    (hI : I.map (algebraMap R A.obj) ≤ Ideal.jacobson ⊥)
    (p : ((indEtaleAlgebraSpec R).obj (.op A)).left) :
    ∃ q : ((indEtaleAlgebraSpec R).obj (.op A)).left,
      ((indEtaleAlgebraSpec R).obj (.op A)).hom q ∈
        Set.range (Spec.map (CommRingCat.ofHom (Ideal.Quotient.mk I))) ∧ p ⤳ q := by
  let q := spectrumMaximalSpecialization A.obj p
  refine ⟨q, ?_, specializes_spectrumMaximalSpecialization A.obj p⟩
  change PrimeSpectrum.comap (algebraMap R A.obj) q ∈
    Set.range (PrimeSpectrum.comap (Ideal.Quotient.mk I))
  rw [_root_.range_comap_of_surjective _ _ Ideal.Quotient.mk_surjective, Ideal.mk_ker]
  have hJ : I.map (algebraMap R A.obj) ≤ q.asIdeal := hI.trans
    (show Ideal.jacobson (⊥ : Ideal A.obj) ≤ q.asIdeal from
      sInf_le ⟨bot_le, spectrumMaximalSpecialization_isMaximal A.obj p⟩)
  exact (Ideal.map_le_iff_le_comap).mp hJ

/-- Extension by zero has no sections on any split affine Jacobson
neighborhood of the closed locus. -/
theorem largeCoefficientJacobson_openExtension_sections_isZero
    (R : Type u) [CommRing R] (I : Ideal R) (A : IndEtaleAlgebra R)
    (hI : I.map (algebraMap R A.obj) ≤ Ideal.jacobson ⊥)
    (K : Type u) [CommRing K] [TopologicalSpace K] [IsTopologicalRing K]
    (M : SheafOfModules.{u + 1} (largeCoefficientRing
      (closedImmersionOpenComplement
        (Spec.map (CommRingCat.ofHom (Ideal.Quotient.mk I)))) K)) :
    IsZero (((largeCoefficientOpenExtension K (closedImmersionOpenComplement
      (Spec.map (CommRingCat.ofHom (Ideal.Quotient.mk I)))).ι).obj M).val.obj
        (op ((indEtaleAlgebraSpec R).obj (.op A)))) := by
  let i := Spec.map (CommRingCat.ofHom (Ideal.Quotient.mk I))
  let V := (indEtaleAlgebraSpec R).obj (.op A)
  let Z : Set V.left := V.hom ⁻¹' Set.range i
  haveI : IsAffine V.left := inferInstanceAs (IsAffine (Spec (.of A.obj)))
  apply largeCoefficientOpenExtension_sections_isZero_on_specializing K
    (closedImmersionOpenComplement i).ι M V Z
  · exact i.isClosedEmbedding.isClosed_range.preimage V.hom.continuous
  · apply Set.disjoint_left.mpr
    rintro x ⟨y, rfl⟩ ⟨z, hz, he⟩
    apply y.property
    change (closedImmersionOpenComplement i).ι y ∈ Set.range i
    rw [← he]
    exact hz
  · exact indEtaleJacobson_specializes_to_closed R I A hI

end Ladic
