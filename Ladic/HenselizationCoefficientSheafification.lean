/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import Ladic.HenselizationContinuousCoefficients
public import Ladic.IndEtaleSplitCoverBasis
public import Ladic.IndEtaleHenselization
public import Ladic.HenselizationPresheafSections
public import Ladic.IntegralSheaf
public import Mathlib.Algebra.Category.Ring.FilteredColimits
public import Mathlib.CategoryTheory.Sites.LeftExact

@[expose] public section
open CategoryTheory CategoryTheory.Limits Opposite
open AlgebraicGeometry AlgebraicGeometry.Scheme
universe u
namespace Ladic
set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true

/-- Continuous coefficient rings, functorially on affine R-schemes. -/
noncomputable def affineContinuousCoefficients (R : Type u) [CommRing R]
    (K : Type (u + 1)) [CommRing K] [TopologicalSpace K] [IsTopologicalRing K] :
    CommAlgCat.{u} R ⥤ RingCat.{u + 1} :=
  forget₂ (CommAlgCat.{u} R) CommRingCat ⋙ Scheme.Spec.rightOp ⋙ continuousRingPresheaf K

/-- The coefficient presheaf on the closed affine site, written through
restriction of scalars so that the henselization counit gives its comparison. -/
noncomputable def closedAffineCoefficientPresheaf
    (R S : Type u) [CommRing R] [CommRing S] [Algebra R S]
    (K : Type (u + 1)) [CommRing K] [TopologicalSpace K] [IsTopologicalRing K] :
    (IndEtaleAlgebra S)ᵒᵖᵒᵖ ⥤ RingCat.{u + 1} :=
  unopUnop _ ⋙ indEtaleAlgebraInclusion S ⋙ commAlgRestrict R S ⋙
    affineContinuousCoefficients R K

/-- The ring-valued version of the henselization presheaf. -/
noncomputable def henselizationCoefficientPresheaf
    (R S : Type u) [CommRing R] [CommRing S] [Algebra R S]
    (K : Type (u + 1)) [CommRing K] [TopologicalSpace K] [IsTopologicalRing K] :
    (IndEtaleAlgebra S)ᵒᵖᵒᵖ ⥤ RingCat.{u + 1} :=
  unopUnop _ ⋙ indEtaleAlgebraInclusion S ⋙ commAlgRestrict R S ⋙
    indEtaleCoreflection R ⋙ indEtaleAlgebraInclusion R ⋙ affineContinuousCoefficients R K

/-- Canonical restriction of coefficient functions from a henselization to
its closed fiber. Naturality comes from the coreflection counit. -/
noncomputable def henselizationCoefficientComparison
    (R S : Type u) [CommRing R] [CommRing S] [Algebra R S]
    (K : Type (u + 1)) [CommRing K] [TopologicalSpace K] [IsTopologicalRing K] :
    henselizationCoefficientPresheaf R S K ⟶ closedAffineCoefficientPresheaf R S K :=
  Functor.whiskerLeft
    (unopUnop _ ⋙ indEtaleAlgebraInclusion S ⋙ commAlgRestrict R S)
    (Functor.whiskerRight (indEtaleCoreflectionAdjunction R).counit
      (affineContinuousCoefficients R K))

/-- The source is the coefficient sheaf evaluated on the constructed
henselization objects, after forgetting multiplication. -/
theorem henselizationCoefficientPresheaf_forget
    (R S : Type u) [CommRing R] [CommRing S] [Algebra R S]
    (K : Type (u + 1)) [CommRing K] [TopologicalSpace K] [IsTopologicalRing K] :
    henselizationCoefficientPresheaf R S K ⋙ forget RingCat.{u + 1} =
      henselizationAffinePresheaf R S
        ((sheafCompose (ProEt.topology (Spec (.of R))) (forget RingCat.{u + 1})).obj
          (coefficientRing (Spec (.of R)) K)) := rfl

/-- The target is the restriction of the geometric coefficient ring to the
closed affine site. -/
theorem closedAffineCoefficientPresheaf_eq
    (R S : Type u) [CommRing R] [CommRing S] [Algebra R S]
    (K : Type (u + 1)) [CommRing K] [TopologicalSpace K] [IsTopologicalRing K] :
    closedAffineCoefficientPresheaf R S K =
      (indEtaleAlgebraSpec S).op ⋙ (coefficientRing (Spec (.of S)) K).obj := rfl

/-- The canonical coefficient comparison is bijective on every split object
of the closed ind-etale site. -/
theorem henselizationCoefficientComparison_bijective_split
    (R : Type u) [CommRing R] (I : Ideal R)
    (K : Type (u + 1)) [CommRing K] [TopologicalSpace K] [IsTopologicalRing K] [T1Space K]
    (B : IndEtaleAlgebra (R ⧸ I)) (hB : HasSplitWeaklyEtaleCovers B.obj) :
    Function.Bijective ((henselizationCoefficientComparison R (R ⧸ I) K).app
      (op (.op B))) := by
  letI : Algebra R B.obj := Algebra.compHom B.obj (algebraMap R (R ⧸ I))
  haveI : IsScalarTower R (R ⧸ I) B.obj := .of_algebraMap_eq (fun _ => rfl)
  change Function.Bijective (fun f : C(PrimeSpectrum (etaleNeighborhoodColimit R B.obj), K) =>
    f.comp ⟨PrimeSpectrum.comap (etaleNeighborhoodEvaluation R B.obj).hom.toRingHom,
      PrimeSpectrum.continuous_comap _⟩)
  exact (henselizationContinuousCoefficientsEquiv R I B.obj B.property hB K).bijective

/-- Sheafification makes the canonical ring-valued coefficient comparison
an isomorphism, on the entire closed affine site. This proves scalar
compatibility with henselization inverse image for T1 continuous coefficients. -/
theorem henselizationCoefficientComparison_sheafification_isIso
    (R : Type u) [CommRing R] (I : Ideal R)
    (K : Type (u + 1)) [CommRing K] [TopologicalSpace K] [IsTopologicalRing K] [T1Space K] :
    IsIso ((presheafToSheaf (indEtaleAlgebraTopology (R ⧸ I)) RingCat.{u + 1}).map
      (henselizationCoefficientComparison R (R ⧸ I) K)) := by
  let τ := henselizationCoefficientComparison R (R ⧸ I) K
  let τt := Functor.whiskerRight τ (forget RingCat.{u + 1})
  have hb (B : IndEtaleAlgebra (R ⧸ I)) (hB : HasSplitWeaklyEtaleCovers B.obj) :
      Function.Bijective (τt.app (op (.op B))) :=
    henselizationCoefficientComparison_bijective_split R I K B hB
  letI := locallyInjective_of_injective_splitObjects (R ⧸ I) τt (fun B hB => (hb B hB).1)
  letI := locallySurjective_of_surjective_splitObjects (R ⧸ I) τt (fun B hB => (hb B hB).2)
  haveI : Presheaf.IsLocallyInjective (indEtaleAlgebraTopology (R ⧸ I)) τ :=
    (Presheaf.isLocallyInjective_forget_iff _ τ).mp inferInstance
  haveI : Presheaf.IsLocallySurjective (indEtaleAlgebraTopology (R ⧸ I)) τ :=
    (Presheaf.isLocallySurjective_iff_whisker_forget _ τ).mpr inferInstance
  exact ((indEtaleAlgebraTopology (R ⧸ I)).W_iff τ).mp
    ((indEtaleAlgebraTopology (R ⧸ I)).W_of_isLocallyBijective τ)

end Ladic
