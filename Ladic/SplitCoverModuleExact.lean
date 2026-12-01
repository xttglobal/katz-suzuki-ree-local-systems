/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import Ladic.SplitCoverEvaluation
public import Ladic.ModuleSheafExact
public import Mathlib.Algebra.Homology.ShortComplex.PreservesHomology

@[expose] public section
open CategoryTheory CategoryTheory.Limits Opposite
open AlgebraicGeometry AlgebraicGeometry.Scheme
universe u v r
namespace Ladic
set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true

variable (R : Type u) [CommRing R] (A : IndEtaleAlgebra R)
  (hA : HasSplitWeaklyEtaleCovers A.obj)
  (𝓡 : Sheaf (ProEt.topology (Spec (.of R))) RingCat.{r})
  [HasSheafify (ProEt.topology (Spec (.of R))) Ab.{v}]
  [(ProEt.topology (Spec (.of R))).WEqualsLocallyBijective Ab.{v}]

include hA

/-- Evaluation on a split-cover affine ring preserves epimorphisms of
module sheaves, for every sheaf of coefficient rings. -/
theorem splitCoverModuleEvaluation_preservesEpimorphisms :
    (SheafOfModules.evaluation.{v} 𝓡
      (op ((indEtaleAlgebraSpec R).obj (.op A)))).PreservesEpimorphisms := by
  constructor
  intro M N φ hφ
  haveI := hφ
  let ψ := (SheafOfModules.toSheaf 𝓡).map φ
  haveI : Epi ψ := (moduleToSheaf_epi_iff 𝓡 φ).mpr hφ
  haveI : Sheaf.IsLocallySurjective ψ :=
    (Sheaf.isLocallySurjective_iff_epi' Ab.{v} ψ).mpr inferInstance
  let χ := (sheafCompose (ProEt.topology (Spec (.of R))) (forget Ab.{v})).map ψ
  have hs := splitWeaklyEtaleCovers_surjective_sections R A hA χ
  exact (ModuleCat.epi_iff_surjective _).mpr hs

/-- The same evaluation is exact: left exactness of sheaf evaluation
combines with the lifting argument for epimorphisms. -/
theorem splitCoverModuleEvaluation_preservesHomology :
    (SheafOfModules.evaluation.{v} 𝓡
      (op ((indEtaleAlgebraSpec R).obj (.op A)))).PreservesHomology := by
  letI := splitCoverModuleEvaluation_preservesEpimorphisms R A hA 𝓡
  exact Functor.preservesHomology_of_preservesEpis_and_kernels _

theorem splitCoverModuleEvaluation_shortExact
    (S : ShortComplex (SheafOfModules.{v} 𝓡)) (hS : S.ShortExact) :
    (S.map (SheafOfModules.evaluation 𝓡
      (op ((indEtaleAlgebraSpec R).obj (.op A))))).ShortExact := by
  letI := splitCoverModuleEvaluation_preservesHomology R A hA 𝓡
  letI := splitCoverModuleEvaluation_preservesEpimorphisms R A hA 𝓡
  haveI := hS.mono_f
  haveI := hS.epi_g
  exact hS.map _

end Ladic
