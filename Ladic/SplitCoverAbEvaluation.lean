/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import Ladic.SplitCoverEvaluation
public import Ladic.IndEtaleSplitCoverBasis
public import Mathlib.AlgebraicGeometry.Sites.ElladicCohomology

/-! Exact abelian-sheaf evaluation on the constructed split affine covers,
and detection of epimorphisms by these objects. -/

@[expose] public noncomputable section
open CategoryTheory Limits Opposite AlgebraicGeometry AlgebraicGeometry.Scheme
universe u
namespace Ladic
set_option backward.isDefEq.respectTransparency false
variable (R : Type u) [CommRing R]

/-- Evaluation at the spectrum of an ind-etale algebra. -/
def splitCoverAbEvaluation (A : IndEtaleAlgebra R) :
    Sheaf (ProEt.topology (Spec (.of R))) Ab.{u + 1} ⥤ Ab.{u + 1} :=
  sheafToPresheaf (ProEt.topology (Spec (.of R))) Ab.{u + 1} ⋙
    (CategoryTheory.evaluation (Spec (.of R)).ProEtᵒᵖ Ab.{u + 1}).obj
      (op ((indEtaleAlgebraSpec R).obj (.op A)))

instance splitCoverAbEvaluation_preservesLimits (A : IndEtaleAlgebra R) :
    PreservesLimitsOfSize.{u + 1, u + 1} (splitCoverAbEvaluation R A) := by
  unfold splitCoverAbEvaluation
  infer_instance

/-- The split-cover lifting theorem applies to the underlying set map of
every epimorphism of pro-etale abelian sheaves. -/
theorem splitCoverAbEvaluation_preservesEpimorphisms (A : IndEtaleAlgebra R)
    (hA : HasSplitWeaklyEtaleCovers A.obj) :
    (splitCoverAbEvaluation R A).PreservesEpimorphisms := by
  constructor
  intro F G φ hφ
  letI := hφ
  letI : Sheaf.IsLocallySurjective φ :=
    (Sheaf.isLocallySurjective_iff_epi' Ab.{u + 1} φ).mpr hφ
  let ψ := (sheafCompose (ProEt.topology (Spec (.of R)))
    (forget Ab.{u + 1})).map φ
  exact (AddCommGrpCat.epi_iff_surjective _).mpr
    (splitWeaklyEtaleCovers_surjective_sections R A hA ψ)

/-- Surjectivity on the split affines detects an epimorphism on the entire
pro-etale site of Spec R. No splitting assumption on R is imposed. -/
theorem affineProetaleAb_epi_of_surjective_splitObjects
    {F G : Sheaf (ProEt.topology (Spec (.of R))) Ab.{u + 1}} (φ : F ⟶ G)
    (hφ : ∀ (A : IndEtaleAlgebra R), HasSplitWeaklyEtaleCovers A.obj →
      Function.Surjective ((splitCoverAbEvaluation R A).map φ)) : Epi φ := by
  let Q := sheafCompose (ProEt.topology (Spec (.of R))) (forget Ab.{u + 1}) ⋙
    (indEtaleAlgebraSheafEquiv R).inverse
  letI : Sheaf.IsLocallySurjective (Q.map φ) :=
    locallySurjective_of_surjective_splitObjects R (Q.map φ).hom hφ
  exact Q.epi_of_epi_map (inferInstance : Epi (Q.map φ))

end Ladic
