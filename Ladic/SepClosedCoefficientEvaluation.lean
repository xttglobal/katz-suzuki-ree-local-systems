/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import Ladic.SplitCoverModuleExact
public import Ladic.ModuleSheafGrothendieck
public import Ladic.RightDerivedExactPostcomp
public import Ladic.StrictHenselianSplitCover
public import Ladic.StrictHenselianConsequences

@[expose] public noncomputable section
open CategoryTheory Limits Opposite AlgebraicGeometry AlgebraicGeometry.Scheme
universe u
namespace Ladic
set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true

instance largeCoefficientTerminalEvaluation_additive
    (X : Scheme.{u}) (L : Type u) [CommRing L]
    [TopologicalSpace L] [IsTopologicalRing L] :
    (SheafOfModules.evaluation.{u + 1} (largeCoefficientRing X L)
      (op (ProEt.mk (𝟙 X)))).Additive where
  map_add := by intros; rfl

private theorem proetaleObject_eq_of_hom_eq {X Y : Scheme.{u}}
    (f g : Y ⟶ X) (hf : WeaklyEtale f) (hg : WeaklyEtale g) (hfg : f = g) :
    (MorphismProperty.Over.mk ⊤ f hf : X.ProEt) =
      MorphismProperty.Over.mk ⊤ g hg := by
  subst g
  rfl

/-- The self algebra represents the terminal object of the small pro-étale
site. The spectrum map of its identity algebra map is the identity. -/
theorem indEtaleAlgebraSpec_self (R : Type u) [CommRing R] :
    (indEtaleAlgebraSpec R).obj (.op ⟨CommAlgCat.of R R, etale_isIndEtale R R⟩) =
      ProEt.mk (𝟙 (Spec (.of R))) := by
  change MorphismProperty.Over.mk ⊤
    (Spec.map (CommRingCat.ofHom (algebraMap R R))) _ = _
  apply proetaleObject_eq_of_hom_eq
  simp

/-- Transport evaluation exactness before substituting a concrete coefficient
ring, so the dependent module-category equality stays small. -/
private theorem moduleEvaluation_preservesHomology_of_eq
    (R : Type u) [CommRing R]
    (𝓡 : Sheaf (ProEt.topology (Spec (.of R))) RingCat.{u + 1})
    (U V : (Spec (.of R)).ProEt) (hUV : U = V)
    (hU : (SheafOfModules.evaluation.{u + 1} 𝓡 (op U)).PreservesHomology) :
    (SheafOfModules.evaluation.{u + 1} 𝓡 (op V)).PreservesHomology := by
  subst V
  exact hU

/-- Global evaluation on a separably closed field is exact for every
continuous coefficient ring: the field itself splits weakly étale
covers. Algebraic closedness is more than this proof needs. -/
theorem sepClosedCoefficientTerminalEvaluation_preservesHomology
    (K : Type u) [Field K] [IsSepClosed K]
    (L : Type u) [CommRing L] [TopologicalSpace L] [IsTopologicalRing L] :
    (SheafOfModules.evaluation.{u + 1} (largeCoefficientRing (Spec (.of K)) L)
      (op (ProEt.mk (𝟙 (Spec (.of K)))))).PreservesHomology := by
  let A : IndEtaleAlgebra K := ⟨CommAlgCat.of K K, etale_isIndEtale K K⟩
  haveI : StrictHenselianLocalRing K := sepClosed_strictHenselianLocal K
  have h := splitCoverModuleEvaluation_preservesHomology.{u, u + 1, u + 1}
    K A (strictHenselianLocal_splitCovers K) (largeCoefficientRing (Spec (.of K)) L)
  exact moduleEvaluation_preservesHomology_of_eq K
    (largeCoefficientRing (Spec (.of K)) L)
    ((indEtaleAlgebraSpec K).obj (.op A)) (ProEt.mk (𝟙 (Spec (.of K))))
    (indEtaleAlgebraSpec_self K) h

private theorem exactFunctor_rightDerived_succ_isZero
    {C D : Type*} [Category* C] [Category* D] [Abelian C] [Abelian D]
    [HasInjectiveResolutions C] (F : C ⥤ D) [F.Additive] [F.PreservesHomology]
    (M : C) (n : ℕ) : IsZero ((F.rightDerived (n + 1)).obj M) := by
  let I := injectiveResolution M
  have hz := (I.cocomplex_exactAt_succ n).isZero_homology
  exact (F.map_isZero hz).of_iso
    (I.isoRightDerivedObj F (n + 1) ≪≫ (exactFunctorHomologyIso F (n + 1)).app I.cocomplex)

/-- Positive right-derived global evaluation vanishes over a separably
closed field. This derives the evaluation functor itself, independently of
any structure-map higher-direct-image definition. -/
theorem sepClosedCoefficientTerminalCohomology_isZero
    (K : Type u) [Field K] [IsSepClosed K]
    (L : Type u) [CommRing L] [TopologicalSpace L] [IsTopologicalRing L]
    (M : SheafOfModules.{u + 1} (largeCoefficientRing (Spec (.of K)) L)) (n : ℕ) :
    IsZero (((SheafOfModules.evaluation.{u + 1} (largeCoefficientRing (Spec (.of K)) L)
      (op (ProEt.mk (𝟙 (Spec (.of K)))))).rightDerived (n + 1)).obj M) := by
  let F := SheafOfModules.evaluation.{u + 1} (largeCoefficientRing (Spec (.of K)) L)
    (op (ProEt.mk (𝟙 (Spec (.of K)))))
  letI : F.PreservesHomology := sepClosedCoefficientTerminalEvaluation_preservesHomology K L
  exact exactFunctor_rightDerived_succ_isZero F M n

end Ladic
