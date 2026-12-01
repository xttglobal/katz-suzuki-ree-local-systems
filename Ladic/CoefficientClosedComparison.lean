/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import Ladic.CoefficientDisjointSupport

@[expose] public section

/-! # The canonical geometric closed-boundary comparison

The geometric adjunction unit kills extension from a disjoint open. It
therefore factors uniquely and naturally through the constructed boundary
cokernel. This constructs the canonical comparison with pushforward of
inverse image, including for a closed immersion and its complement. Its
invertibility, the substantive comparison in Stacks 61.26.5 and
Bhatt--Scholze 6.1.11, remains a separate theorem.
-/

open CategoryTheory Limits Opposite AlgebraicGeometry AlgebraicGeometry.Scheme
universe u
set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true
namespace Ladic
variable {X Y Z : Scheme.{u}} (K : Type u) [CommRing K]
  [TopologicalSpace K] [IsTopologicalRing K]
  (j : Y ⟶ X) [IsOpenImmersion j] (i : Z ⟶ X)
  (h : Disjoint (Set.range j) (Set.range i))

include h in
/-- The geometric inverse-image unit kills extension from a disjoint open. -/
theorem largeCoefficientOpenCounit_comp_disjointUnit
    (M : SheafOfModules.{u + 1} (largeCoefficientRing X K)) :
    (largeCoefficientOpenExtensionAdjunction K j).counit.app M ≫
      (largeCoefficientPullbackAdjunction K i).unit.app M = 0 := by
  apply ((largeCoefficientOpenExtensionAdjunction K j).homEquiv _ _).injective
  exact (largeCoefficientOpenRestriction_pushforward_isZero K j i h _).eq_of_tgt _ _

/-- The canonical comparison from the boundary cokernel to geometric
pushforward of inverse image. Invertibility is a separate geometric theorem. -/
noncomputable def largeCoefficientDisjointBoundaryComparison :
    largeCoefficientOpenBoundaryFunctor K j ⟶
      largeCoefficientPullback K i ⋙ largeCoefficientPushforward K i where
  app M := cokernel.desc ((largeCoefficientOpenExtensionAdjunction K j).counit.app M)
    ((largeCoefficientPullbackAdjunction K i).unit.app M)
    (largeCoefficientOpenCounit_comp_disjointUnit K j i h M)
  naturality {M N} α := by
    apply (cancel_epi (cokernel.π ((largeCoefficientOpenExtensionAdjunction K j).counit.app M))).mp
    dsimp [largeCoefficientOpenBoundaryFunctor]
    simp

@[reassoc (attr := simp)]
theorem largeCoefficientDisjointBoundaryComparison_factor
    (M : SheafOfModules.{u + 1} (largeCoefficientRing X K)) :
    (largeCoefficientOpenBoundaryProjection K j).app M ≫
      (largeCoefficientDisjointBoundaryComparison K j i h).app M =
        (largeCoefficientPullbackAdjunction K i).unit.app M :=
  cokernel.π_desc _ _ _

theorem largeCoefficientDisjointBoundaryComparison_unique
    (τ : largeCoefficientOpenBoundaryFunctor K j ⟶
      largeCoefficientPullback K i ⋙ largeCoefficientPushforward K i)
    (hτ : ∀ M, (largeCoefficientOpenBoundaryProjection K j).app M ≫ τ.app M =
      (largeCoefficientPullbackAdjunction K i).unit.app M) :
    τ = largeCoefficientDisjointBoundaryComparison K j i h := by
  apply NatTrans.ext
  funext M
  apply (cancel_epi (cokernel.π ((largeCoefficientOpenExtensionAdjunction K j).counit.app M))).mp
  exact (hτ M).trans (largeCoefficientDisjointBoundaryComparison_factor K j i h M).symm

/-- The open complement of a closed immersion. -/
def closedImmersionOpenComplement (i : Z ⟶ X) [IsClosedImmersion i] : X.Opens :=
  ⟨(Set.range i)ᶜ, i.isClosedEmbedding.isClosed_range.isOpen_compl⟩

theorem closedImmersionOpenComplement_disjoint (i : Z ⟶ X) [IsClosedImmersion i] :
    Disjoint (Set.range (closedImmersionOpenComplement i).ι) (Set.range i) := by
  apply Set.disjoint_left.mpr
  rintro x ⟨y, rfl⟩ hy
  exact y.property hy

/-- Canonical comparison for a closed immersion and its open complement. -/
noncomputable def largeCoefficientClosedBoundaryComparison
    (i : Z ⟶ X) [IsClosedImmersion i] :
    largeCoefficientOpenBoundaryFunctor K (closedImmersionOpenComplement i).ι ⟶
      largeCoefficientPullback K i ⋙ largeCoefficientPushforward K i :=
  largeCoefficientDisjointBoundaryComparison K (closedImmersionOpenComplement i).ι i
    (closedImmersionOpenComplement_disjoint i)

/-- The geometric closed/open vanishing identity for continuous coefficients. -/
theorem largeCoefficientClosedOpen_pullback_pushforward_isZero
    (i : Z ⟶ X) [IsClosedImmersion i]
    (M : SheafOfModules.{u + 1} (largeCoefficientRing Z K)) :
    IsZero ((largeCoefficientPullback K (closedImmersionOpenComplement i).ι).obj
      ((largeCoefficientPushforward K i).obj M)) :=
  largeCoefficientOpenPullback_pushforward_isZero K _ i
    (closedImmersionOpenComplement_disjoint i) M

theorem largeCoefficientClosedOpen_pullback_extension_isZero
    (i : Z ⟶ X) [IsClosedImmersion i]
    (M : SheafOfModules.{u + 1} (largeCoefficientRing (closedImmersionOpenComplement i) K)) :
    IsZero ((largeCoefficientPullback K i).obj
      ((largeCoefficientOpenExtension K (closedImmersionOpenComplement i).ι).obj M)) :=
  largeCoefficientPullback_openExtension_isZero K _ i
    (closedImmersionOpenComplement_disjoint i) M

end Ladic
