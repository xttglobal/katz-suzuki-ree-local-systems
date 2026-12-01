/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import Ladic.CoveringBaseChange
public import Ladic.InvariantTransport
public import Ladic.PushforwardLimits
public import Ladic.CoefficientPullback

@[expose] public section
open CategoryTheory Limits AlgebraicGeometry AlgebraicGeometry.Scheme
universe u
set_option backward.isDefEq.respectTransparency false

namespace Ladic
universe v w
variable {X Y : Scheme.{u}} (f : X ⟶ Y) {K : Type v}
  [CommRing K] [TopologicalSpace K] [IsTopologicalRing K]
  {G : Type w} [Group G] {U : Y.ProEt}
  (a : G →* Aut U) (χ : G →* Kˣ)

/-- The geometric comparison intertwines the character-twisted deck actions. -/
theorem coveringBaseChangeMap_character (g : G) :
    (characterCoveringAction a χ g).hom ≫ coveringBaseChangeMap f K U =
      coveringBaseChangeMap f K U ≫ (coefficientPushforward f K).map
        (characterCoveringAction ((Functor.mapAut U (proetaleBaseChange f)).comp a) χ g).hom := by
  ext V s
  change C((U ⨯ V.unop).left, K) at s
  apply ContinuousMap.ext
  intro x
  change (χ g : K) * s ((prod.map (a g).inv (𝟙 V.unop)).left
      (baseChangeProductProjection f U V.unop x)) =
    (χ g : K) * s (baseChangeProductProjection f U V.unop
      ((prod.map ((proetaleBaseChange f).map (a g).inv)
        (𝟙 ((proetaleBaseChange f).obj V.unop))).left x))
  have h := baseChangeProductProjection_naturality f (a g).inv (𝟙 V.unop)
  rw [(proetaleBaseChange f).map_id] at h
  exact congrArg (fun y => (χ g : K) * s y) (congrArg (fun k => k x) h).symm
end Ladic

namespace Ladic
universe v w
variable {X Y : Scheme.{u}} (f : X ⟶ Y) {K : Type v}
  [CommRing K] [TopologicalSpace K] [IsTopologicalRing K]
  {G : Type w} [Group G] [Finite G] {U : Y.ProEt}
  (a : G →* Aut U) (χ : G →* Kˣ)

/-- The character-sheaf map adjoint to geometric pullback. -/
noncomputable def characterBaseChangeUnit :
    characterSheaf a χ ⟶ (coefficientPushforward f K).obj
      (characterSheaf ((Functor.mapAut U (proetaleBaseChange f)).comp a) χ) := by
  haveI : PreservesFiniteLimits (coefficientPushforward f K) :=
    ⟨fun A _ _ => modulePushforwardPreservesLimitsOfShape (coefficientBaseChange f K) A⟩
  apply invariantSheafTransportLift
    (characterCoveringAction ((Functor.mapAut U (proetaleBaseChange f)).comp a) χ)
    (coefficientPushforward f K) (characterSheafι a χ ≫ coveringBaseChangeMap f K U)
  intro g
  rw [Category.assoc, ← coveringBaseChangeMap_character, ← Category.assoc]
  exact congrArg (fun k => k ≫ coveringBaseChangeMap f K U)
    (invariantSheafι_fixed (characterCoveringAction a χ) g)

@[reassoc (attr := simp)]
theorem characterBaseChangeUnit_ι :
    characterBaseChangeUnit f a χ ≫ (coefficientPushforward f K).map
      (characterSheafι ((Functor.mapAut U (proetaleBaseChange f)).comp a) χ) =
    characterSheafι a χ ≫ coveringBaseChangeMap f K U := by
  haveI : PreservesFiniteLimits (coefficientPushforward f K) :=
    ⟨fun A _ _ => modulePushforwardPreservesLimitsOfShape (coefficientBaseChange f K) A⟩
  exact invariantSheafTransportLift_ι _ _ _ _
end Ladic
open CategoryTheory AlgebraicGeometry AlgebraicGeometry.Scheme
namespace Ladic
set_option backward.isDefEq.respectTransparency false
variable {X Y : Scheme.{u}} (K : Type u) [CommRing K]
  [TopologicalSpace K] [IsTopologicalRing K] (f : X ⟶ Y)

/-- Universe enlargement commutes with geometric coefficient direct image. -/
noncomputable def coefficientLiftPushforwardIso
    (M : SheafOfModules.{u} (coefficientRing X K)) :
    liftCoefficientModule ((coefficientPushforward f K).obj M) ≅
      (largeCoefficientPushforward K f).obj (liftCoefficientModule M) :=
  (SheafOfModules.fullyFaithfulForget _).preimageIso
    (PresheafOfModules.isoMk (fun V => Iso.refl _) (by intros; ext s; rfl))
end Ladic

namespace Ladic
variable {X Y : Scheme.{u}} (f : X ⟶ Y) {K : Type u}
  [CommRing K] [TopologicalSpace K] [IsTopologicalRing K]
  {G : Type*} [Group G] [Finite G] {U : Y.ProEt}
  (a : G →* Aut U) (χ : G →* Kˣ)

/-- The inverse-image comparison map to the sheaf of the base-changed cover.
This definition does not assert that the comparison is an isomorphism. -/
noncomputable def characterPullbackComparison :
    pullbackLiftedCoefficientModule K f (characterSheaf a χ) ⟶
      liftCoefficientModule
        (characterSheaf ((Functor.mapAut U (proetaleBaseChange f)).comp a) χ) :=
  (pullbackLiftedCoefficientModuleHomEquiv K f _ _).symm
    ((coefficientModuleLiftFunctor Y K).map (characterBaseChangeUnit f a χ) ≫
      (coefficientLiftPushforwardIso K f _).hom)

/-- The comparison is characterized by the geometric map on covering functions
and its induced map on fixed sections. -/
theorem characterPullbackComparison_adjunct :
    pullbackLiftedCoefficientModuleHomEquiv K f _ _ (characterPullbackComparison f a χ) =
      (coefficientModuleLiftFunctor Y K).map (characterBaseChangeUnit f a χ) ≫
        (coefficientLiftPushforwardIso K f _).hom :=
  Equiv.apply_symm_apply _ _
end Ladic
