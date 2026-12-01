/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import Ladic.ClosedCoefficientPullbackExact
public import Ladic.CoefficientSchemeIsoGlobalCohomology
public import Ladic.CoefficientOpenComposition

/-! The affine closed inverse-image theorem proves injective
preservation. Domain isomorphisms and open-chart composition transport
that property. -/

@[expose] public noncomputable section
namespace Ladic
open CategoryTheory Limits AlgebraicGeometry
universe u v w
set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true

theorem injectiveObjects_of_natIso {C : Type v} {D : Type w}
    [Category C] [Category D] {F G : C ⥤ D} (e : F ≅ G)
    [F.PreservesInjectiveObjects] : G.PreservesInjectiveObjects where
  injective_obj {I} hI := Injective.of_iso (e.app I) (F.injective_obj_of_injective hI)

variable (L : Type u) [CommRing L] [TopologicalSpace L] [IsTopologicalRing L]
  {X Y Z : Scheme.{u}}

theorem largeCoefficientOpenPushforward_preservesInjectiveObjects
    (j : X ⟶ Y) [IsOpenImmersion j] :
    (largeCoefficientPushforward L j).PreservesInjectiveObjects :=
  Functor.preservesInjectiveObjects_of_adjunction_of_preservesMonomorphisms
    (largeCoefficientPullbackAdjunction L j)

theorem largeCoefficientCompositePushforward_preservesInjectiveObjects
    (f : X ⟶ Y) (g : Y ⟶ Z)
    [(largeCoefficientPushforward L f).PreservesInjectiveObjects]
    [(largeCoefficientPushforward L g).PreservesInjectiveObjects] :
    (largeCoefficientPushforward L (f ≫ g)).PreservesInjectiveObjects :=
  injectiveObjects_of_natIso (largeCoefficientPushforwardCompIso L f g)

theorem largeCoefficientSchemeIsoDomainPushforward_preservesInjectiveObjects
    (e : X ≅ Y) (q : Y ⟶ Z)
    [(largeCoefficientPushforward L q).PreservesInjectiveObjects] :
    (largeCoefficientPushforward L (e.hom ≫ q)).PreservesInjectiveObjects :=
  largeCoefficientCompositePushforward_preservesInjectiveObjects L e.hom q

theorem largeCoefficientPushforward_preservesInjectiveObjects_of_morphismEq
    (f g : X ⟶ Y) (h : f = g)
    [(largeCoefficientPushforward L f).PreservesInjectiveObjects] :
    (largeCoefficientPushforward L g).PreservesInjectiveObjects := by
  cases h
  infer_instance

end Ladic
