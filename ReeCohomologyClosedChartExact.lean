/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import ReeCohomologyClosedChart
import Ladic.CoefficientStratifiedMono
import Ladic.CoefficientClosedTargetInOpen
import Ladic.CoefficientBoundaryUnitNormalization
import Ladic.SchemeIsoClosedBoundaryTarget
import Ladic.CoherentAffineClosedCoefficientExact
import Ladic.CoherentSchemeIsoDomainExact
import Ladic.CoherentSupportedCoefficientExact
import Ladic.CoefficientClosedDomainInjectives

/-! Exact inverse and direct images for closed subschemes contained in
an affine open chart. The open direct image is used on sheaves supported
on the indicated closed subscheme. -/
noncomputable section
namespace Katz.FiniteBoundary.ClosedChart
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry AlgebraicGeometry.Scheme Ladic
set_option autoImplicit false
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true
set_option maxHeartbeats 650000
variable (E : Type) [CommRing E] [TopologicalSpace E] [IsTopologicalRing E] [T1Space E]

private theorem affineClosedPullback_map_unit_isIso
    (R : Type) [CommRing R] (I : Ideal R) (hI : I.FG)
    (L : Type) [CommRing L] [TopologicalSpace L] [IsTopologicalRing L] [T1Space L]
    (M : SheafOfModules.{1} (largeCoefficientRing (Spec (.of R)) L)) :
    IsIso ((largeCoefficientPullback L
      (Spec.map (CommRingCat.ofHom (Ideal.Quotient.mk I)))).map
        ((largeCoefficientPullbackAdjunction L
          (Spec.map (CommRingCat.ofHom (Ideal.Quotient.mk I)))).unit.app M)) := by
  let q := Spec.map (CommRingCat.ofHom (Ideal.Quotient.mk I))
  let j := (closedImmersionOpenComplement q).ι
  let F := largeCoefficientPullback L q
  letI : F.IsLeftAdjoint := (largeCoefficientPullbackAdjunction L q).isLeftAdjoint
  have hs := (largeCoefficientClosedLocalizationSequence_shortExact R I hI L M).map_of_exact F
  apply hs.isIso_g_iff.mpr
  exact largeCoefficientPullback_openExtension_isZero L j q
    (closedImmersionOpenComplement_disjoint q) _

private theorem closedInOpenPullback_map_unit_isIso
    (L : Type) [CommRing L] [TopologicalSpace L] [IsTopologicalRing L]
    {Z U X : Scheme} (q : Z ⟶ U) (j : U ⟶ X) [IsOpenImmersion j]
    (hq : ∀ N : SheafOfModules.{1} (largeCoefficientRing U L),
      IsIso ((largeCoefficientPullback L q).map
        ((largeCoefficientPullbackAdjunction L q).unit.app N)))
    (M : SheafOfModules.{1} (largeCoefficientRing X L)) :
    IsIso ((largeCoefficientPullback L (q ≫ j)).map
      ((largeCoefficientPullbackAdjunction L (q ≫ j)).unit.app M)) := by
  let F := largeCoefficientPullback L q
  let G := largeCoefficientPullback L j
  let t := largeCoefficientClosedTargetInOpenIso L q j M
  have ht := congrArg F.map (largeCoefficientClosedTargetInOpenIso_unit L q j M)
  rw [F.map_comp] at ht
  have hcomp : IsIso (F.map (G.map ((largeCoefficientPullbackAdjunction L (q ≫ j)).unit.app M)) ≫
      F.map t.hom) := by
    rw [ht]
    exact hq (G.obj M)
  have hleft : IsIso (F.map (G.map
      ((largeCoefficientPullbackAdjunction L (q ≫ j)).unit.app M))) :=
    (isIso_comp_right_iff _ (F.map t.hom)).mp hcomp
  haveI : IsIso ((G ⋙ F).map
      ((largeCoefficientPullbackAdjunction L (q ≫ j)).unit.app M)) := by
    simpa only [Functor.comp_map] using hleft
  exact (NatIso.isIso_map_iff (largeCoefficientPullbackCompIso L q j)
    ((largeCoefficientPullbackAdjunction L (q ≫ j)).unit.app M)).mp inferInstance

variable {Z X W : Scheme} {z : Z ⟶ X} (c : ClosedChart z)
local notation "q" => Spec.map (CommRingCat.ofHom (Ideal.Quotient.mk c.I))

def pullbackIso :
    (largeCoefficientPullback E c.chart ⋙ largeCoefficientPullback E q) ⋙
      largeCoefficientPullback E c.e.hom ≅ largeCoefficientPullback E z :=
  Functor.associator _ _ _ ≪≫ Functor.isoWhiskerLeft _
    (largeCoefficientPullbackCompIso E c.e.hom q) ≪≫
    largeCoefficientPullbackCompIso E (c.e.hom ≫ q) c.chart ≪≫
    eqToIso (congrArg (largeCoefficientPullback E) c.factor)

include c

theorem pullback_preservesFiniteLimits : PreservesFiniteLimits (largeCoefficientPullback E z) := by
  let F := largeCoefficientPullback E c.chart
  let G := largeCoefficientPullback E q
  let H := largeCoefficientPullback E c.e.hom
  letI : PreservesFiniteLimits F := largeCoefficientOpenPullback_preservesFiniteLimits E _
  letI : PreservesFiniteLimits G := largeCoefficientClosedPullback_preservesFiniteLimits c.R c.I E
  letI : H.IsEquivalence := largeCoefficientSchemeIsoPullback_isEquivalence E c.e
  letI : PreservesFiniteLimits H := inferInstance
  letI : PreservesFiniteLimits (F ⋙ G) := comp_preservesFiniteLimits F G
  letI : PreservesFiniteLimits ((F ⋙ G) ⋙ H) := comp_preservesFiniteLimits _ _
  exact preservesFiniteLimits_of_natIso (pullbackIso E c)

theorem pullback_unit_isIso (M : SheafOfModules.{1} (largeCoefficientRing X E)) :
    IsIso ((largeCoefficientPullback E z).map ((largeCoefficientPullbackAdjunction E z).unit.app M)) := by
  have hlocal (A : SheafOfModules.{1} (largeCoefficientRing (Spec c.R) E)) :
      IsIso ((largeCoefficientPullback E (c.e.hom ≫ q)).map
        ((largeCoefficientPullbackAdjunction E (c.e.hom ≫ q)).unit.app A)) := by
    let T := largeCoefficientSchemeIsoClosedTarget E c.e q A
    let F := largeCoefficientPullback E q ⋙ largeCoefficientPullback E c.e.hom
    have ht := congrArg F.map (largeCoefficientSchemeIsoClosedTarget_unit E c.e q A)
    rw [F.map_comp] at ht
    letI := affineClosedPullback_map_unit_isIso c.R c.I c.fg E A
    haveI : IsIso (F.map ((largeCoefficientPullbackAdjunction E q).unit.app A)) :=
      inferInstanceAs (IsIso ((largeCoefficientPullback E c.e.hom).map
        ((largeCoefficientPullback E q).map ((largeCoefficientPullbackAdjunction E q).unit.app A))))
    haveI : IsIso (F.map ((largeCoefficientPullbackAdjunction E (c.e.hom ≫ q)).unit.app A) ≫
        F.map T.hom) := ht.symm ▸ inferInstance
    haveI : IsIso (F.map ((largeCoefficientPullbackAdjunction E (c.e.hom ≫ q)).unit.app A)) :=
      (isIso_comp_right_iff _ (F.map T.hom)).mp inferInstance
    exact (NatIso.isIso_map_iff (largeCoefficientPullbackCompIso E c.e.hom q)
      ((largeCoefficientPullbackAdjunction E (c.e.hom ≫ q)).unit.app A)).mp inferInstance
  exact c.factor ▸ closedInOpenPullback_map_unit_isIso E (c.e.hom ≫ q) c.chart hlocal M

theorem pushforward_preservesInjectiveObjects :
    (largeCoefficientPushforward E z).PreservesInjectiveObjects := by
  letI : (largeCoefficientPushforward E q).PreservesInjectiveObjects :=
    largeCoefficientClosedPushforward_preservesInjectiveObjects c.R c.I E
  letI : (largeCoefficientPushforward E (c.e.hom ≫ q)).PreservesInjectiveObjects :=
    largeCoefficientSchemeIsoDomainPushforward_preservesInjectiveObjects E c.e q
  letI : (largeCoefficientPushforward E c.chart).PreservesInjectiveObjects :=
    largeCoefficientOpenPushforward_preservesInjectiveObjects E c.chart
  letI := largeCoefficientCompositePushforward_preservesInjectiveObjects E (c.e.hom ≫ q) c.chart
  exact largeCoefficientPushforward_preservesInjectiveObjects_of_morphismEq E _ z c.factor

theorem covered (j : W ⟶ X) (complement : Set.range z = (Set.range j)ᶜ) (x : X) :
    x ∈ Set.range c.chart ∨ x ∈ Set.range j := by
  by_cases hx : x ∈ Set.range j
  · exact Or.inr hx
  · have hz : x ∈ Set.range z := complement.symm ▸ hx
    obtain ⟨v,rfl⟩ := hz
    exact Or.inl ⟨(c.e.hom ≫ q) v, congrArg (fun f : Z ⟶ X => f v) c.factor⟩

theorem pushforward_preservesHomology (j : W ⟶ X) [IsOpenImmersion j]
    (complement : Set.range z = (Set.range j)ᶜ) :
    (largeCoefficientPushforward E z).PreservesHomology := by
  letI : (largeCoefficientPushforward E q).PreservesHomology :=
    coherentFgClosedCoefficientPushforward_preservesHomology c.R c.I c.fg E
  letI : (largeCoefficientPushforward E (c.e.hom ≫ q)).PreservesHomology :=
    coherentLargeCoefficientSchemeIsoDomainPushforward_preservesHomology E c.e q
  have hd : Disjoint (Set.range j) (Set.range ((c.e.hom ≫ q) ≫ c.chart)) := by
    rw [c.factor, complement]; exact disjoint_compl_right
  letI : (largeCoefficientPushforward E ((c.e.hom ≫ q) ≫ c.chart)).PreservesHomology :=
    coherentLargeCoefficientSupportedOpenPushforward_preservesHomology E (c.e.hom ≫ q)
      c.chart j (c.covered j complement) hd
  exact coherentLargeCoefficientPushforward_preservesHomology_of_morphismEq E _ z c.factor

end Katz.FiniteBoundary.ClosedChart
