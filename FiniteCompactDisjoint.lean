/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import FiniteCompactCohomology
import FiniteCompactBoundary
import ReeGeometryExhaustion

/-! Finite coproducts of compactified opens, including compatibility with
the arrows from compact to ordinary cohomology. -/
noncomputable section
universe v
namespace Katz.FiniteCompact
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry AlgebraicGeometry.Scheme Ladic
open Katz.GaussChartSpecialization
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true
set_option maxHeartbeats 1200000
set_option synthInstance.maxHeartbeats 160000
variable (E : Type) [Field E] [TopologicalSpace E] [IsTopologicalRing E]
variable {I : Type} [Fintype I] (U P : I → Scheme) (j : ∀ i, U i ⟶ P i)
  [∀ i, IsOpenImmersion (j i)] {Y : Scheme} (e : (∐ U) ≅ Y) (k : Y ⟶ ∐ P) [IsOpenImmersion k]
  (w : ∀ i, Sigma.ι U i ≫ e.hom ≫ k = j i ≫ Sigma.ι P i)

include w in
theorem componentSquare (i : I) : IsPullback (Sigma.ι U i ≫ e.hom) (j i) k (Sigma.ι P i) := by
  apply IsPullback.flip
  apply IsOpenImmersion.isPullback _ _ _ _ (by rw [Category.assoc,w])
  ext z
  obtain ⟨y,hy⟩ := e.schemeIsoToHomeo.surjective z
  obtain ⟨⟨b,x⟩,hx⟩ := (sigmaMk U).surjective y
  change e.hom y = z at hy
  subst y
  subst z
  rw [sigmaMk_mk]
  change (∃ a, (Sigma.ι P i) a = k (e.hom (Sigma.ι U b x))) ↔ ∃ a, (Sigma.ι U i ≫ e.hom) a = e.hom (Sigma.ι U b x)
  have image : k (e.hom (Sigma.ι U b x)) = Sigma.ι P b (j b x) := congrArg (fun f : U b ⟶ ∐ P => f x) (w b)
  rw [image]
  constructor
  · rintro ⟨y,hy⟩
    have idx := congrArg Sigma.fst ((sigmaι_eq_iff P i b _ _).mp hy)
    change i = b at idx
    subst b
    exact ⟨x,rfl⟩
  · rintro ⟨y,hy⟩
    have eq : (Sigma.ι U i) y = (Sigma.ι U b) x := e.schemeIsoToHomeo.injective hy
    have im := congrArg (fun f : U i ⟶ ∐ P => f y) (w i)
    exact ⟨(j i) y, im.symm.trans ((congrArg (fun a => k (e.hom a)) eq).trans image)⟩

local notation "unit" => fun X => SheafOfModules.unit (largeCoefficientRing X E)
abbrev boundaryOnUnit {X Z : Scheme} (f : X ⟶ Z) [IsOpenImmersion f] := largeCoefficientOpenBoundarySequence E f (unit Z)
local notation "boundary" => boundaryOnUnit E
local notation "H" => largeCoefficientGlobalCohomology E
local notation "F" => fun i => largeCoefficientPullback E (Sigma.ι P i)
local notation "squares" => componentSquare U P j e k w

include w in
def compactComponentIso (i : I) :
    (F i).obj (boundary k).X₁ ≅ (boundary (j i)).X₁ :=
  boundaryRestrictionIso E _ _ _ _ (squares i) _ ≪≫
    (largeCoefficientOpenExtension E (j i)).mapIso
      ((largeCoefficientOpenRestriction E (j i)).mapIso (largeCoefficientPullbackUnitIso E (Sigma.ι P i)))

theorem compactComponent_counit (i : I) :
    (compactComponentIso E U P j e k w i).hom ≫ (boundary (j i)).f =
      (F i).map (boundary k).f ≫ (largeCoefficientPullbackUnitIso E (Sigma.ι P i)).hom := by
  let a := largeCoefficientOpenExtensionAdjunction E (j i)
  let iso := largeCoefficientPullbackUnitIso E (Sigma.ι P i)
  have natural := a.counit.naturality iso.hom
  let b := boundaryRestrictionIso E _ _ _ _ (squares i) (unit (∐ P))
  change (b.hom ≫ (largeCoefficientOpenRestriction E (j i) ⋙ largeCoefficientOpenExtension E (j i)).map iso.hom) ≫
    a.counit.app (unit (P i)) = (F i).map (boundary k).f ≫ iso.hom
  rw [Category.assoc,natural,← Category.assoc]
  exact congrArg (fun u => u ≫ iso.hom) (boundaryRestriction_counit E _ _ _ _ (squares i) _)

include w in
def compactCoordinates : CompactHOne E k ≃ₗ[E] (∀ i, CompactHOne E (j i)) :=
  (cohomologyCoordinates E P 1 (boundary k).X₁).trans (LinearEquiv.piCongrRight (fun i =>
    ((H (P i) 1).mapIso (compactComponentIso E U P j e k w i)).toLinearEquiv))

def properCoordinates :
    (H (∐ P) 1).obj (unit (∐ P)) ≃ₗ[E] (∀ i, (H (P i) 1).obj (unit (P i))) :=
  (cohomologyCoordinates E P 1 _).trans (LinearEquiv.piCongrRight (fun i =>
    ((H (P i) 1).mapIso (largeCoefficientPullbackUnitIso E (Sigma.ι P i))).toLinearEquiv))

private theorem mapSquare_apply {C : Type*} [Category* C] {L : Type*} [Ring L] (T : C ⥤ ModuleCat.{v} L)
    {A B B' D : C} {ab : A ⟶ B} {bd : B ⟶ D} {ac : A ⟶ B'} {cd : B' ⟶ D} (eq : ab ≫ bd = ac ≫ cd) (x : T.obj A) :
    T.map bd (T.map ab x) = T.map cd (T.map ac x) := by
  rw [← Functor.map_comp_apply,eq,Functor.map_comp_apply]

theorem compactCoordinates_toProper (x : CompactHOne E k) (i : I) :
    properCoordinates E P (compactToProperHOne E k x) i =
      compactToProperHOne E (j i) (compactCoordinates E U P j e k w x i) := by
  let z := cohomologyCoordinates E P 1 (boundary k).X₁ x i
  let φ := compactComponentIso E U P j e k w i
  let f := (boundary k).f
  let u := (largeCoefficientPullbackUnitIso E (Sigma.ι P i)).hom
  change (H (P i) 1).map u (cohomologyCoordinates E P 1 _ ((H (∐ P) 1).map f x) i) =
    (H (P i) 1).map (boundary (j i)).f ((H (P i) 1).map φ.hom z)
  rw [cohomologyCoordinates_naturality]
  change (H (P i) 1).map u ((H (P i) 1).map ((F i).map f) z) = _
  apply mapSquare_apply (H (P i) 1)
  exact (compactComponent_counit E U P j e k w i).symm

theorem finiteDisjointCompactHOne : Ree.LaurentTower.FiniteDisjointCompactHOne E := by
  intro I _ U P j _ Y e k _ w injective
  let f := compactCoordinates E U P j e k w
  refine ⟨?_,⟨f⟩⟩
  intro x y h
  apply f.injective
  funext i
  apply injective i
  rw [← compactCoordinates_toProper,← compactCoordinates_toProper,h]

end Katz.FiniteCompact
