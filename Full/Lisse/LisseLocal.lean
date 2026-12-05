/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Ladic.CoefficientLisseRestriction
import Ladic.CoefficientPullback
import Ladic.ProetaleCover
import Ladic.CoefficientOpenComposition
import Mathlib.CategoryTheory.Sites.CoversTop.Over

/-!
# Pullback and étale descent of lisse sheaves

The fields `pullLisse` and `descendLisse` of `Katz.PointedLisseFunctoriality`, proved.

* `Katz.FullLisse.pullLisse`: inverse image along any morphism of schemes preserves
  "lisse of rank `d`" (local freeness of rank `d` on the pro-étale site).
* `Katz.FullLisse.descendLisse`: if `p` is étale and surjective and `p^*A` is lisse of rank `d`,
  then so is `A`. This is the (trivial) locality of local freeness, cf. Bhatt–Scholze,
  *The pro-étale topology for schemes*, Prop. 6.8.4(5) ("lisse E-sheaves satisfy descent for
  pro-étale covers"); here only the descent of the *property* is used, which is formal.
-/

noncomputable section
namespace Katz.FullLisse
open CategoryTheory Limits AlgebraicGeometry AlgebraicGeometry.Scheme Ladic
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
universe u

section pull
variable {X Y : Scheme.{u}} (K : Type u) [CommRing K] [TopologicalSpace K] [IsTopologicalRing K]

/-- The library's `largeCoefficientPullback` is the module inverse image `coefficientModulePullback`
(both are left adjoint to the same pushforward). -/
def largeCoefficientPullbackIsoModulePullback (f : X ⟶ Y) :
    largeCoefficientPullback K f ≅ coefficientModulePullback (ULift.{u + 1} K) f :=
  Adjunction.leftAdjointUniq (largeCoefficientPullbackAdjunction K f)
    (coefficientModulePullbackAdjunction (ULift.{u + 1} K) f)

/-- **`pullLisse`.** Inverse image preserves lisse of rank `d`. -/
theorem pullLisse (f : X ⟶ Y) (A : SheafOfModules (largeCoefficientRing Y K)) (d : ℕ)
    (h : IsLisseOfRank A d) : IsLisseOfRank ((largeCoefficientPullback K f).obj A) d :=
  isLisseOfRank_of_iso ((largeCoefficientPullbackIsoModulePullback K f).app A).symm
    (coefficientModulePullback_isLisseOfRank (ULift.{u + 1} K) f A d h)

end pull

section slice
variable {Y : Scheme.{u}} (K : Type (u + 1)) [CommRing K] [TopologicalSpace K]
  [IsTopologicalRing K] (U : Y.ProEt)

/-- The slice equivalence sends the finite free module of rank `r` to the finite free module. -/
def sliceFiniteFreeIso (r : ℕ) :
    (proetaleSliceModuleEquivalence.{u, u + 1, u + 1} U K).functor.obj
        (finiteFree ((coefficientRing Y K).over U) r) ≅
      finiteFree (coefficientRing U.left K) r :=
  PreservesProduct.iso (proetaleSliceModuleEquivalence.{u, u + 1, u + 1} U K).functor
      (fun _ : Fin r => SheafOfModules.unit ((coefficientRing Y K).over U)) ≪≫
    Pi.mapIso (fun _ => Iso.refl _)

/-- A module whose slice restriction to `U` is finite free of rank `r` is finite free of rank `r`
on the slice over `U`. -/
def overIsoFiniteFreeOfSlice (M : SheafOfModules.{u + 1} (coefficientRing Y K)) (r : ℕ)
    (e : (coefficientSliceRestriction K U).obj M ≅ finiteFree (coefficientRing U.left K) r) :
    M.over U ≅ finiteFree ((coefficientRing Y K).over U) r :=
  (proetaleSliceModuleEquivalence.{u, u + 1, u + 1} U K).fullyFaithfulFunctor.preimageIso
    (e ≪≫ (sliceFiniteFreeIso K U r).symm)

end slice

section cover
variable {C D : Type*} [Category C] [Category D] {J : GrothendieckTopology C}
  {L : GrothendieckTopology D}

/-- An equivalence that preserves covering sieves carries a family covering the final object to
a family covering the final object. -/
theorem coversTop_map_of_equivalence (e : C ≌ D) (hG : CoverPreserving J L e.functor)
    {I : Type*} {V : I → C} (hV : J.CoversTop V) :
    L.CoversTop (fun i => e.functor.obj (V i)) := by
  intro Z
  have h₀ := hG.cover_preserve (hV (e.inverse.obj Z))
  have h₁ := L.pullback_stable (e.counitIso.inv.app Z) h₀
  apply L.superset_covering _ h₁
  rintro T f ⟨T₀, h, g, ⟨i, ⟨a⟩⟩, -⟩
  exact ⟨i, ⟨g ≫ e.functor.map a⟩⟩

end cover

section descend
variable {X Y : Scheme.{u}} (K : Type u) [CommRing K] [TopologicalSpace K] [IsTopologicalRing K]

/-- **`descendLisse`.** For `p` étale and surjective, if `p^*A` is lisse of rank `d` then `A` is
lisse of rank `d`. The trivialising cover of `X` composed with `p` trivialises `A`. -/
theorem descendLisse (p : X ⟶ Y) [Etale p] [Surjective p]
    (A : SheafOfModules (largeCoefficientRing Y K)) (d : ℕ)
    (h : IsLisseOfRank ((largeCoefficientPullback K p).obj A) d) : IsLisseOfRank A d := by
  obtain ⟨I, V, hV, hfree⟩ := h
  let W : Y.ProEt := ProEt.mk p
  haveI : Etale W.hom := inferInstanceAs (Etale p)
  haveI : Surjective W.hom := inferInstanceAs (Surjective p)
  have hW : (ProEt.topology Y).CoversTop (fun _ : Unit => W) :=
    proetale_etale_surjective_coversTop W
  letI : (proetaleSliceInverse W).IsContinuous (ProEt.topology W.left)
      ((ProEt.topology Y).over W) := proetaleSliceInverse_continuous W
  have hcp : CoverPreserving (ProEt.topology W.left) ((ProEt.topology Y).over W)
      (proetaleSliceEquivalence W).inverse :=
    CoverPreserving.of_isContinuous (proetaleSliceInverse W) (ProEt.topology W.left)
      ((ProEt.topology Y).over W)
  have hV' : ((ProEt.topology Y).over W).CoversTop
      (fun i => (proetaleSliceEquivalence W).symm.functor.obj (V i)) :=
    coversTop_map_of_equivalence (proetaleSliceEquivalence W).symm hcp hV
  have hcov := GrothendieckTopology.CoversTop.over hW (I' := fun _ => I)
    (Y := fun _ i => (proetaleSliceEquivalence W).symm.functor.obj (V i)) (fun _ => hV')
  refine ⟨(_ : Unit) × I, _, hcov, fun j => ?_⟩
  let i := j.2
  let U : Y.ProEt := ((proetaleSliceEquivalence W).symm.functor.obj (V i)).left
  -- slice restriction of `A` to `U` is the pullback along `(V i).hom ≫ p`
  let K' := ULift.{u + 1} K
  have e₁ : (coefficientSliceRestriction K' U).obj A ≅
      (largeCoefficientPullback K ((V i).hom ≫ p)).obj A :=
    (coefficientSliceRestrictionIsoPullback K' U).app A ≪≫
      ((largeCoefficientPullbackIsoModulePullback K ((V i).hom ≫ p)).app A).symm
  have e₂ : (largeCoefficientPullback K ((V i).hom ≫ p)).obj A ≅
      (coefficientSliceRestriction K' (V i)).obj ((largeCoefficientPullback K p).obj A) :=
    ((largeCoefficientPullbackCompIso K (V i).hom p).app A).symm ≪≫
      (largeCoefficientPullbackIsoModulePullback K (V i).hom).app _ ≪≫
        ((coefficientSliceRestrictionIsoPullback K' (V i)).app _).symm
  obtain ⟨t⟩ := hfree i
  have e₃ : (coefficientSliceRestriction K' (V i)).obj ((largeCoefficientPullback K p).obj A) ≅
      finiteFree (coefficientRing (V i).left K') d :=
    (proetaleSliceModuleEquivalence.{u, u + 1, u + 1} (V i) K').functor.mapIso t ≪≫
      sliceFiniteFreeIso K' (V i) d
  exact ⟨overIsoFiniteFreeOfSlice K' U A d (e₁ ≪≫ e₂ ≪≫ e₃)⟩

end descend

end Katz.FullLisse
