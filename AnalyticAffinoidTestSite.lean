/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import AffinoidEtaleSite
import GaussChartSpecialization
import Mathlib.CategoryTheory.Elements
import Mathlib.AlgebraicGeometry.AffineScheme

/-! Affinoid tests of the analytification of a finite-type scheme over a
rank-one valued field. Working in affine opens allows gluing an algebraic
compactification without requiring a global map of schemes on every
analytic test. The generating covers are jointly surjective standard
étale maps of complete affinoid pairs. -/
noncomputable section
namespace Katz.AnalyticSite
open AlgebraicGeometry CategoryTheory Ladic Katz.Affinoid
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 450000
set_option synthInstance.maxHeartbeats 60000
set_option Elab.async false
variable {L : Type} [Field L] (v : Valuation L NNReal) {X : Scheme.{0}} (p : X ⟶ Spec (.of L))

structure Test (M : TatePair.{0}) where
  ground : L →+* M.ring
  cont : Continuous (fun b : WithAbs (valuationRealAbsoluteValue v) => ground b.ofAbs)
  integral : ∀ b : v.valuationSubring, ground b.val ∈ M.plus
  point : Spec (.of M.ring) ⟶ X
  overField : point ≫ p = Spec.map (CommRingCat.ofHom ground)
  affine : ∃ U : X.Opens, IsAffineOpen U ∧ Set.range point ⊆ (U : Set X)

@[ext] theorem Test.ext {M : TatePair.{0}} {x y : Test v p M}
    (ground : x.ground = y.ground) (point : x.point = y.point) : x = y := by
  cases x; cases y; cases ground; cases point; rfl

def Test.restrict {M N : TatePair.{0}} (x : Test v p M) (f : M ⟶ N) : Test v p N where
  ground := f.map.comp x.ground
  cont := f.cont.comp x.cont
  integral b := f.integral _ (x.integral b)
  point := Spec.map (CommRingCat.ofHom f.map) ≫ x.point
  overField := by rw [Category.assoc,x.overField,← Spec.map_comp]; rfl
  affine := by
    obtain ⟨U,aff,r⟩ := x.affine
    exact ⟨U,aff,fun _ ⟨z,h⟩ => r ⟨_,h⟩⟩

theorem Test.restrict_id {M : TatePair.{0}} (x : Test v p M) :
    Test.restrict v p x (𝟙 M) = x := by
  refine Test.ext v p ?_ ?_
  · rfl
  exact (congrArg (fun g : Spec (.of M.ring) ⟶ Spec (.of M.ring) => g ≫ x.point)
    (Spec.map_id (.of M.ring))).trans (Category.id_comp _)

theorem Test.restrict_comp {M N Q : TatePair.{0}} (x : Test v p M) (f : M ⟶ N) (g : N ⟶ Q) :
    Test.restrict v p x (f ≫ g) = Test.restrict v p (Test.restrict v p x f) g := by
  refine Test.ext v p ?_ ?_
  · rfl
  exact (congrArg (fun h : Spec (.of Q.ring) ⟶ Spec (.of M.ring) => h ≫ x.point)
    (Spec.map_comp (CommRingCat.ofHom f.map) (CommRingCat.ofHom g.map))).trans (Category.assoc _ _ _)

def tests : TatePair.{0} ⥤ Type 0 where
  obj := Test v p
  map f := TypeCat.ofHom (fun x => Test.restrict v p x f)
  map_id M := ConcreteCategory.hom_ext _ _ (fun (x : Test v p M) => Test.restrict_id v p x)
  map_comp f g := ConcreteCategory.hom_ext _ _ (fun x => Test.restrict_comp v p x f g)

abbrev AffinoidTests := (tests v p).Elements

def precoverage : Precoverage (AffinoidTests v p)ᵒᵖ where
  coverings M R := ∀ z : M.unop.1.points, ∃ (N : (AffinoidTests v p)ᵒᵖ) (g : N ⟶ M),
    R g ∧ TatePair.StandardMap g.unop.val ∧ z ∈ Set.range (TatePair.Hom.points g.unop.val)

def topology : GrothendieckTopology (AffinoidTests v p)ᵒᵖ := (precoverage v p).toGrothendieck

variable {A : Type} [CommRing A] (base : L →+* A) (j : Spec (.of A) ⟶ X) [IsOpenImmersion j]
  (square : j ≫ p = Spec.map (CommRingCat.ofHom base))

def affineTest (M : TatePair.{0}) (e : A →+* M.ring)
    (cont : Continuous (fun b : WithAbs (valuationRealAbsoluteValue v) => (e.comp base) b.ofAbs))
    (ground : ∀ b : v.valuationSubring, (e.comp base) b.val ∈ M.plus) : AffinoidTests v p :=
  ⟨M,{
    ground := e.comp base,cont := cont,integral := ground
    point := Spec.map (CommRingCat.ofHom e) ≫ j
    overField := by rw [Category.assoc,square,← Spec.map_comp]; rfl
    affine := ⟨j.opensRange,isAffineOpen_opensRange j,fun _ ⟨z,h⟩ => ⟨_,h⟩⟩}⟩

theorem factorMap_unique {M : TatePair.{0}} (a b : A →+* M.ring)
    (eq : Spec.map (CommRingCat.ofHom a) ≫ j = Spec.map (CommRingCat.ofHom b) ≫ j) : a = b := by
  have h := (cancel_mono j).mp eq
  exact congrArg CommRingCat.Hom.hom (Spec.map_injective h)

end Katz.AnalyticSite
