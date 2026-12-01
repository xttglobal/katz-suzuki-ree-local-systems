/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import GaussChartRationalAlgebra
import «Adic spaces».AffinoidRings
import Mathlib.CategoryTheory.MorphismProperty.Comma
import Mathlib.CategoryTheory.Sites.PrecoverageToGrothendieck
import Mathlib.RingTheory.Etale.Basic
import Mathlib.Topology.Algebra.Module.ModuleTopology

/-! The affinoid basis for the analytic étale site: finite étale maps and
rational localizations, with jointly surjective coverings on all the
points of Spa. The constructions make sense for general complete Tate
pairs; their interpretation as an étale site uses the usual sheafiness
and local-structure theorems for strictly affinoid algebras. -/
noncomputable section
namespace Katz.Affinoid
open ValuationSpectrum CategoryTheory
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 600000
universe u

structure TatePair where
  ring : Type u
  [commRing : CommRing ring]
  [uniform : UniformSpace ring]
  [uniformAdd : IsUniformAddGroup ring]
  [complete : CompleteSpace ring]
  [separated : T2Space ring]
  [tate : IsTateRing ring]
  plus : Subring ring
  integralElements : IsRingOfIntegralElements plus

attribute [instance] TatePair.commRing TatePair.uniform TatePair.uniformAdd TatePair.complete TatePair.separated TatePair.tate

namespace TatePair
structure Hom (A B : TatePair.{u}) where
  map : A.ring →+* B.ring
  cont : Continuous map
  integral : ∀ a ∈ A.plus, map a ∈ B.plus

@[ext] theorem Hom.ext {A B : TatePair} {f g : Hom A B} (h : f.map = g.map) : f = g := by
  cases f; cases g; cases h; rfl

instance : Category TatePair.{u} where
  Hom := Hom
  id A := ⟨RingHom.id A.ring,continuous_id,fun _ h => h⟩
  comp f g := ⟨g.map.comp f.map,g.cont.comp f.cont,fun a ha => g.integral _ (f.integral a ha)⟩

abbrev points (A : TatePair) := Spa A.ring A.plus
def Hom.points {A B : TatePair} (f : A ⟶ B) (x : B.points) : A.points :=
  ⟨comap f.map x.val,comap_isContinuous f.cont x.property.1,fun a ha => by
    simpa only [comap_vle,map_one] using x.property.2 _ (f.integral a ha)⟩

theorem Hom.points_continuous {A B : TatePair} (f : A ⟶ B) : Continuous (Hom.points f) :=
  ((comap_continuous f.map).comp continuous_subtype_val).subtype_mk _

/-- First take the integral closure of the algebraic plus-ring in
the localization, then take its closure in the separated completion
(Huber, *A generalization of formal schemes and rigid analytic
varieties*, §1). -/
def rationalIntegralGenerators (A : TatePair) (d : RationalDomain A.ring) : Subring (Localization.Away d.denominator) :=
  let l := algebraMap A.ring (Localization.Away d.denominator)
  Subring.closure ((l '' (A.plus : Set A.ring)) ∪
    (fun t => divByS t d.denominator) '' (d.numerators : Set A.ring))

def rationalUncompletedPlus (A : TatePair) (d : RationalDomain A.ring) : Subring (Localization.Away d.denominator) :=
  (integralClosure (rationalIntegralGenerators A d) (Localization.Away d.denominator)).toSubring

def rationalPlus (A : TatePair) (d : RationalDomain A.ring) : Subring d.Functions :=
  ((rationalUncompletedPlus A d).map d.completionMap).topologicalClosure

def RationalMap {A B : TatePair} (f : A ⟶ B) : Prop :=
  ∃ (d : RationalDomain A.ring) (e : d.Functions ≃+* B.ring),
    Continuous e ∧ Continuous e.symm ∧ e.toRingHom.comp d.restriction = f.map ∧
      (rationalPlus A d).map e.toRingHom = B.plus

def FiniteEtaleMap {A B : TatePair} (f : A ⟶ B) : Prop :=
  letI := f.map.toAlgebra
  letI := (f.map.comp A.plus.subtype).toAlgebra
  Module.Finite A.ring B.ring ∧ Algebra.Etale A.ring B.ring ∧ IsModuleTopology A.ring B.ring ∧
    (integralClosure A.plus B.ring).toSubring = B.plus

/-- The standard étale basis allows shrinking either affinoid and then
iterating. Every object is a ring map to a complete Huber pair. -/
inductive StandardMap : ∀ {A B : TatePair.{u}}, (A ⟶ B) → Prop
  | id (A : TatePair) : StandardMap (𝟙 A)
  | rational {A B : TatePair} (f : A ⟶ B) : RationalMap f → StandardMap f
  | finite {A B : TatePair} (f : A ⟶ B) : FiniteEtaleMap f → StandardMap f
  | comp {A B C : TatePair} (f : A ⟶ B) (g : B ⟶ C) : StandardMap f → StandardMap g → StandardMap (f ≫ g)

abbrev Neighborhood (A : TatePair.{u}) := ObjectProperty.FullSubcategory
  (fun B : Under A => StandardMap B.hom)

def etalePrecoverage (A : TatePair.{u}) : Precoverage (Neighborhood A)ᵒᵖ where
  coverings X R := ∀ x : X.unop.obj.right.points, ∃ (Y : (Neighborhood A)ᵒᵖ) (g : Y ⟶ X),
    R g ∧ x ∈ Set.range (Hom.points g.unop.hom.right)

def etaleTopology (A : TatePair.{u}) : GrothendieckTopology (Neighborhood A)ᵒᵖ :=
  (etalePrecoverage A).toGrothendieck

end TatePair
end Katz.Affinoid
