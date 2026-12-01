/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import CoverLiftingInverseImage
import GaussChartEtaleSpecializationSite
import GaussChartBanachEtaleCohomology
import Mathlib.Algebra.Homology.DerivedCategory.Ext.Map
import Mathlib.Algebra.Homology.ShortComplex.ExactFunctor

/-! The specialization and analytification morphisms induce the pullback
on abelian sheaf cohomology. The only site hypothesis here is étale
covering refinement on the reduced affinoid test rings. -/
noncomputable section
namespace Katz.AnalyticSite
open CategoryTheory CategoryTheory.Limits CategoryTheory.Abelian Opposite AlgebraicGeometry
set_option backward.isDefEq.respectTransparency false
set_option quotPrecheck false
set_option maxHeartbeats 750000
variable {C D : Type 1} [Category.{0} C] [Category.{0} D] (G : C ⥤ D)
    (J : GrothendieckTopology C) (K : GrothendieckTopology D) [G.IsCocontinuous J K]
local instance genericSiteGrothendieck : IsGrothendieckAbelian.{1} (Sheaf J Ab.{1}) := by
  have : EssentiallySmall.{1} C := inferInstance
  exact Sheaf.isGrothendieckAbelian_of_essentiallySmall _ _
local notation "F" => reductionInverseImage G J K Ab.{1}
def geometricCohomology (Λ : Ab.{1}) (i : ℕ) :
    ((constantSheaf K Ab.{1}).obj Λ).H.{1} i →+ ((constantSheaf J Ab.{1}).obj Λ).H.{1} i := by
  letI : (F).IsLeftAdjoint := (reductionAdjunction G J K Ab.{1}).isLeftAdjoint
  letI : (F).Additive := Functor.additive_of_preserves_binary_products F
  let X := (constantSheaf K Ab.{1}).obj (AddCommGrpCat.of (ULift.{1} ℤ))
  let Y := (constantSheaf K Ab.{1}).obj Λ
  let e := reductionConstantIso G J K Ab.{1}
  let a := e.app (AddCommGrpCat.of (ULift.{1} ℤ))
  let b := e.app Λ
  let m := (F).mapExtAddHom X Y i
  let pre := (((extFunctor i).mapIso a.symm.op).app ((F).obj Y)).addCommGroupIsoToAddEquiv
  exact (Sheaf.H.map b.hom i).comp (pre.toAddMonoidHom.comp m)

variable {B R : Type} [CommRing B] [CommRing R] (V : Katz.Affinoid.TatePair.{0}) (b : B →+* V.plus) (π : B) (s : R →+* B)
open Katz.Affinoid.TatePair
local notation "G₀" => formalReductionOnBasis V b π s
local notation "J₀" => etaleTopology V
local notation "K₀" => Scheme.etaleTopology.over (Spec (.of R))

/-- A degree-i pullback from big étale cohomology to the analytic
étale cohomology of the same chart, with any abelian coefficient. -/
def chartSpecializationH [(G₀).IsCocontinuous J₀ K₀] (Λ : Ab.{1}) (i : ℕ) :=
  geometricCohomology G₀ J₀ K₀ Λ i

end Katz.AnalyticSite
