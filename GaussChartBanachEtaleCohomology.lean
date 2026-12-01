/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import GaussChartBanachEtaleEquiv
import Mathlib.Algebra.Category.Grp.AB
import Mathlib.CategoryTheory.Abelian.GrothendieckAxioms.Sheaf
import Mathlib.CategoryTheory.Abelian.GrothendieckCategory.HasExt
import Mathlib.CategoryTheory.Sites.SheafCohomology.Basic
import Mathlib.Algebra.Homology.DerivedCategory.Ext.MapBijective

/-! The analytic étale cohomology of a complete Tate pair. An isomorphism
of pairs transports abelian sheaves, constant coefficients and their
sheaf cohomology in every degree. -/
noncomputable section
namespace Katz.Affinoid.TatePair
open CategoryTheory CategoryTheory.Limits CategoryTheory.Abelian Opposite
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true
set_option maxHeartbeats 800000
universe u
variable {A B : TatePair.{u}}

def fullNeighborhood (A : TatePair.{u}) : Neighborhood A := ⟨Under.mk (𝟙 A),.id _⟩
def fullNeighborhood_initial (A : TatePair.{u}) : IsInitial (fullNeighborhood A) :=
  IsInitial.ofUniqueHom (fun Y => ObjectProperty.homMk (Under.mkIdInitial.to Y.obj))
    (fun Y t => ObjectProperty.hom_ext _ (Under.mkIdInitial.hom_ext t.hom (Under.mkIdInitial.to Y.obj)))

instance etaleAbelianGrothendieck (A : TatePair.{u}) :
    IsGrothendieckAbelian.{u+1} (Sheaf (etaleTopology A) Ab.{u+1}) := by
  have : EssentiallySmall.{u+1} (Neighborhood A)ᵒᵖ := inferInstance
  exact Sheaf.isGrothendieckAbelian_of_essentiallySmall _ _

variable (e : A ≅ B)

def neighborhoodConstantIso : constantSheaf (etaleTopology B) Ab.{u+1} ⋙ (neighborhoodSheafCongr e Ab.{u+1}).functor ≅ constantSheaf (etaleTopology A) Ab.{u+1} := by
  let t := (neighborhoodCongr e).op
  let U := op (fullNeighborhood B)
  have hU : IsTerminal U := (fullNeighborhood_initial B).op
  have hV : IsTerminal (t.functor.obj U) := IsTerminal.isTerminalObj t.functor U hU
  exact ((constantSheafAdj (etaleTopology B) _ hU).comp (neighborhoodSheafCongr e Ab.{u+1}).toAdjunction).leftAdjointUniq
    (constantSheafAdj (etaleTopology A) _ hV)

def neighborhoodCohomologyEquiv (F : Sheaf (etaleTopology B) Ab.{u+1}) (n : ℕ) :
    F.H n ≃+ ((neighborhoodSheafCongr e Ab.{u+1}).functor.obj F).H n := by
  let X := (constantSheaf (etaleTopology B) Ab.{u+1}).obj (AddCommGrpCat.of (ULift.{u+1} ℤ))
  let U := (neighborhoodSheafCongr e Ab.{u+1}).functor
  letI : U.Additive := {map_add := by intros; rfl}
  let g := U.mapExtAddHom X F n
  let eq := (neighborhoodConstantIso e).app (AddCommGrpCat.of (ULift.{u+1} ℤ))
  exact (AddEquiv.ofBijective g (U.mapExt_bijective_of_preservesInjectiveObjects X F n)).trans
    (((extFunctor n).mapIso eq.symm.op).app (U.obj F)).addCommGroupIsoToAddEquiv

end Katz.Affinoid.TatePair
