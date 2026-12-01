/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Ladic.ProetaleOpenExtension
import Ladic.ProetaleAffineOpenEpiDetection
import Ladic.ProetaleSheafCohomologySections
import Ladic.InjectiveResolutionMap
import Mathlib.CategoryTheory.Preadditive.Injective.Preserves

/-! An open restriction is exact and preserves injectives because its left
adjoint is exact extension by zero. Its cohomology therefore computes
derived evaluation at the chart object. -/
noncomputable section
namespace Ladic
open CategoryTheory CategoryTheory.Limits Opposite
  AlgebraicGeometry AlgebraicGeometry.Scheme
universe u
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true
variable {X Y : Scheme.{u}} (j : Y ⟶ X) [IsOpenImmersion j]

instance nativeOpenRestriction_additive : (proetaleOpenRestriction j).Additive where
  map_add := by intros; rfl

instance nativeOpenRestriction_preservesInjectiveObjects :
    (proetaleOpenRestriction j).PreservesInjectiveObjects :=
  Functor.preservesInjectiveObjects_of_adjunction_of_preservesMonomorphisms
    (proetaleOpenExtensionAdjunction j)

instance nativeOpenRestriction_preservesHomology :
    (proetaleOpenRestriction j).PreservesHomology := by
  letI := (proetaleOpenExtensionAdjunction j).isRightAdjoint
  letI := proetaleOpenRestriction_preservesEpimorphisms j
  exact Functor.preservesHomology_of_preservesEpis_and_kernels _

def nativeOpenRestrictionTerminalSectionsIso :
    proetaleOpenRestriction j ⋙
      (sheafSections (ProEt.topology Y) Ab.{u+1}).obj (op (ProEt.mk (𝟙 Y))) ≅
        (sheafSections (ProEt.topology X) Ab.{u+1}).obj (op (ProEt.mk j)) :=
  NatIso.ofComponents (fun F => by
    change F.obj.obj (op (ProEt.mk ((𝟙 Y) ≫ j))) ≅
      F.obj.obj (op (ProEt.mk j))
    let e : ProEt.mk j ≅ ProEt.mk ((𝟙 Y) ≫ j) :=
      MorphismProperty.Over.isoMk (Iso.refl Y) (by simp)
    exact F.obj.mapIso e.op) (by
      intro F G f
      change f.hom.app _ ≫ G.obj.map _ = F.obj.map _ ≫ f.hom.app _
      exact (f.hom.naturality _).symm)

instance nativeChartSections_additive :
    ((sheafSections (ProEt.topology X) Ab.{u+1}).obj (op (ProEt.mk j))).Additive where
  map_add := by intros; rfl

def nativeOpenCohomologyDerivedEvaluationAddEquiv
    (F : Sheaf (ProEt.topology X) Ab.{u+1}) (n : ℕ) :
    ((proetaleOpenRestriction j).obj F).H n ≃+
      ((((sheafSections (ProEt.topology X) Ab.{u+1}).obj
        (op (ProEt.mk j))).rightDerived n).obj F) :=
  (proetaleSheafCohomologySectionsAddEquiv Y
    ((proetaleOpenRestriction j).obj F) n).trans
      (((exactPrecompRightDerivedIso (proetaleOpenRestriction j)
        ((sheafSections (ProEt.topology Y) Ab.{u+1}).obj
          (op (ProEt.mk (𝟙 Y)))) n).app F).addCommGroupIsoToAddEquiv.trans
        (((rightDerivedNatIso _ (nativeOpenRestrictionTerminalSectionsIso j) n).app F).addCommGroupIsoToAddEquiv))

end Ladic
