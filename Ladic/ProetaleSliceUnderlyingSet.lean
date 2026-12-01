/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import Ladic.ModuleUnderlyingSet
public import Ladic.ProetaleSliceEquivalence
public import Ladic.ProetaleSetRestriction

@[expose] public section
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry AlgebraicGeometry.Scheme
universe u
namespace Ladic
set_option backward.isDefEq.respectTransparency false
variable {X : Scheme.{u}} (U : X.ProEt) (K : Type (u + 1)) [CommRing K]
  [TopologicalSpace K] [IsTopologicalRing K]

/-- Underlying sets of modules on the slice, viewed on the covering scheme. -/
noncomputable def proetaleSliceUnderlyingSet :
    SheafOfModules.{u + 1} ((coefficientRing X K).over U) ⥤
      Sheaf (ProEt.topology U.left) (Type (u + 1)) :=
  moduleUnderlyingSet.{u + 1, u} ((coefficientRing X K).over U) ⋙
    (proetaleSliceSheafEquivalence U (Type (u + 1))).functor

noncomputable instance proetaleSliceUnderlyingSet_preservesFiniteLimits :
    PreservesFiniteLimits (proetaleSliceUnderlyingSet U K) := by
  unfold proetaleSliceUnderlyingSet
  infer_instance

/-- Slice restriction of the underlying unit gives the covering scheme's coefficients. -/
noncomputable def proetaleSliceUnitUnderlyingIso :
    (proetaleSliceUnderlyingSet U K).obj
      (SheafOfModules.unit ((coefficientRing X K).over U)) ≅
        (sheafCompose (ProEt.topology U.left) (forget RingCat.{u + 1})).obj
          (coefficientRing U.left K) := Iso.refl _

/-- Finite free modules on the slice have the expected underlying set sheaf. -/
noncomputable def proetaleSliceFiniteFreeUnderlyingIso (r : ℕ) :
    (proetaleSliceUnderlyingSet U K).obj
      (finiteFree ((coefficientRing X K).over U) r) ≅
        (moduleUnderlyingSet.{u + 1, u} (coefficientRing U.left K)).obj
          (finiteFree (coefficientRing U.left K) r) :=
  PreservesProduct.iso (proetaleSliceUnderlyingSet U K)
    (fun _ : Fin r => SheafOfModules.unit ((coefficientRing X K).over U)) ≪≫
      Pi.mapIso (fun _ => proetaleSliceUnitUnderlyingIso U K) ≪≫
        (finiteFreeUnderlyingSetIso.{u + 1, u} (coefficientRing U.left K) r).symm

/-- Forgetting a sliced module agrees with set-sheaf restriction. -/
noncomputable def proetaleSliceModuleUnderlyingIso
    (M : SheafOfModules.{u + 1} (coefficientRing X K)) :
    (proetaleSetRestriction U.hom).obj
      ((moduleUnderlyingSet.{u + 1, u} (coefficientRing X K)).obj M) ≅
        (proetaleSliceUnderlyingSet U K).obj (M.over U) := by
  refine ObjectProperty.isoMk _ ?_
  refine NatIso.ofComponents (fun V => Iso.refl _) ?_
  intro V W f
  exact (Category.comp_id _).trans (Category.id_comp _).symm

end Ladic
