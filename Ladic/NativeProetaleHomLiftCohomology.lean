/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Ladic.NativeProetaleHomLiftSite
import Ladic.NativeRepresentableCohomologyDerivedSections
import Ladic.NativeProetaleOpenCohomologyDerivedEvaluation

/-! A derived comparison on the equivalent pro-etale site retains
original coefficient universes and the open restriction. -/
noncomputable section
namespace Ladic
open CategoryTheory CategoryTheory.Limits Opposite
  AlgebraicGeometry AlgebraicGeometry.Scheme
universe u
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true

instance nativeLiftedProetale_functorDense (X : Scheme.{u}) :
    (nativeProetaleHomLiftSiteEquivalence X).functor.IsDenseSubsite
      (ProEt.topology X) (nativeProetaleHomLiftTopology X) := by
  unfold nativeProetaleHomLiftTopology
  infer_instance

instance nativeLiftedProetale_hasSheafify (X : Scheme.{u}) :
    HasSheafify (nativeProetaleHomLiftTopology X) Ab.{u+1} := by
  letI : (nativeProetaleHomLiftSiteEquivalence X).symm.inverse.IsDenseSubsite
      (ProEt.topology X) (nativeProetaleHomLiftTopology X) := by
    change (nativeProetaleHomLiftSiteEquivalence X).functor.IsDenseSubsite
      (ProEt.topology X) (nativeProetaleHomLiftTopology X)
    exact nativeLiftedProetale_functorDense X
  exact (nativeProetaleHomLiftSiteEquivalence X).symm.hasSheafify
    (nativeProetaleHomLiftTopology X) (ProEt.topology X) Ab.{u+1}

instance nativeLiftedProetale_isGrothendieckAbelian (X : Scheme.{u}) :
    IsGrothendieckAbelian.{u+1}
      (Sheaf (nativeProetaleHomLiftTopology X) Ab.{u+1}) :=
  IsGrothendieckAbelian.of_equivalence (nativeProetaleHomLiftAbSheafEquivalence X)

instance nativeLiftedProetaleSheafFunctor_additive (X : Scheme.{u}) :
    (nativeProetaleHomLiftAbSheafEquivalence X).functor.Additive where
  map_add := by intros; rfl

def nativeProetaleHomLiftEvaluationIso (X : Scheme.{u}) (V : X.ProEt) :
    (nativeProetaleHomLiftAbSheafEquivalence X).functor ⋙
      (sheafSections (nativeProetaleHomLiftTopology X) Ab.{u+1}).obj
        (op (ULiftHom.objUp V)) ≅
      (sheafSections (ProEt.topology X) Ab.{u+1}).obj (op V) :=
  NatIso.ofComponents (fun _ => Iso.refl _) (by intros; rfl)

instance nativeProetaleObjectEvaluation_additive (X : Scheme.{u}) (V : X.ProEt) :
    ((sheafSections (ProEt.topology X) Ab.{u+1}).obj (op V)).Additive where
  map_add := by intros; rfl

def nativeProetaleHomLiftRepresentableDerivedAddEquiv
    (X : Scheme.{u}) (F : Sheaf (ProEt.topology X) Ab.{u+1})
    (V : X.ProEt) (n : ℕ) :
    ((nativeProetaleHomLiftAbSheafEquivalence X).functor.obj F).H' n
        (ULiftHom.objUp V) ≃+
      ((((sheafSections (ProEt.topology X) Ab.{u+1}).obj (op V)).rightDerived n).obj F) :=
  (nativeRepresentableCohomologyDerivedSectionsAddEquiv
    (nativeProetaleHomLiftTopology X)
    ((nativeProetaleHomLiftAbSheafEquivalence X).functor.obj F)
    (ULiftHom.objUp V) n).trans
      (((exactPrecompRightDerivedIso
        (nativeProetaleHomLiftAbSheafEquivalence X).functor
        ((sheafSections (nativeProetaleHomLiftTopology X) Ab.{u+1}).obj
          (op (ULiftHom.objUp V))) n).app F).addCommGroupIsoToAddEquiv.trans
        (((rightDerivedNatIso _ (nativeProetaleHomLiftEvaluationIso X V) n).app F).addCommGroupIsoToAddEquiv))

def nativeProetaleHomLiftGlobalCohomologyAddEquiv
    (X : Scheme.{u}) (F : Sheaf (ProEt.topology X) Ab.{u+1}) (n : ℕ) :
    ((nativeProetaleHomLiftAbSheafEquivalence X).functor.obj F).H' n
        (ULiftHom.objUp (ProEt.mk (𝟙 X))) ≃+ F.H n :=
  (nativeProetaleHomLiftRepresentableDerivedAddEquiv X F (ProEt.mk (𝟙 X)) n).trans
    (proetaleSheafCohomologySectionsAddEquiv X F n).symm

def nativeProetaleHomLiftOpenCohomologyAddEquiv
    {X Y : Scheme.{u}} (j : Y ⟶ X) [IsOpenImmersion j]
    (F : Sheaf (ProEt.topology X) Ab.{u+1}) (n : ℕ) :
    ((nativeProetaleHomLiftAbSheafEquivalence X).functor.obj F).H' n
        (ULiftHom.objUp (ProEt.mk j)) ≃+
      ((proetaleOpenRestriction j).obj F).H n :=
  (nativeProetaleHomLiftRepresentableDerivedAddEquiv X F (ProEt.mk j) n).trans
    (nativeOpenCohomologyDerivedEvaluationAddEquiv j F n).symm

end Ladic
