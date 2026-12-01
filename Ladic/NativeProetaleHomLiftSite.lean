/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Mathlib.CategoryTheory.Category.ULift
import Mathlib.CategoryTheory.Sites.Equivalence
import Mathlib.AlgebraicGeometry.Sites.ElladicCohomology

/-! An equivalent model of the unchanged small pro-etale site has hom
universe matching the original Ab coefficient universe. This permits
Mathlib's representable-cohomology/Mayer-Vietoris API without replacing
coefficients by smaller abelian groups. -/
noncomputable section
namespace Ladic
open CategoryTheory AlgebraicGeometry AlgebraicGeometry.Scheme Opposite
universe u
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true

abbrev NativeProetaleHomLift (X : Scheme.{u}) := ULiftHom.{u+1} X.ProEt

def nativeProetaleHomLiftSiteEquivalence (X : Scheme.{u}) :
    X.ProEt ≌ NativeProetaleHomLift X := ULiftHom.equiv

def nativeProetaleHomLiftTopology (X : Scheme.{u}) :
    GrothendieckTopology (NativeProetaleHomLift X) :=
  (nativeProetaleHomLiftSiteEquivalence X).inverse.inducedTopology (ProEt.topology X)

instance nativeProetaleHomLiftSite_inverseDense (X : Scheme.{u}) :
    (nativeProetaleHomLiftSiteEquivalence X).inverse.IsDenseSubsite
      (nativeProetaleHomLiftTopology X) (ProEt.topology X) := by
  unfold nativeProetaleHomLiftTopology
  infer_instance

def nativeProetaleHomLiftAbSheafEquivalence (X : Scheme.{u}) :
    Sheaf (ProEt.topology X) Ab.{u+1} ≌
      Sheaf (nativeProetaleHomLiftTopology X) Ab.{u+1} :=
  (nativeProetaleHomLiftSiteEquivalence X).sheafCongr
    (ProEt.topology X) (nativeProetaleHomLiftTopology X) Ab.{u+1}

theorem nativeProetaleHomLiftAbSheafEquivalence_sections
    (X : Scheme.{u}) (F : Sheaf (ProEt.topology X) Ab.{u+1}) (V : X.ProEt) :
    ((nativeProetaleHomLiftAbSheafEquivalence X).functor.obj F).obj.obj
      (op (ULiftHom.objUp V)) = F.obj.obj (op V) := rfl

end Ladic
