/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Ladic.AbelianSheafTorsorSliceRestriction
import Ladic.AbelianSheafTorsorSiteEquivalence
import Ladic.ProetaleSetRestriction

/-! Original torsors restrict to weakly etale scheme objects by the
slice equivalence. Carrier, coefficients and action are the original
restrictions; their local sections are inherited. -/

noncomputable section
namespace Ladic
open CategoryTheory AlgebraicGeometry AlgebraicGeometry.Scheme
universe u
variable {X : Scheme.{u}} {F : Sheaf (ProEt.topology X) Ab.{u+1}}

def nativeProetaleCanonicalObject (U : X.ProEt) : X.ProEt :=
  @ProEt.mk X U.left U.hom U.prop

def nativeProetaleAbelianRestrictionFunctor (U : X.ProEt) :
    Sheaf (ProEt.topology X) Ab.{u+1} ⥤ Sheaf (ProEt.topology U.left) Ab.{u+1} := by
  letI : WeaklyEtale U.hom := U.prop
  letI : (proetaleCompose U.hom).IsContinuous (ProEt.topology U.left) (ProEt.topology X) :=
    proetaleCompose_continuous U.hom
  exact (proetaleCompose U.hom).sheafPushforwardContinuous Ab.{u+1}
    (ProEt.topology U.left) (ProEt.topology X)

def nativeProetaleAbelianTorsorRestriction (U : X.ProEt) (P : AbelianSheafTorsor F) :
    AbelianSheafTorsor ((nativeProetaleAbelianRestrictionFunctor U).obj F) := by
  letI : WeaklyEtale U.hom := U.prop
  letI : (proetaleCompose U.hom).IsContinuous (ProEt.topology U.left) (ProEt.topology X) :=
    proetaleCompose_continuous U.hom
  let U₀ := nativeProetaleCanonicalObject U
  let e := (proetaleSliceEquivalence U₀).symm
  letI : e.functor.IsContinuous (ProEt.topology U.left) ((ProEt.topology X).over U₀) :=
    proetaleSliceInverse_continuous U₀
  letI : e.functor.IsDenseSubsite (ProEt.topology U.left) ((ProEt.topology X).over U₀) :=
    proetaleSliceInverse_dense U₀
  exact @AbelianSheafTorsor.rebase _ _ _ _
    ((ProEt.topology X).over U₀) (ProEt.topology U.left) e
    (proetaleSliceInverse_continuous U₀) (proetaleSliceInverse_dense U₀)
    _ (P.over U₀)

theorem nativeProetaleAbelianTorsorRestriction_carrier (U : X.ProEt)
    (P : AbelianSheafTorsor F) :
    letI : WeaklyEtale U.hom := U.prop
    (nativeProetaleAbelianTorsorRestriction U P).carrier =
      (proetaleSetRestriction U.hom).obj P.carrier := by
  letI : WeaklyEtale U.hom := U.prop
  rfl

end Ladic
