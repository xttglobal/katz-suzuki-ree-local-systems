/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import Ladic.KummerSheafExact
public import Mathlib.Algebra.Category.Ring.Limits
public import Mathlib.Algebra.Ring.ULift
public import Mathlib.Algebra.Group.Units.Equiv

@[expose] public noncomputable section

universe u
namespace Ladic
open CategoryTheory CategoryTheory.Limits Opposite AlgebraicGeometry AlgebraicGeometry.Scheme
set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true

/-- Regular functions on the pro-etale site, with only their universe
raised. Restrictions are the lifted scheme pullbacks. -/
def largeProetaleStructurePresheaf (X : Scheme.{u}) :
    X.ProEtᵒᵖ ⥤ CommRingCat.{u + 1} where
  obj U := CommRingCat.of (ULift.{u + 1} ((proetaleStructureRing X).obj.obj U))
  map f := CommRingCat.ofHom ((proetaleStructureRing X).obj.map f).hom.ulift
  map_id U := by
    apply CommRingCat.hom_ext
    apply RingHom.ext
    intro a
    apply ULift.ext
    exact congrArg (fun k => k a.down) ((proetaleStructureRing X).obj.map_id U)
  map_comp f g := by
    apply CommRingCat.hom_ext
    apply RingHom.ext
    intro a
    apply ULift.ext
    exact congrArg (fun k => k a.down) ((proetaleStructureRing X).obj.map_comp f g)

/-- Raising the universe preserves the sheaf condition, as follows from
the Type-valued ULift sheaf theorem and reflection by ring forget. -/
def largeProetaleStructureRing (X : Scheme.{u}) :
    Sheaf (ProEt.topology X) CommRingCat.{u + 1} := by
  letI : ReflectsLimitsOfSize.{u, u + 1} (forget CommRingCat.{u + 1}) :=
    reflectsLimits_of_reflectsIsomorphisms
  refine ⟨largeProetaleStructurePresheaf X, ?_⟩
  apply Presheaf.isSheaf_of_isSheaf_comp (ProEt.topology X) _ (forget CommRingCat.{u + 1})
  change Presheaf.IsSheaf (ProEt.topology X)
    ((proetaleStructureRing X).obj ⋙ forget CommRingCat.{u} ⋙ CategoryTheory.uliftFunctor.{u + 1})
  exact Presheaf.isSheaf_comp_of_isSheaf (ProEt.topology X)
    ((proetaleStructureRing X).obj ⋙ forget CommRingCat.{u})
    CategoryTheory.uliftFunctor.{u + 1}
    (Presheaf.isSheaf_comp_of_isSheaf (ProEt.topology X) _ (forget CommRingCat.{u})
      (proetaleStructureRing X).property)

/-- Units commute with this universe lift: a lifted ring unit is
equivalently a lifted original unit, with the same multiplication. -/
def liftedRingUnitsAddEquiv (A : Type u) [CommRing A] :
    Additive ((ULift.{u + 1} A)ˣ) ≃+ ULift.{u + 1} (Additive Aˣ) :=
  (Units.mapEquiv (ULift.ringEquiv : ULift.{u + 1} A ≃+* A).toMulEquiv).toAdditive.trans
    AddEquiv.ulift.symm

/-- The unit sheaf of the lifted structure ring identifies with the
large geometric multiplicative-group sheaf. -/
def largeProetaleStructureUnitsIso (X : Scheme.{u}) :
    ringUnitsSheaf (largeProetaleStructureRing X) ≅ largeProetaleMultiplicativeGroup X :=
  (fullyFaithfulSheafToPresheaf (ProEt.topology X) Ab.{u + 1}).preimageIso
    (NatIso.ofComponents (fun U =>
      (liftedRingUnitsAddEquiv ((proetaleStructureRing X).obj.obj U)).toAddCommGrpIso)
      (by
        intro U V f
        apply AddCommGrpCat.hom_ext
        apply AddMonoidHom.ext
        intro a
        apply ULift.ext
        apply Additive.toMul.injective
        apply Units.ext
        rfl))

end Ladic
