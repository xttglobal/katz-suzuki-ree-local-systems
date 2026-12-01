/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import Ladic.CoefficientOpenPullback
public import Ladic.Restriction
public import Mathlib.Algebra.Homology.ShortComplex.PreservesHomology

/-! Inverse image along a weakly etale morphism is exact through the
slice-site equivalence. This asserts no preservation of injective
objects, derived base change, or Fourier rank. -/

@[expose] public noncomputable section
namespace Ladic
open CategoryTheory Limits AlgebraicGeometry AlgebraicGeometry.Scheme
universe u
set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true
variable {X Y : Scheme.{u}} (L : Type u) [CommRing L]
  [TopologicalSpace L] [IsTopologicalRing L] (f : X ⟶ Y) [WeaklyEtale f]

instance largeCoefficientWeaklyEtalePullback_additive :
    (largeCoefficientPullback L f).Additive := by
  letI : (largeCoefficientSliceRestriction L (ProEt.mk f)).Additive :=
    { map_add := by intros; rfl }
  exact Functor.additive_of_iso
    (largeCoefficientSliceRestrictionIsoPullback L (ProEt.mk f))

instance largeCoefficientWeaklyEtalePullback_preservesFiniteLimits :
    PreservesFiniteLimits (largeCoefficientPullback L f) := by
  letI : PreservesFiniteLimits (largeCoefficientSliceRestriction L (ProEt.mk f)) := by
    unfold largeCoefficientSliceRestriction
    letI : PreservesFiniteLimits
        (SheafOfModules.overFunctor.{u + 1} (largeCoefficientRing Y L) (ProEt.mk f)) :=
      { preservesFiniteLimits J _ _ :=
          restrictionPreservesLimitsOfShape (largeCoefficientRing Y L) (ProEt.mk f) J }
    exact comp_preservesFiniteLimits _ _
  exact preservesFiniteLimits_of_natIso
    (largeCoefficientSliceRestrictionIsoPullback L (ProEt.mk f))

instance largeCoefficientWeaklyEtalePullback_preservesFiniteColimits :
    PreservesFiniteColimits (largeCoefficientPullback L f) := by
  letI : (largeCoefficientPullback L f).IsLeftAdjoint :=
    (largeCoefficientPullbackAdjunction L f).isLeftAdjoint
  infer_instance

instance largeCoefficientWeaklyEtalePullback_preservesHomology :
    (largeCoefficientPullback L f).PreservesHomology := by
  infer_instance

end Ladic
