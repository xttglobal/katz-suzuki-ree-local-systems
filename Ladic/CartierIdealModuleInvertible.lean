/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import Ladic.CartierIdealModuleFrame
public import Mathlib.Algebra.Category.ModuleCat.Sheaf.LocallyFree

/-! Regular principal affine equations trivialize the ideal module sheaf. -/
@[expose] public noncomputable section
namespace Ladic
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry TopologicalSpace
universe u
set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true

variable {X : Scheme.{u}} (I : X.IdealSheafData) (U : X.affineOpens)
  (g : Γ(X, U.1)) (hg : g ∈ I.ideal U)

theorem idealSheafModuleLocalFrame_basicOpen_bijective
    (hreg : g ∈ nonZeroDivisors Γ(X, U.1)) (hI : I.ideal U = Ideal.span {g})
    (f : Γ(X, U.1)) :
    Function.Bijective ((idealSheafModuleLocalFrame I U g hg).val.app
      (.op (Over.mk (homOfLE (X.basicOpen_le f))))) := by
  letI := U.2.isLocalization_basicOpen f
  letI := IsLocalization.flat (Γ(X, X.basicOpen f)) (Submonoid.powers f)
  have hregular := Module.Flat.isSMulRegular_of_nonZeroDivisors
    (M := Γ(X, X.basicOpen f)) hreg
  constructor
  · intro r s hrs
    change Γ(X, X.basicOpen f) at r s
    have h := congrArg Subtype.val hrs
    change r * X.presheaf.map (homOfLE (X.basicOpen_le f)).op g =
      s * X.presheaf.map (homOfLE (X.basicOpen_le f)).op g at h
    apply hregular
    change X.presheaf.map (homOfLE (X.basicOpen_le f)).op g * r =
      X.presheaf.map (homOfLE (X.basicOpen_le f)).op g * s
    simpa only [mul_comm] using h
  · intro s
    change RingHom.ker (I.subschemeι.app (X.basicOpen f)).hom at s
    have hs : s.val ∈ I.ideal (X.affineBasicOpen f) := by
      rw [← I.ker_subschemeι_app]
      exact s.property
    rw [← I.map_ideal_basicOpen U f, hI, Ideal.map_span, Set.image_singleton] at hs
    obtain ⟨r, hr⟩ := Ideal.mem_span_singleton'.mp hs
    exact ⟨r, Subtype.ext hr⟩

theorem idealSheafModuleLocalFrame_isIso
    (hreg : g ∈ nonZeroDivisors Γ(X, U.1)) (hI : I.ideal U = Ideal.span {g}) :
    IsIso (idealSheafModuleLocalFrame I U g hg) := by
  let F := (Scheme.Modules.overEquiv U.1).functor
  let φ := F.map (idealSheafModuleLocalFrame I U g hg)
  haveI : IsIso φ := by
    apply schemeModule_isIso_of_basis φ
      (fun f : Γ(X, U.1) => U.1.toScheme.basicOpen (U.1.topIso.inv f))
    · convert isBasis_basicOpen U.1.toScheme using 1
      exact U.1.topIso.commRingCatIsoToRingEquiv.symm.surjective.range_comp _
    · intro f
      apply (ConcreteCategory.isIso_iff_bijective _).mpr
      have h := idealSheafModuleLocalFrame_basicOpen_bijective I U g hg hreg hI f
      change Function.Bijective ((idealSheafModuleLocalFrame I U g hg).val.app
        (.op (U.1.overEquivalence.inverse.obj
          (U.1.toScheme.basicOpen (U.1.topIso.inv f)))))
      have he : U.1.overEquivalence.inverse.obj
          (U.1.toScheme.basicOpen (U.1.topIso.inv f)) =
          Over.mk (homOfLE (X.basicOpen_le f)) := by
        apply CostructuredArrow.obj_ext _ _ (U.1.ι_image_basicOpen_topIso_inv f)
        apply Subsingleton.elim
      rw [he]
      exact h
  exact isIso_of_reflects_iso _ F

end Ladic
