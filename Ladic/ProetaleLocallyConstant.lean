/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import Ladic.ProetaleConstantSetRestriction
public import Mathlib.CategoryTheory.Sites.CoversTop.Basic

@[expose] public section
open CategoryTheory AlgebraicGeometry AlgebraicGeometry.Scheme
universe u
namespace Ladic
set_option backward.isDefEq.respectTransparency false

/-- Locally constant means constant on covering schemes. The cover
objects need not be affine or ind-étale over the base. -/
def IsProetaleLocallyConstant {X : Scheme.{u}}
    (T : Sheaf (ProEt.topology X) (Type (u + 1))) : Prop :=
  ∃ (I : Type (u + 1)) (U : I → X.ProEt), (ProEt.topology X).CoversTop U ∧
    ∀ i, Sheaf.IsConstant (ProEt.topology (U i).left)
      ((proetaleSetRestriction (U i).hom).obj T)

/-- Local constancy is invariant under an isomorphism of sheaves. -/
theorem isProetaleLocallyConstant_of_iso {X : Scheme.{u}}
    {S T : Sheaf (ProEt.topology X) (Type (u + 1))} (e : S ≅ T)
    (h : IsProetaleLocallyConstant S) : IsProetaleLocallyConstant T := by
  obtain ⟨I, U, hc, hU⟩ := h
  refine ⟨I, U, hc, fun i => ?_⟩
  haveI := hU i
  exact Sheaf.isConstant_congr _ ((proetaleSetRestriction (U i).hom).mapIso e)

/-- A local constant trivialization remains constant on every further
weakly étale refinement of that covering object. -/
theorem proetaleSetRestriction_isConstant_of_over {X : Scheme.{u}}
    (T : Sheaf (ProEt.topology X) (Type (u + 1))) {U V : X.ProEt} (f : V ⟶ U)
    (h : Sheaf.IsConstant (ProEt.topology U.left) ((proetaleSetRestriction U.hom).obj T)) :
    Sheaf.IsConstant (ProEt.topology V.left) ((proetaleSetRestriction V.hom).obj T) := by
  haveI : Sheaf.IsConstant (ProEt.topology V.left)
      ((proetaleSetRestriction U.hom ⋙ proetaleSetRestriction f.left).obj T) :=
    proetaleSetRestriction_isConstant f.left ((proetaleSetRestriction U.hom).obj T) h
  exact Sheaf.isConstant_congr _
    ((proetaleSetRestrictionCompIso f.left U.hom).app T ≪≫
      (proetaleSetRestrictionCongr (f.left ≫ U.hom) V.hom
        (MorphismProperty.Over.w f)).app T)

end Ladic
