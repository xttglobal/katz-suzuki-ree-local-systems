/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import Ladic.EllAdicFiniteConstantSystem
public import Ladic.PadicConstantLimit
public import Mathlib.CategoryTheory.Limits.Preserves.Limits

/-! The Mathlib ell-adic coefficient sheaf is the inverse limit of finite
cyclic constant sheaves. The universe lift is precisely the one used in
Scheme.EllAdicCohomology. This is a sheaf limit, with no assertion that
higher cohomology commutes with inverse limits. -/

@[expose] public noncomputable section
open CategoryTheory Limits AlgebraicGeometry AlgebraicGeometry.Scheme
universe u
namespace Ladic
set_option backward.isDefEq.respectTransparency false

/-- Change a limiting cone's point along a specified isomorphism. The proof
uses the cone isomorphism directly, with no IsIso search on a concrete map. -/
def isLimitExtendAlongIso {C I : Type*} [Category C] [Category I]
    {F : I ⥤ C} (c : Cone F) (hc : IsLimit c) {Z : C} (e : Z ≅ c.pt) :
    IsLimit (c.extend e.hom) :=
  hc.ofIsoLimit (c.extendIso e.symm)

variable (X : Scheme.{u}) (p : ℕ) [Fact p.Prime]

/-- Forgetting multiplication on sheaves preserves this countable limit. -/
instance ellAdicForgetRing_preservesLimitsOfShape :
    PreservesLimitsOfShape ℕᵒᵖ
      (sheafCompose (ProEt.topology X) (forget₂ RingCat Ab.{u + 1})) := by
  letI : PreservesLimitsOfShape ℕᵒᵖ
      (sheafCompose (ProEt.topology X) (forget₂ RingCat Ab.{u + 1}) ⋙
        sheafToPresheaf (ProEt.topology X) Ab.{u + 1}) :=
    inferInstanceAs (PreservesLimitsOfShape ℕᵒᵖ
      (sheafToPresheaf (ProEt.topology X) RingCat.{u + 1} ⋙
        (Functor.whiskeringRight X.ProEtᵒᵖ RingCat.{u + 1} Ab.{u + 1}).obj
          (forget₂ RingCat Ab.{u + 1})))
  exact preservesLimitsOfShape_of_reflects_of_preserves _
    (sheafToPresheaf (ProEt.topology X) Ab.{u + 1})

/-- The coefficient-function universe lift is isomorphic to the exact lifted
ellAdicSheaf used in mathlib's cohomology definition. -/
def ellAdicLiftCoefficientIso :
    (sheafCompose (ProEt.topology X) AddCommGrpCat.uliftFunctor.{u + 1}).obj
        (X.ellAdicSheaf p) ≅
      (sheafCompose (ProEt.topology X) (forget₂ RingCat Ab.{u + 1})).obj
        (coefficientRing X (ULift.{u + 1} ℤ_[p])) :=
  (SheafOfModules.toSheaf _).mapIso (coefficientModuleLiftUnitIso X ℤ_[p])

/-- The verified ring-coefficient cone, transported to abelian constant
sheaves. -/
def ellAdicUnderlyingConstantCone : Cone (ellAdicFiniteConstantSystem X p) :=
  (Cone.postcompose (ellAdicConstantSystemForgetIso X p).hom).obj
    ((sheafCompose (ProEt.topology X) (forget₂ RingCat Ab.{u + 1})).mapCone
      (padicConstantCone X p))

def ellAdicUnderlyingConstantConeIsLimit :
    IsLimit (ellAdicUnderlyingConstantCone X p) :=
  (IsLimit.postcomposeHomEquiv (ellAdicConstantSystemForgetIso X p) _).symm
    (isLimitOfPreserves
      (sheafCompose (ProEt.topology X) (forget₂ RingCat Ab.{u + 1}))
      (padicConstantConeIsLimit X p))

/-- The cone point is Mathlib's ellAdicSheaf, enlarged in exactly the
universe used for its cohomology; its legs are the canonical reductions. -/
def ellAdicConstantCone : Cone (ellAdicFiniteConstantSystem X p) :=
  (ellAdicUnderlyingConstantCone X p).extend (ellAdicLiftCoefficientIso X p).hom

/-- Sheaf-level inverse-limit universal property. -/
def ellAdicConstantConeIsLimit : IsLimit (ellAdicConstantCone X p) :=
  isLimitExtendAlongIso (ellAdicUnderlyingConstantCone X p)
    (ellAdicUnderlyingConstantConeIsLimit X p)
    (ellAdicLiftCoefficientIso X p)

/-- Canonical comparison of mathlib's coefficient sheaf with the categorical
inverse limit of finite cyclic constant sheaves. -/
def ellAdicSheafConstantLimitIso :
    (sheafCompose (ProEt.topology X) AddCommGrpCat.uliftFunctor.{u + 1}).obj
        (X.ellAdicSheaf p) ≅ limit (ellAdicFiniteConstantSystem X p) :=
  (ellAdicConstantConeIsLimit X p).conePointUniqueUpToIso (limit.isLimit _)

/-- The limit comparison respects every specified reduction. -/
theorem ellAdicSheafConstantLimitIso_projection (n : ℕᵒᵖ) :
    (ellAdicSheafConstantLimitIso X p).hom ≫
        limit.π (ellAdicFiniteConstantSystem X p) n =
      (ellAdicConstantCone X p).π.app n :=
  (ellAdicConstantConeIsLimit X p).conePointUniqueUpToIso_hom_comp
    (limit.isLimit _) n

/-- After the finite constant/continuous comparison, the cone leg is the
p-adic reduction on continuous coefficient functions. -/
theorem ellAdicConstantCone_reduction (n : ℕᵒᵖ) :
    (ellAdicConstantCone X p).π.app n ≫
        (ellAdicFiniteCoefficientIso X p n).hom =
      (ellAdicLiftCoefficientIso X p).hom ≫
        (sheafCompose (ProEt.topology X) (forget₂ RingCat Ab.{u + 1})).map
          ((padicLiftedCoefficientCone X p).π.app n) := by
  change ((ellAdicLiftCoefficientIso X p).hom ≫
      (sheafCompose (ProEt.topology X) (forget₂ RingCat Ab.{u + 1})).map
        ((padicConstantCone X p).π.app n) ≫
      (ellAdicConstantSystemForgetIso X p).hom.app n) ≫
      ((ellAdicConstantSystemForgetIso X p).inv.app n ≫
        (sheafCompose (ProEt.topology X) (forget₂ RingCat Ab.{u + 1})).map
          ((padicConstantSystemIso X p).hom.app n)) = _
  simp only [Category.assoc, Iso.hom_inv_id_app_assoc]
  rw [← CategoryTheory.Functor.map_comp, padicConstantCone_projection]

end Ladic
