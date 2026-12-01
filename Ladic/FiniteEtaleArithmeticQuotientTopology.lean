/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import Ladic.FiniteEtaleRationalPointArithmeticQuotient
public import Ladic.FiberFunctorIsoTopology
public import Mathlib.Topology.Algebra.Group.Quotient

/-! The finite-etale arithmetic structure map and rational-point section are
continuous in the component topology. Their split retraction gives a
topological constant quotient, with no abstract quotient equivalence input.
Identifying its kernel with the geometric fundamental group is still separate. -/

@[expose] public noncomputable section
namespace Ladic
open CategoryTheory Topology AlgebraicGeometry
open scoped Ladic
universe u v w u' v'
set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true

local instance fiberRestrictionComponentTopology (A : Type w) : TopologicalSpace (Aut A) := ⊥
local instance fiberRestrictionComponentDiscrete (A : Type w) : DiscreteTopology (Aut A) := ⟨rfl⟩

theorem fiberFunctorRestriction_aut_continuous
    {C : Type u} [Category.{v} C] {D : Type u'} [Category.{v'} D]
    (H : C ⥤ D) (F : D ⥤ Type w) :
    Continuous (Functor.mapAut F ((Functor.whiskeringLeft C D (Type w)).obj H)) := by
  rw [(fiberAutEmbedding_isInducing (H ⋙ F)).continuous_iff]
  apply continuous_pi
  intro Y
  exact fiberAut_component_continuous F (H.obj Y)

variable {X Z : Scheme.{u}} {Ω : Type u} [Field Ω] [IsSepClosed Ω]

theorem finiteEtaleBaseChangeFundamentalGroupMap_continuous
    (f : Z ⟶ X) (ξ : Spec (.of Ω) ⟶ Z) :
    Continuous (finiteEtaleBaseChangeFundamentalGroupMap f ξ) := by
  exact (fiberFunctorIso_aut_continuous (finiteEtaleBaseChangeFiberIso f ξ)).comp
    (fiberFunctorRestriction_aut_continuous (finiteEtaleBaseChange f)
      (finiteEtaleGeometricFiber ξ))

variable {k : Type u} [Field k]
  (p : X ⟶ Spec (.of k)) (s : Spec (.of k) ⟶ X) (hsp : s ≫ p = 𝟙 _)
  (ξ : Spec (.of Ω) ⟶ Spec (.of k))

theorem rationalPointArithmeticFundamentalGroupMap_continuous :
    Continuous (rationalPointArithmeticFundamentalGroupMap p s hsp ξ) := by
  unfold rationalPointArithmeticFundamentalGroupMap
  exact (fiberFunctorIso_aut_continuous _).comp
    (finiteEtaleBaseChangeFundamentalGroupMap_continuous p (ξ ≫ s))

theorem rationalPointArithmeticFundamentalGroupSection_continuous :
    Continuous (rationalPointArithmeticFundamentalGroupSection s ξ) :=
  finiteEtaleBaseChangeFundamentalGroupMap_continuous s ξ

/-- The arithmetic constant quotient is topologically identified with the
finite-etale fundamental group of the original constant field. Its inverse is
induced by the rational point. -/
def rationalPointArithmeticQuotientHomeomorph :
    (FiniteEtaleFundamentalGroup (ξ ≫ s) ⧸
      (rationalPointArithmeticFundamentalGroupMap p s hsp ξ).ker) ≃ₜ*
      FiniteEtaleFundamentalGroup ξ := by
  let f := rationalPointArithmeticFundamentalGroupMap p s hsp ξ
  let j := rationalPointArithmeticFundamentalGroupSection s ξ
  have hj : Function.RightInverse j f := by
    intro α
    exact DFunLike.congr_fun (rationalPointArithmeticFundamentalGroup_retraction p s hsp ξ) α
  let e := QuotientGroup.quotientKerEquivOfRightInverse f j hj
  refine { e with continuous_toFun := ?_, continuous_invFun := ?_ }
  · apply (QuotientGroup.isQuotientMap_mk f.ker).continuous_iff.mpr
    change Continuous f
    exact rationalPointArithmeticFundamentalGroupMap_continuous p s hsp ξ
  · exact QuotientGroup.continuous_mk.comp
      (rationalPointArithmeticFundamentalGroupSection_continuous s ξ)

end Ladic
