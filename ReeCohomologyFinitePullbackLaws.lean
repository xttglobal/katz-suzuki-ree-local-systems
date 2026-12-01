/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Ladic.EllAdicFiniteConstantNormalization
import Ladic.EllAdicFiniteCohomologyPullback
import Ladic.ExtOneCoefficientPullback
import Ladic.ProetaleIntegerPullbackCoherence

/-! The geometric pullback on finite cyclic H¹ composes for arbitrary
scheme morphisms, including semilinear automorphisms. -/
noncomputable section
namespace Katz.FiniteCoefficients
open CategoryTheory CategoryTheory.Limits CategoryTheory.Abelian AlgebraicGeometry AlgebraicGeometry.Scheme Ladic Opposite
attribute [local instance] comp_preservesFiniteLimits comp_preservesFiniteColimits
set_option autoImplicit false
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true
set_option maxHeartbeats 950000
variable {X Y Z : Scheme.{0}} (f : X ⟶ Y) (g : Y ⟶ Z) (ℓ : ℕ) [Fact ℓ.Prime] (r : ℕ)
local notation "F(" T ")" => (ellAdicFiniteConstantSystem T ℓ).obj (op r)
local notation "R(" h ")" => (proetaleBaseChange h).sheafPushforwardContinuous Ab.{1} _ _
local notation "B(" h ")" => ellAdicFiniteBaseChange h ℓ r
local notation "M(" h ")" => ellAdicFiniteInverseImageMap h ℓ r
local notation "Λ" => AddCommGrpCat.of (ULift.{1} (ZMod (ℓ^r)))
private theorem finiteBaseChange_comp :
    B(g) ≫ (R(g)).map B(f) ≫ (proetaleAbPushforwardCompIso f g).hom.app F(X) = B(f ≫ g) := by
  apply Sheaf.hom_ext
  apply sheafify_hom_ext (ProEt.topology Z) _ _ ((R(f ≫ g)).obj F(X)).property
  apply NatTrans.ext
  funext V
  ext a
  let t (W : Z.ProEtᵒᵖ) := (toSheafify (ProEt.topology Z) ((Functor.const Z.ProEtᵒᵖ).obj Λ)).app W a
  let W := (proetaleBaseChange g).op.obj V
  change ((proetaleAbPushforwardCompIso f g).hom.app F(X)).hom.app V
    ((B(f)).hom.app W ((B(g)).hom.app V (t V))) = (B(f ≫ g)).hom.app V (t V)
  unfold t
  rw [ellAdicFiniteBaseChange_constant,ellAdicFiniteBaseChange_constant,ellAdicFiniteBaseChange_constant]
  let α := ((proetaleBaseChangeCompIso f g).hom.app V.unop).op
  exact (ConcreteCategory.congr_hom ((toSheafify (ProEt.topology X) ((Functor.const X.ProEtᵒᵖ).obj Λ)).naturality α) a).symm

theorem finiteInverseImageMap_comp :
    (proetaleAbInverseImageCompIso f g).hom.app F(Z) ≫ M(f ≫ g) =
      (proetaleAbInverseImage f).map M(g) ≫ M(f) := by
  let A := (proetaleAbInverseImageAdjunction g).comp (proetaleAbInverseImageAdjunction f)
  let e := proetaleAbPushforwardCompIso f g
  have h : A.homEquiv _ _ ((proetaleAbInverseImage f).map M(g) ≫ M(f)) = B(g) ≫ (R(g)).map B(f) := by
    simpa only [ellAdicFiniteInverseImageMap_transpose] using
      compositeAdjunction_transpose (proetaleAbInverseImageAdjunction g) (proetaleAbInverseImageAdjunction f) M(g) M(f)
  apply leftAdjointComparison_hom_comp A (proetaleAbInverseImageAdjunction (f ≫ g)) e
  rw [h,Category.assoc,ellAdicFiniteInverseImageMap_transpose]
  exact finiteBaseChange_comp f g ℓ r

theorem ellAdicFiniteHOnePullback_comp (x : (F(Z)).H 1) :
    ellAdicFiniteCohomologyPullback (f ≫ g) ℓ r 1 x =
    ellAdicFiniteCohomologyPullback f ℓ r 1 (ellAdicFiniteCohomologyPullback g ℓ r 1 x) := by
  let L := proetaleAbInverseImage g
  let P := proetaleAbInverseImage f
  let a := (proetaleAbInverseImageIntegerIso g).inv
  let b := (proetaleAbInverseImageIntegerIso f).inv
  have h := extOneCoefficientPullback_naturality (L ⋙ P) (proetaleAbInverseImage (f ≫ g))
    (proetaleAbInverseImageCompIso f g).hom (b ≫ P.map a) (P.map M(g) ≫ M(f))
    (proetaleAbInverseImageIntegerIso (f ≫ g)).inv M(f ≫ g)
    (by simpa only [Category.assoc] using proetaleIntegerInverseImage_inv_comp f g)
    (finiteInverseImageMap_comp f g ℓ r) x
  exact h.symm.trans (extOneCoefficientPullback_comp L P a M(g) b M(f) x).symm

end Katz.FiniteCoefficients
