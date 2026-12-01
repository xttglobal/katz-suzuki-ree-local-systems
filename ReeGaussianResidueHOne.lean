/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import ReeCohomologyFiniteOpen
import ReeCohomologyExtVanishing
import ReeGaussianAffineHOne
import ReeResidueCompactification

/-! Restriction from the whole proper Gaussian residue curve to its
affine open is injective at each finite coefficient level. -/
noncomputable section
namespace Katz.FiniteCoefficients
open CategoryTheory CategoryTheory.Limits CategoryTheory.Abelian AlgebraicGeometry AlgebraicGeometry.Scheme Ladic Opposite
set_option autoImplicit false
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true
set_option maxHeartbeats 900000
attribute [local instance] comp_preservesFiniteLimits comp_preservesFiniteColimits

variable {X Y Z : Scheme.{0}} (f : X ⟶ Y) (g : Y ⟶ Z)
    [IsOpenImmersion f] [IsOpenImmersion g] (ℓ : ℕ) [Fact ℓ.Prime] (r n : ℕ)
local notation "I" => proetaleAbInverseImage
local notation "F" => (ellAdicFiniteConstantSystem Z ℓ).obj (op r)

theorem finiteOpen_exact_zero_iff (x : (F).H n) :
    ellAdicFiniteCohomologyPullback g ℓ r n x = 0 ↔ (x.mapExactFunctor (I g) : Ext.{1} _ _ n) = 0 := by
  rw [finiteOpenRaw_zero_iff, proetaleCohomologyPullback_apply,preIso_ext_zero_iff]

theorem finiteOpen_comp_zero_iff (x : (F).H n) :
    ellAdicFiniteCohomologyPullback (f ≫ g) ℓ r n x = 0 ↔
      ellAdicFiniteCohomologyPullback f ℓ r n (ellAdicFiniteCohomologyPullback g ℓ r n x) = 0 := by
  rw [finiteOpen_exact_zero_iff, mapExact_inverseImage_comp_zero_iff,finiteOpen_exact_zero_iff]
  let k := (proetaleAbInverseImageIntegerIso g).inv
  let t := ellAdicFiniteInverseImageMap g ℓ r
  change _ ↔ ((((Ext.mk₀ k).comp (x.mapExactFunctor (I g)) (zero_add n)).comp (Ext.mk₀ t) (add_zero n)).mapExactFunctor (I f) : Ext.{1} _ _ n) = 0
  simp only [Ext.mapExactFunctor_comp,Ext.mapExactFunctor_mk₀]
  rw [postIso_ext_zero_iff,preIso_ext_zero_iff]

end Katz.FiniteCoefficients
namespace Ree.LaurentTower
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry Ladic Opposite Katz.FiniteCoefficients
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true
set_option maxHeartbeats 800000

/-- Every finite coefficient class on the proper disjoint union is
detected on the open subscheme of the product residue algebra. -/
theorem reeResidueOpen_finiteHOne_injective (n : ℕ) (k : Type) [Field k] [CharP k 3] [IsAlgClosed k]
    (ℓ : ℕ) [Fact ℓ.Prime] [NeZero (ℓ : k)] (r : ℕ) :
    Function.Injective (ellAdicFiniteCohomologyPullback (reeResidueOpen n k) ℓ r 1) := by
  let U := fun _ : ReeGaussianLabels n => GaussianProper.affine (K := k)
  let P := reeResidueComponents n k
  let j := reeResidueOpen n k
  let d := GaussianProper.affineInclusion (K := k)
  let e := reeResidueAffineUnion n k
  intro a b hab
  apply sub_eq_zero.mp
  let x := a - b
  have hx : ellAdicFiniteCohomologyPullback j ℓ r 1 x = 0 := (map_sub _ a b).trans (sub_eq_zero.mpr hab)
  apply finiteCoproduct_joint_zero ℓ r P 1 x
  intro i
  let v := Sigma.ι U i ≫ e.hom
  have eq : v ≫ j = d ≫ Sigma.ι P i := by
    simpa only [v,Category.assoc] using reeResidueAffineUnion_ι n k i
  have hz : ellAdicFiniteCohomologyPullback (v ≫ j) ℓ r 1 x = 0 := by
    apply (finiteOpen_comp_zero_iff v j ℓ r 1 x).mpr
    rw [show ellAdicFiniteCohomologyPullback j ℓ r 1 x = 0 from hx,map_zero]
  rw [eq] at hz
  apply gaussianAffine_finiteHOne_injective (K := k) ℓ r
  rw [map_zero]
  exact (finiteOpen_comp_zero_iff d (Sigma.ι P i) ℓ r 1 x).mp hz

end Ree.LaurentTower
