/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Ladic.ContinuousRationalCoefficient
import Ladic.FiniteContinuousRationalDenominators

/-! A common p-power puts every member of a finite family of
compact-domain rational coefficient sections in the image of the
original integral coefficient map. -/
noncomputable section
namespace Ladic
open CategoryTheory Opposite AlgebraicGeometry AlgebraicGeometry.Scheme
universe u t
variable (X : Scheme.{u}) (p : ℕ) [Fact p.Prime]

theorem finiteContinuousRationalCoefficient_sections_integral_lift
    {I : Type t} [Finite I] (U : I → X.ProEt)
    [∀ i, CompactSpace (U i).left]
    (b : ∀ i, (continuousRationalCoefficient X p).obj.obj (op (U i))) :
    ∃ n : ℕ, ∀ i, ∃ a :
      ((sheafCompose (ProEt.topology X) AddCommGrpCat.uliftFunctor.{u+1}).obj
        (X.ellAdicSheaf p)).obj.obj (op (U i)),
      (integralRationalCoefficientMap X p).hom.app (op (U i)) a = (p^n) • b i := by
  let bc (i : I) : C((U i).left, ULift.{u+1} ℚ_[p]) := b i
  let b₀ (i : I) : C((U i).left, ℚ_[p]) := {
    toFun := fun z => (bc i z).down
    continuous_toFun := continuous_uliftDown.comp (bc i).continuous }
  obtain ⟨n, g₀, hg⟩ := finiteContinuousRational_integral_lift p b₀
  let g (i : I) : C((U i).left, ULift.{u+1} ℤ_[p]) := {
    toFun := fun z => ULift.up (g₀ i z)
    continuous_toFun := continuous_uliftUp.comp (g₀ i).continuous }
  refine ⟨n, ?_⟩
  intro i
  let V := op (U i)
  let e := ellAdicLiftCoefficientIso X p
  let a := e.inv.hom.app V (g i)
  let a' : C((U i).left, ULift.{u+1} ℤ_[p]) := e.hom.hom.app V a
  let B := (sheafCompose (ProEt.topology X) (forget₂ RingCat Ab.{u+1})).obj
    (coefficientRing X (ULift.{u+1} ℤ_[p]))
  have he : a' = g i :=
    ConcreteCategory.congr_hom
      (congrArg (fun f : B ⟶ B => f.hom.app V) e.inv_hom_id) (g i)
  refine ⟨a, ?_⟩
  apply ContinuousMap.ext
  intro z
  apply ULift.ext
  change ((a' z).down : ℚ_[p]) = (p^n) • (bc i z).down
  rw [he]
  change (g₀ i z : ℚ_[p]) = (p^n) • b₀ i z
  simpa only [nsmul_eq_mul, Nat.cast_pow] using (hg i z).symm

end Ladic
