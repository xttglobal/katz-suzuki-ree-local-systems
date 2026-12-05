/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import ReePrymWeilPicardTate
import ReePrymRamificationHurwitz

/-! The norm of line bundles gives a Frobenius-equivariant retraction on
rational Tate modules. The finite-map norm theorem concerns integral
Picard groups before either torsion or extension of scalars is taken. -/
noncomputable section
namespace Ree.DefiningField.PrymModel
open CategoryTheory AlgebraicGeometry Ladic Module InfinityChart
open scoped TensorProduct
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1000000
variable (ℓ : ℕ) [Fact ℓ.Prime]

def rationalTateHom {A B : Type*} [AddCommGroup A] [AddCommGroup B] (f : A →+ B) :=
  (additiveTorsionTateLinearMap f ℓ).baseChange (TateField ℓ)

theorem rationalTateHom_comp {A B C : Type*} [AddCommGroup A] [AddCommGroup B] [AddCommGroup C]
    (f : A →+ B) (g : B →+ C) :
    rationalTateHom ℓ (g.comp f) = (rationalTateHom ℓ g).comp (rationalTateHom ℓ f) := by
  unfold rationalTateHom
  rw [← LinearMap.baseChange_comp]
  rfl

theorem rationalTateHom_nsmul_id {A : Type*} [AddCommGroup A] (d : ℕ) :
    rationalTateHom ℓ (d • AddMonoidHom.id A) = (d : TateField ℓ) • LinearMap.id := by
  have eq : additiveTorsionTateLinearMap (d • AddMonoidHom.id A) ℓ =
      d • (LinearMap.id : Module.End ℤ_[ℓ] (additiveTorsionTate A ℓ)) := by
    apply LinearMap.ext
    intro v
    apply Subtype.ext
    funext a
    apply Subtype.ext
    rfl
  change (additiveTorsionTateLinearMap _ ℓ).baseChange _ = _
  rw [eq]
  have h := map_nsmul (LinearMap.baseChangeHom ℤ_[ℓ] (TateField ℓ) (additiveTorsionTate A ℓ)
    (additiveTorsionTate A ℓ)) d LinearMap.id
  rw [show (d : TateField ℓ) • (LinearMap.id : Module.End (TateField ℓ) _) =
      d • LinearMap.id from Nat.cast_smul_eq_nsmul _ _ _]
  simpa only [LinearMap.baseChangeHom_apply,LinearMap.baseChange_id] using h

/-- Finite dominant maps of normal proper pointed function curves have
a norm on the geometric Picard groups. Its composite with pullback is
multiplication by the positive degree, and it commutes with extension of
constants. Stacks, Lemma 31.18.2 (Tag 0BCY) and Lemma 31.18.6 (Tag 0BD2)
(line-bundle norm and base change). -/
def CurvePicardNormTheorem : Prop :=
  ∀ (k L L' : Type) [Field k] [Fintype k] [CharP k 3]
    [Field L] [Algebra (RatFunc k) L] [FiniteDimensional (RatFunc k) L] [Algebra.IsSeparable (RatFunc k) L]
    [Field L'] [Algebra (RatFunc k) L'] [FiniteDimensional (RatFunc k) L'] [Algebra.IsSeparable (RatFunc k) L'],
    let p := cover k L ≫ RationalBase.structureMap
    let p' := cover k L' ≫ RationalBase.structureMap
    (∃ a : Spec (.of k) ⟶ compactCurve k L, a ≫ p = 𝟙 _) →
    (∃ a : Spec (.of k) ⟶ compactCurve k L', a ≫ p' = 𝟙 _) →
    ∀ (f : compactCurve k L' ⟶ compactCurve k L), IsFinite f → IsDominant f → ∀ overBase : f ≫ p = p',
      ∃ (N : NativeGeometricPicard (geometricPicardCurve p') →+ NativeGeometricPicard (geometricPicardCurve p))
        (d : ℕ), 0 < d ∧
        N.comp (nativeGeometricPicardPullbackHom (geometricPicardCover p p' f overBase)) = d • AddMonoidHom.id (NativeGeometricPicard (geometricPicardCurve p)) ∧
        N.comp (nativeGeometricPicardPullbackHom (picardCurveFrobenius p')) =
          (nativeGeometricPicardPullbackHom (picardCurveFrobenius p)).comp N

variable {k : Type} [Field k] [Fintype k] {X Y : Scheme.{0}}
variable (p : X ⟶ Spec (.of k)) (p' : Y ⟶ Spec (.of k)) (f : Y ⟶ X) (overBase : f ≫ p = p')

theorem norm_splits_rationalPicard
    (N : NativeGeometricPicard (geometricPicardCurve p') →+ NativeGeometricPicard (geometricPicardCurve p))
    (d : ℕ) (positive : 0 < d)
    (normPull : N.comp (nativeGeometricPicardPullbackHom (geometricPicardCover p p' f overBase)) =
      d • AddMonoidHom.id _) (normFrob : N.comp (nativeGeometricPicardPullbackHom (picardCurveFrobenius p')) =
      (nativeGeometricPicardPullbackHom (picardCurveFrobenius p)).comp N) :
    ∃ r : geometricPicardTate ℓ p' →ₗ[TateField ℓ] geometricPicardTate ℓ p,
      r.comp (geometricPicardPullback ℓ p p' f overBase) = LinearMap.id ∧
      r.comp (geometricPicardFrobenius ℓ p') = (geometricPicardFrobenius ℓ p).comp r := by
  let h := rationalTateHom ℓ N
  have a : h.comp (geometricPicardPullback ℓ p p' f overBase) = (d : TateField ℓ) • LinearMap.id :=
    (rationalTateHom_comp ℓ _ _).symm.trans ((congrArg (rationalTateHom ℓ) normPull).trans (rationalTateHom_nsmul_id ℓ d))
  have b : h.comp (geometricPicardFrobenius ℓ p') = (geometricPicardFrobenius ℓ p).comp h :=
    (rationalTateHom_comp ℓ _ _).symm.trans ((congrArg (rationalTateHom ℓ) normFrob).trans (rationalTateHom_comp ℓ _ _))
  refine ⟨(d : TateField ℓ)⁻¹ • h,?_,?_⟩
  · rw [LinearMap.smul_comp,a,smul_smul,inv_mul_cancel₀ (Nat.cast_ne_zero.mpr positive.ne'),one_smul]
  · rw [LinearMap.smul_comp,LinearMap.comp_smul,b]

end Ree.DefiningField.PrymModel
