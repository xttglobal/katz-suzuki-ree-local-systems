/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import ReePrymWeilAbelian
import ReePrymWeilNormFrobenius

/-! On geometric points the Prym is the neutral component of the norm
kernel. Its inclusion is injective with finite cokernel. The statement
of representability here supplies the group scheme and this integral
inclusion; it supplies neither its dimension nor a Frobenius eigenvalue. -/
noncomputable section
namespace Ree.DefiningField.PrymModel
open CategoryTheory AlgebraicGeometry CategoryTheory.Limits Ladic Module InfinityChart
open scoped CategoryTheory.MonObj
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1000000

variable {k : Type} [Field k] [Fintype k] {X Y : Scheme.{0}}
variable (p : X ⟶ Spec (.of k)) (p' : Y ⟶ Spec (.of k)) (f : Y ⟶ X) (overBase : f ≫ p = p')

structure GeometricNormPresentation where
  norm : NativeGeometricPicard (geometricPicardCurve p') →+ NativeGeometricPicard (geometricPicardCurve p)
  degree : ℕ
  degree_pos : 0 < degree
  norm_pull : norm.comp (nativeGeometricPicardPullbackHom (geometricPicardCover p p' f overBase)) =
    degree • AddMonoidHom.id (NativeGeometricPicard (geometricPicardCurve p))
  norm_frob : norm.comp (nativeGeometricPicardPullbackHom (picardCurveFrobenius p')) =
    (nativeGeometricPicardPullbackHom (picardCurveFrobenius p)).comp norm
  prym : AbelianVarietyOver k
  inclusion : geometricAbelianPoints prym →+ norm.ker
  injection : Function.Injective inclusion
  finite_components : Finite (norm.ker ⧸ inclusion.range)
  inclusion_frob : inclusion.comp (abelianPointFrobenius prym) =
    (normKernelEnd norm (nativeGeometricPicardPullbackHom (picardCurveFrobenius p))
      (nativeGeometricPicardPullbackHom (picardCurveFrobenius p')) norm_frob).comp inclusion

/-- Existence of the Picard varieties, their finite-map norm, and the
neutral reduced component of its kernel over the perfect ground field.
Mumford, Prym varieties I, §§1–3; Milne, Jacobian Varieties, §1 (a finite
ground field with a rational point); Stacks, Tags 0BCY and 0BD2.
Only the consequences for the geometric points of the associated group
schemes enter the Tate module comparison. -/
def CurvePrymRepresentability : Prop :=
  ∀ (k L L' : Type) [Field k] [Fintype k] [CharP k 3]
    [Field L] [Algebra (RatFunc k) L] [FiniteDimensional (RatFunc k) L] [Algebra.IsSeparable (RatFunc k) L]
    [Field L'] [Algebra (RatFunc k) L'] [FiniteDimensional (RatFunc k) L'] [Algebra.IsSeparable (RatFunc k) L'],
    let p := cover k L ≫ RationalBase.structureMap
    let p' := cover k L' ≫ RationalBase.structureMap
    (∃ a : Spec (.of k) ⟶ compactCurve k L, a ≫ p = 𝟙 _) →
    (∃ a : Spec (.of k) ⟶ compactCurve k L', a ≫ p' = 𝟙 _) →
    ∀ (f : compactCurve k L' ⟶ compactCurve k L), IsFinite f → IsDominant f → ∀ overBase : f ≫ p = p',
      Nonempty (GeometricNormPresentation p p' f overBase)

theorem curvePicardNorm_of_representability (representable : CurvePrymRepresentability) : CurvePicardNormTheorem := by
  intro k L L' _ _ _ _ _ _ _ _ _ _ _ p p' pt pt' f finite dominant overBase
  obtain ⟨P⟩ := representable k L L' pt pt' f finite dominant overBase
  exact ⟨P.norm,P.degree,P.degree_pos,P.norm_pull,P.norm_frob⟩

variable (P : GeometricNormPresentation p p' f overBase) (ℓ : ℕ) [Fact ℓ.Prime]

theorem prymVarietyTate_comparison :
    ∃ e : abelianTate ℓ P.prym ≃ₗ[TateField ℓ] relativePicardTate ℓ p p' f overBase,
      e.conj (abelianTateFrobenius ℓ P.prym) = relativePicardFrobenius ℓ p p' f overBase := by
  letI := P.finite_components
  let i := nativeGeometricPicardPullbackHom (geometricPicardCover p p' f overBase)
  let a := LinearEquiv.ofBijective (rationalTateHom ℓ P.inclusion)
    (rationalTateHom_finiteIndex_bijective ℓ P.inclusion P.injection)
  let b := normKernelQuotientEquiv ℓ i P.norm P.degree P.degree_pos P.norm_pull
  let U := normKernelArithmeticFrobenius ℓ p p' P.norm P.norm_frob
  let F := abelianTateFrobenius ℓ P.prym
  have nat : (rationalTateHom ℓ P.inclusion).comp F = U.comp (rationalTateHom ℓ P.inclusion) :=
    (rationalTateHom_comp ℓ _ _).symm.trans ((congrArg (rationalTateHom ℓ) P.inclusion_frob).trans (rationalTateHom_comp ℓ _ _))
  have af : a.conj F = U := by
    apply LinearMap.ext
    intro x
    obtain ⟨v,rfl⟩ := a.surjective x
    change a (F (a.symm (a v))) = U (a v)
    rw [a.symm_apply_apply]
    exact LinearMap.congr_fun nat v
  have bf : b.conj U = relativePicardFrobenius ℓ p p' f overBase :=
    normKernelFrobenius_conj ℓ p p' f overBase P.norm P.degree P.degree_pos P.norm_pull P.norm_frob
  refine ⟨a.trans b,?_⟩
  change b.conj (a.conj F) = _
  rw [af,bf]

end Ree.DefiningField.PrymModel
