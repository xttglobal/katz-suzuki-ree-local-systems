/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import ReePrymWeilNorm
import ReePrymWeilSplit
import ReePrymWeilPolynomial

/-! Weil's comparison for a curve and its Jacobian, followed by the
relative comparison for a finite curve map. In the relative statement
the Frobenius and vector space are built from geometric line bundles. -/
noncomputable section
namespace Ree.DefiningField.PrymModel
open CategoryTheory AlgebraicGeometry Ladic Module InfinityChart Polynomial
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1100000

/-- The Jacobian form of Weil's theorem and semisimplicity of Frobenius
for abelian varieties over finite fields (Weil, Courbes algébriques et
variétés abéliennes, 1948; Tate, Endomorphisms of abelian varieties over
finite fields, Inventiones 2 (1966), 134–144). -/
def PicardTateWeilComparison : Prop :=
  ∀ (k L : Type) [Field k] [Fintype k] [CharP k 3] [Field L] [Algebra (RatFunc k) L]
    [FiniteDimensional (RatFunc k) L] [Algebra.IsSeparable (RatFunc k) L],
    let p := cover k L ≫ RationalBase.structureMap
    (∃ a : Spec (.of k) ⟶ compactCurve k L, a ≫ p = 𝟙 _) →
    ∀ (ℓ : ℕ) [Fact ℓ.Prime], ℓ ≠ 3 → ∀ j : WeilField →+* TateField ℓ,
    ∃ dim : FiniteDimensional (TateField ℓ) (geometricPicardTate ℓ p), letI := dim
      (geometricPicardFrobenius ℓ p).IsSemisimple ∧
      (geometricPicardFrobenius ℓ p).charpoly.roots = (curveWeilRoots p).map j

abbrev functionCurveStructure (k L : Type) [Field k] [CharP k 3] [Field L] [Algebra (RatFunc k) L] :=
  cover k L ≫ RationalBase.structureMap

section
variable {k : Type} [Field k] [Fintype k] [CharP k 3]
variable (L L' : Type) [Field L] [Algebra (RatFunc k) L] [FiniteDimensional (RatFunc k) L]
    [Algebra.IsSeparable (RatFunc k) L] [Field L'] [Algebra (RatFunc k) L']
    [FiniteDimensional (RatFunc k) L'] [Algebra.IsSeparable (RatFunc k) L']
variable (pt : ∃ a : Spec (.of k) ⟶ compactCurve k L, a ≫ (functionCurveStructure k L) = 𝟙 _)
    (pt' : ∃ a : Spec (.of k) ⟶ compactCurve k L', a ≫ (functionCurveStructure k L') = 𝟙 _)
variable (f : compactCurve k L' ⟶ compactCurve k L) (fin : IsFinite f) (dom : IsDominant f)
    (overBase : f ≫ (functionCurveStructure k L) = (functionCurveStructure k L'))
variable (norm : CurvePicardNormTheorem) (comp : PicardTateWeilComparison)
variable (ℓ : ℕ) [Fact ℓ.Prime] (hℓ : ℓ ≠ 3) (j : WeilField →+* TateField ℓ)

include norm comp hℓ pt pt' fin dom in
theorem geometricPicard_cover_spectrum :
    ∃ (dim : FiniteDimensional (TateField ℓ) (geometricPicardTate ℓ (functionCurveStructure k L)))
      (dim' : FiniteDimensional (TateField ℓ) (geometricPicardTate ℓ (functionCurveStructure k L'))), letI := dim
      letI := dim'
      let H := relativePicardFrobenius ℓ (functionCurveStructure k L) (functionCurveStructure k L') f overBase
      (geometricPicardFrobenius ℓ (functionCurveStructure k L')).IsSemisimple ∧
      (curveWeilRoots (functionCurveStructure k L')).map j = (curveWeilRoots (functionCurveStructure k L)).map j + H.charpoly.roots := by
  obtain ⟨dim,_,small⟩ := comp k L pt ℓ hℓ j
  obtain ⟨dim',ss,large⟩ := comp k L' pt' ℓ hℓ j
  letI := dim
  letI := dim'
  obtain ⟨N,d,hd,np,nf⟩ := norm k L L' pt pt' f fin dom overBase
  obtain ⟨r,ri,rF⟩ := norm_splits_rationalPicard ℓ (functionCurveStructure k L) (functionCurveStructure k L') f overBase N d hd np nf
  let i := geometricPicardPullback ℓ (functionCurveStructure k L) (functionCurveStructure k L') f overBase
  let F := geometricPicardFrobenius ℓ (functionCurveStructure k L)
  let G := geometricPicardFrobenius ℓ (functionCurveStructure k L')
  let H := relativePicardFrobenius ℓ (functionCurveStructure k L) (functionCurveStructure k L') f overBase
  have fac : G.charpoly = F.charpoly * H.charpoly :=
    picardSplitQuotient_charpoly i r ri F G H rF rfl
  refine ⟨dim,dim',ss,?_⟩
  rw [← large,← small]
  change G.charpoly.roots = F.charpoly.roots + H.charpoly.roots
  rw [fac,roots_mul (mul_ne_zero (LinearMap.charpoly_monic F).ne_zero (LinearMap.charpoly_monic H).ne_zero)]

end

theorem jacobianPullbackFactor_of_norm (norm : CurvePicardNormTheorem) (comp : PicardTateWeilComparison) :
    JacobianPullbackFactor := by
  intro k L L' _ _ _ _ _ _ _ _ _ _ _ p p' pt pt' f fin dom overBase
  letI : Algebra.IsAlgebraic ℚ WeilField := AlgebraicClosure.isAlgebraic ℚ
  let emb : WeilField →ₐ[ℚ] TateField 2 := IsAlgClosed.lift
  let j := emb.toRingHom
  obtain ⟨dim,dim',_,eq⟩ := geometricPicard_cover_spectrum L L' pt pt' f fin dom overBase norm comp 2 (by decide) j
  change curveWeilRoots (functionCurveStructure k L) ≤ curveWeilRoots (functionCurveStructure k L')
  apply (Multiset.map_le_map_iff j.injective).mp
  rw [eq]
  exact le_add_right le_rfl

section
variable {k : Type} [Field k] [Fintype k] [CharP k 3] {X Y : Scheme.{0}}
variable (p : X ⟶ Spec (.of k)) (p' : Y ⟶ Spec (.of k))

theorem relativePicard_roots_of_cover_spectrum (ℓ : ℕ) [Fact ℓ.Prime] (j : WeilField →+* TateField ℓ)
    (f : Y ⟶ X) (overBase : f ≫ p = p') [FiniteDimensional (TateField ℓ) (geometricPicardTate ℓ p')]
    (hs : realizesPowerSums (curveWeilMoment p) (curveWeilRoots p))
    (ht : realizesPowerSums (curveWeilMoment p') (curveWeilRoots p'))
    (eq : (curveWeilRoots p').map j = (curveWeilRoots p).map j +
      (relativePicardFrobenius ℓ p p' f overBase).charpoly.roots) :
    (relativePicardFrobenius ℓ p p' f overBase).charpoly.roots = (relativeWeilRoots p p').map j := by
  have inc : curveWeilRoots p ≤ curveWeilRoots p' := by
    apply (Multiset.map_le_map_iff j.injective).mp
    rw [eq]
    exact le_add_right le_rfl
  have fac := (relativeWeilRoots_of_factor p p' hs ht inc).1
  have mapped := congrArg (Multiset.map (j : WeilField → TateField ℓ)) fac
  rw [Multiset.map_add,eq,add_comm] at mapped
  exact (add_left_cancel mapped).symm

end
end Ree.DefiningField.PrymModel
