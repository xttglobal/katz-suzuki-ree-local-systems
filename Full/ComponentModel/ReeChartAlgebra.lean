/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Full.ComponentModel.ASModel

/-! # Ring maps out of the Artin–Schreier model charts

For a ring `R` with `ι : O →+* R`:

* `asAffineLift ι Z W h : asAffineRing O p F →+* R` (`Z ↦ Z`, `W ↦ W`), given
  `W^p − W = F(Z)`;
* `asInfinityLift ι w V h : asInfinityRing O p m F →+* R` (`w ↦ w`, `V ↦ V`), given
  `V^p − w^{(p−1)m} V − F♯(w) = 0`;
* `asOverlapLift ι τ W h : asOverlapRing O p F →+* R` (`T ↦ τ`), for a unit `τ`.

`asOverlapLift_affine`, `asOverlapLift_infinity`: the overlap lift restricts to
`asAffineLift ι τ⁻¹ W` and `asInfinityLift ι τ (W τ^m)`. Hence
(`asLift_charts_agree`) a point of the model given in the affine chart by
`(Z, W)` with `Z` a unit `τ⁻¹` is the same morphism as the one given in the chart
at infinity by `(w, V) = (τ, τ^m W)`.

Closed-fibre points: `asCuspRing π` (`w ↦ 0`, `V ↦ 0`), defined when
`natDegree F < p m` (then `F♯(0) = 0`), and `asInfinityLift_reduce_cusp`, the
ring-level criterion for a chart map at infinity to reduce to the cusp.
-/
noncomputable section
namespace Katz.ComponentModel
open Polynomial Ladic CategoryTheory CategoryTheory.Limits AlgebraicGeometry
open scoped TensorProduct LaurentPolynomial
set_option autoImplicit false
set_option linter.unusedSectionVars false

theorem asAdjoinRoot_ringHom_ext {R S : Type*} [CommRing R] [CommRing S] {f : R[X]}
    {g₁ g₂ : AdjoinRoot f →+* S}
    (hb : g₁.comp (AdjoinRoot.of f) = g₂.comp (AdjoinRoot.of f))
    (hr : g₁ (AdjoinRoot.root f) = g₂ (AdjoinRoot.root f)) : g₁ = g₂ := by
  apply Ideal.Quotient.ringHom_ext
  apply Polynomial.ringHom_ext
  · intro a
    exact RingHom.congr_fun hb a
  · exact hr

variable {O : Type} [CommRing O] [Nontrivial O] {p : ℕ} [Fact p.Prime] {m : ℕ} {F : O[X]}
variable {R : Type} [CommRing R] (ι : O →+* R)

/-! ## The three lifts -/

/-- `Z ↦ Z`, `W ↦ W`. -/
def asAffineLift (Z W : R) (h : W ^ p - W = F.eval₂ ι Z) : asAffineRing O p F →+* R :=
  AdjoinRoot.lift (Polynomial.eval₂RingHom ι Z) W (by
    rw [primeASPolynomial_eval₂, coe_eval₂RingHom, h, sub_self])

theorem asAffineLift_generator (Z W : R) (h : W ^ p - W = F.eval₂ ι Z) :
    asAffineLift ι Z W h (primeASGenerator p F) = W :=
  AdjoinRoot.lift_root _

theorem asAffineLift_base (Z W : R) (h : W ^ p - W = F.eval₂ ι Z) :
    (asAffineLift ι Z W h).comp (algebraMap O[X] (asAffineRing O p F)) =
      Polynomial.eval₂RingHom ι Z := by
  apply RingHom.ext
  intro q
  rw [RingHom.comp_apply, asAffineLift, AdjoinRoot.algebraMap_eq, AdjoinRoot.lift_of]

variable (p m F) in
/-- The infinity relation `V^p − w^{(p−1)m} V − F♯(w) = 0`. -/
def AsInfinityRelation (w V : R) : Prop :=
  V ^ p - w ^ ((p - 1) * m) * V - (asReflect O p m F).eval₂ ι w = 0

/-- `w ↦ w`, `V ↦ V`. -/
def asInfinityLift (w V : R) (h : AsInfinityRelation p m F ι w V) :
    asInfinityRing O p m F →+* R :=
  AdjoinRoot.lift (Polynomial.eval₂RingHom ι w) V (by
    unfold asInfinityPolynomial
    simp only [eval₂_sub, eval₂_mul, eval₂_X_pow, eval₂_C, eval₂_X, coe_eval₂RingHom,
      eval₂_X_pow]
    exact h)

theorem asInfinityLift_root (w V : R) (h : AsInfinityRelation p m F ι w V) :
    asInfinityLift ι w V h (AdjoinRoot.root _) = V :=
  AdjoinRoot.lift_root _

theorem asInfinityLift_base (w V : R) (h : AsInfinityRelation p m F ι w V) :
    (asInfinityLift ι w V h).comp (algebraMap O[X] (asInfinityRing O p m F)) =
      Polynomial.eval₂RingHom ι w := by
  apply RingHom.ext
  intro q
  rw [RingHom.comp_apply, asInfinityLift, AdjoinRoot.algebraMap_eq, AdjoinRoot.lift_of]

/-- `O[T,T⁻¹] → R`, `T ↦ τ`. -/
def asLaurentEval (τ : Rˣ) : O[T;T⁻¹] →+* R := LaurentPolynomial.eval₂ ι τ

theorem asLaurentEval_opposite (τ : Rˣ) :
    (asLaurentEval ι τ).comp (asOpposite O) = Polynomial.eval₂RingHom ι ((τ⁻¹ : Rˣ) : R) := by
  apply Polynomial.ringHom_ext
  · intro a
    simp [asLaurentEval, asOpposite, LaurentPolynomial.eval₂_C]
  · simp only [asLaurentEval, asOpposite, RingHom.comp_apply, coe_eval₂RingHom, eval₂_X]
    rw [LaurentPolynomial.eval₂_T]
    simp

theorem asLaurentEval_laurent (τ : Rˣ) :
    (asLaurentEval ι τ).comp (asLaurent O) = Polynomial.eval₂RingHom ι (τ : R) := by
  apply Polynomial.ringHom_ext
  · intro a
    simp [asLaurentEval, asLaurent, LaurentPolynomial.eval₂_C]
  · simp only [asLaurentEval, asLaurent, RingHom.comp_apply, coe_eval₂RingHom, eval₂_X]
    rw [LaurentPolynomial.eval₂_T]
    simp

/-- `T ↦ τ`, `W ↦ W`, given `W^p − W = F(τ⁻¹)`. -/
def asOverlapLift (τ : Rˣ) (W : R) (h : W ^ p - W = F.eval₂ ι ((τ⁻¹ : Rˣ) : R)) :
    asOverlapRing O p F →+* R :=
  AdjoinRoot.lift (asLaurentEval ι τ) W (by
    rw [primeASPolynomial_eval₂, ← RingHom.comp_apply, asLaurentEval_opposite, coe_eval₂RingHom,
      h, sub_self])

theorem asOverlapLift_generator (τ : Rˣ) (W : R) (h : W ^ p - W = F.eval₂ ι ((τ⁻¹ : Rˣ) : R)) :
    asOverlapLift ι τ W h (primeASGenerator p (asOpposite O F)) = W :=
  AdjoinRoot.lift_root _

theorem asOverlapLift_base (τ : Rˣ) (W : R) (h : W ^ p - W = F.eval₂ ι ((τ⁻¹ : Rˣ) : R)) :
    (asOverlapLift ι τ W h).comp (algebraMap O[T;T⁻¹] (asOverlapRing O p F)) =
      asLaurentEval ι τ := by
  apply RingHom.ext
  intro q
  rw [RingHom.comp_apply, asOverlapLift, AdjoinRoot.algebraMap_eq, AdjoinRoot.lift_of]

/-! ## The overlap maps on generators -/

theorem asAffineOverlap_generator :
    asAffineOverlap (O := O) (p := p) (F := F) (primeASGenerator p F) =
      primeASGenerator p (asOpposite O F) := by
  letI := (asOpposite O).toAlgebra
  letI : Module O[X] O[T;T⁻¹] := Algebra.toModule
  exact primeASTensorForward_generator p (B := O[T;T⁻¹]) F

theorem asInfinityOverlap_root_T (hF : F.natDegree ≤ p * m) :
    asInfinityOverlap hF (AdjoinRoot.root (asInfinityPolynomial O p m F)) =
      primeASGenerator p (asOpposite O F) *
        algebraMap O[T;T⁻¹] (asOverlapRing O p F) (LaurentPolynomial.T m) := by
  letI := (asLaurent O).toAlgebra
  letI : Module O[X] O[T;T⁻¹] := Algebra.toModule
  change (scaledASEquiv p (asOpposite O F) (asScale O m))
      ((AdjoinRoot.algEquivOfEq _ _ _ (asInfinityPolynomial_laurent hF))
        ((Ree.InfinityChart.rootBaseChange (B := O[T;T⁻¹]) (asInfinityPolynomial O p m F))
          (1 ⊗ₜ AdjoinRoot.root _))) = _
  rw [Ree.InfinityChart.rootBaseChange_root]
  rw [show AdjoinRoot.root ((asInfinityPolynomial O p m F).map (algebraMap O[X] O[T;T⁻¹])) =
    AdjoinRoot.root ((asInfinityPolynomial O p m F).map (asLaurent O)) from rfl,
    AdjoinRoot.algEquivOfEq_root]
  exact scaledASForward_root p (asOpposite O F) (asScale O m)

/-! ## Compatibility of the lifts -/

theorem asOverlapLift_affine (τ : Rˣ) (W : R) (h : W ^ p - W = F.eval₂ ι ((τ⁻¹ : Rˣ) : R)) :
    (asOverlapLift ι τ W h).comp (asAffineOverlap (O := O) (p := p) (F := F)) =
      asAffineLift ι ((τ⁻¹ : Rˣ) : R) W h := by
  apply asAdjoinRoot_ringHom_ext
  · change (asOverlapLift ι τ W h).comp ((asAffineOverlap (O := O) (p := p) (F := F)).comp
        (algebraMap O[X] (asAffineRing O p F))) =
      (asAffineLift ι ((τ⁻¹ : Rˣ) : R) W h).comp (algebraMap O[X] (asAffineRing O p F))
    rw [asAffineOverlap_base, asAffineLift_base, ← RingHom.comp_assoc, asOverlapLift_base,
      asLaurentEval_opposite]
  · change asOverlapLift ι τ W h (asAffineOverlap (primeASGenerator p F)) =
      asAffineLift ι ((τ⁻¹ : Rˣ) : R) W h (primeASGenerator p F)
    rw [asAffineOverlap_generator, asOverlapLift_generator, asAffineLift_generator]

/-- The infinity relation for `(w, V) = (τ, W τ^m)`, from `W^p − W = F(τ⁻¹)`. -/
theorem asInfinityRelation_of_overlap (hF : F.natDegree ≤ p * m) (τ : Rˣ) (W : R)
    (h : W ^ p - W = F.eval₂ ι ((τ⁻¹ : Rˣ) : R)) :
    AsInfinityRelation p m F ι (τ : R) (W * (τ : R) ^ m) := by
  have hp : p ≠ 0 := (Fact.out : p.Prime).ne_zero
  have hτ : ((τ⁻¹ : Rˣ) : R) ^ (p * m) * (τ : R) ^ (p * m) = 1 := by
    rw [← mul_pow]; simp
  unfold AsInfinityRelation asReflect
  have key : (reflect (p * m) F).eval₂ ι (τ : R) = (τ : R) ^ (p * m) * F.eval₂ ι ((τ⁻¹ : Rˣ) : R) := by
    letI : Invertible ((τ⁻¹ : Rˣ) : R) := Units.invertible _
    have hrefl := Polynomial.eval₂_reflect_mul_pow ι ((τ⁻¹ : Rˣ) : R) (p * m) F hF
    have e : (⅟((τ⁻¹ : Rˣ) : R)) = (τ : R) := by
      change (((τ⁻¹)⁻¹ : Rˣ) : R) = τ
      rw [inv_inv]
    rw [e] at hrefl
    linear_combination (τ : R) ^ (p * m) * hrefl - (reflect (p * m) F).eval₂ ι (τ : R) * hτ
  rw [key, ← h]
  have hsplit : (τ : R) ^ ((p - 1) * m) * (τ : R) ^ m = (τ : R) ^ (p * m) := by
    rw [← pow_add]
    congr 1
    have : p = (p - 1) + 1 := (Nat.sub_add_cancel (Nat.one_le_iff_ne_zero.mpr hp)).symm
    conv_rhs => rw [this]
    ring
  have hpow : ((τ : R) ^ m) ^ p = (τ : R) ^ (p * m) := by
    rw [← pow_mul, mul_comm]
  linear_combination W ^ p * hpow - W * hsplit

theorem asOverlapLift_infinity (hF : F.natDegree ≤ p * m) (τ : Rˣ) (W : R)
    (h : W ^ p - W = F.eval₂ ι ((τ⁻¹ : Rˣ) : R)) :
    (asOverlapLift ι τ W h).comp (asInfinityOverlap hF) =
      asInfinityLift ι (τ : R) (W * (τ : R) ^ m) (asInfinityRelation_of_overlap ι hF τ W h) := by
  apply asAdjoinRoot_ringHom_ext
  · change (asOverlapLift ι τ W h).comp ((asInfinityOverlap hF).comp
        (algebraMap O[X] (asInfinityRing O p m F))) =
      (asInfinityLift ι (τ : R) (W * (τ : R) ^ m) _).comp (algebraMap O[X] (asInfinityRing O p m F))
    rw [asInfinityOverlap_base, asInfinityLift_base, ← RingHom.comp_assoc, asOverlapLift_base,
      asLaurentEval_laurent]
  · change asOverlapLift ι τ W h (asInfinityOverlap hF (AdjoinRoot.root _)) =
      asInfinityLift ι (τ : R) (W * (τ : R) ^ m) _ (AdjoinRoot.root _)
    rw [asInfinityOverlap_root_T, map_mul, asOverlapLift_generator, asInfinityLift_root]
    congr 1
    rw [← RingHom.comp_apply, asOverlapLift_base]
    simp [asLaurentEval, LaurentPolynomial.eval₂_T_n]

/-- **The two charts agree on the overlap**: the morphism given in the affine chart by
`(τ⁻¹, W)` is the morphism given in the chart at infinity by `(τ, W τ^m)`. -/
theorem asLift_charts_agree (hF : F.natDegree ≤ p * m) (τ : Rˣ) (W : R)
    (h : W ^ p - W = F.eval₂ ι ((τ⁻¹ : Rˣ) : R)) (hV : AsInfinityRelation p m F ι (τ : R) (W * (τ : R) ^ m)) :
    Spec.map (CommRingCat.ofHom (asAffineLift ι ((τ⁻¹ : Rˣ) : R) W h)) ≫ asAffineChart O p m F hF =
      Spec.map (CommRingCat.ofHom (asInfinityLift ι (τ : R) (W * (τ : R) ^ m) hV)) ≫
        asInfinityChart O p m F hF := by
  rw [← asOverlapLift_affine ι τ W h, ← asOverlapLift_infinity ι hF τ W h,
    CommRingCat.ofHom_comp, CommRingCat.ofHom_comp, Spec.map_comp, Spec.map_comp, Category.assoc,
    Category.assoc]
  exact congrArg (Spec.map (CommRingCat.ofHom (asOverlapLift ι τ W h)) ≫ ·) (asCharts_agree O p m F hF)

/-! ## The cusp and reductions -/

theorem asReflect_eval_zero (hF : F.natDegree < p * m) {S : Type} [CommRing S] (π : O →+* S) :
    (asReflect O p m F).eval₂ π 0 = 0 := by
  rw [Polynomial.eval₂_at_zero, asReflect, coeff_reflect, revAt_le (Nat.zero_le _), Nat.sub_zero,
    coeff_eq_zero_of_natDegree_lt hF, map_zero]

theorem asCusp_relation (hF : F.natDegree < p * m) {S : Type} [CommRing S] (π : O →+* S) :
    AsInfinityRelation p m F π (0 : S) 0 := by
  have hp : p ≠ 0 := (Fact.out : p.Prime).ne_zero
  unfold AsInfinityRelation
  rw [asReflect_eval_zero hF, zero_pow hp]
  ring

/-- The cusp `w = V = 0` of the chart at infinity, over `π : O → S`. -/
def asCuspRing (hF : F.natDegree < p * m) {S : Type} [CommRing S] (π : O →+* S) :
    asInfinityRing O p m F →+* S :=
  asInfinityLift π 0 0 (asCusp_relation hF π)

/-- A chart map at infinity reduces to the cusp when `w` and `V` reduce to `0`. -/
theorem asInfinityLift_reduce_cusp (hF : F.natDegree < p * m) {D S : Type} [CommRing D] [CommRing S]
    (q : R →+* D) (π : O →+* S) (κ : S →+* D) (hconst : q.comp ι = κ.comp π)
    (w V : R) (h : AsInfinityRelation p m F ι w V) (hw : q w = 0) (hV : q V = 0) :
    q.comp (asInfinityLift ι w V h) = κ.comp (asCuspRing hF π) := by
  apply asAdjoinRoot_ringHom_ext
  · change q.comp ((asInfinityLift ι w V h).comp (algebraMap O[X] (asInfinityRing O p m F))) =
      κ.comp ((asCuspRing hF π).comp (algebraMap O[X] (asInfinityRing O p m F)))
    rw [asCuspRing, asInfinityLift_base, asInfinityLift_base]
    apply Polynomial.ringHom_ext
    · intro a
      simpa using RingHom.congr_fun hconst a
    · simp [hw]
  · change q (asInfinityLift ι w V h (AdjoinRoot.root _)) =
      κ (asCuspRing hF π (AdjoinRoot.root _))
    rw [asCuspRing, asInfinityLift_root, asInfinityLift_root, hV, map_zero]

end Katz.ComponentModel
