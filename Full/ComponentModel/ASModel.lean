/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Ree.ReeInfinityChart
import Ladic.SchemeBinaryGluing
import Mathlib.RingTheory.Localization.BaseChange
import Mathlib.AlgebraicGeometry.OpenImmersion

/-! # The two-chart Artin–Schreier model over a ring

The model is proper over `O` (`asStructure_proper`, `ASProper.lean`); over a local ring its
closed fibre is the model of the reduction (`closedFibreIso`, `ASClosedFibre.lean`).

For a commutative ring `O`, a prime `p`, `m : ℕ` and `F : O[Z]` with
`natDegree F ≤ p * m`:

* `asAffineRing O p F = O[Z][W]/(W^p − W − F(Z))` (`PrimeASAlgebra p F` over `O[Z]`);
* `asInfinityRing O p m F = O[w][V]/(V^p − w^{(p−1)m} V − F♯(w))`, where
  `F♯ = asReflect O p m F = reflect (p*m) F`, i.e. `F♯(w) = w^{pm} F(1/w)`;
* `asOverlapRing O p F = O[T,T⁻¹][W]/(W^p − W − F(T⁻¹))`;
* `asAffineOverlap`: `Z ↦ T⁻¹`, `W ↦ W` (localisation at `Z`);
  `asInfinityOverlap`: `w ↦ T`, `V ↦ T^m W` (localisation at `w`);
* `asModel O p m F hF`: the scheme pushout of the two spectra along the overlap,
  with open immersions `asAffineChart`, `asInfinityChart` and the structure map
  `asStructure : asModel ⟶ Spec O`.

The chart variable `Z` is glued to `w = 1/Z`, as in the library's rational base
`Ree.InfinityChart.RationalBase` (affine chart through `X ↦ T⁻¹`, infinity
chart through `u ↦ T`). This is the classical construction of the
Artin–Schreier cover `W^p − W = F(Z)` of `ℙ¹` with its chart at infinity.
-/
noncomputable section
namespace Katz.ComponentModel
open Polynomial Ladic CategoryTheory CategoryTheory.Limits AlgebraicGeometry
open scoped TensorProduct LaurentPolynomial
set_option autoImplicit false
set_option linter.unusedSectionVars false

variable (O : Type) [CommRing O]

/-! ## Coordinates of the overlap -/

/-- `w ↦ T`: the infinity coordinate on the overlap. -/
def asLaurent : O[X] →+* O[T;T⁻¹] :=
  Polynomial.eval₂RingHom LaurentPolynomial.C (LaurentPolynomial.T 1)

/-- `Z ↦ T⁻¹`: the affine coordinate on the overlap. -/
def asOpposite : O[X] →+* O[T;T⁻¹] :=
  Polynomial.eval₂RingHom LaurentPolynomial.C (LaurentPolynomial.T (-1))

theorem asLaurent_eq_algebraMap : asLaurent O = algebraMap O[X] O[T;T⁻¹] := by
  apply Polynomial.ringHom_ext
  · intro a
    simp [asLaurent, LaurentPolynomial.algebraMap_eq_toLaurent]
  · simp [asLaurent, LaurentPolynomial.algebraMap_eq_toLaurent]

theorem asOpposite_eq_invert :
    asOpposite O = LaurentPolynomial.invert.toRingHom.comp (algebraMap O[X] O[T;T⁻¹]) := by
  apply Polynomial.ringHom_ext
  · intro a
    simp [asOpposite, LaurentPolynomial.algebraMap_eq_toLaurent]
  · simp [asOpposite, LaurentPolynomial.algebraMap_eq_toLaurent]

theorem asLaurent_localization :
    letI := (asLaurent O).toAlgebra
    letI : Module O[X] O[T;T⁻¹] := Algebra.toModule
    IsLocalization.Away (X : O[X]) O[T;T⁻¹] := by
  rw [asLaurent_eq_algebraMap, toAlgebra_algebraMap]
  infer_instance

theorem asOpposite_localization :
    letI := (asOpposite O).toAlgebra
    letI : Module O[X] O[T;T⁻¹] := Algebra.toModule
    IsLocalization.Away (X : O[X]) O[T;T⁻¹] := by
  rw [asOpposite_eq_invert]
  exact (IsLocalization.isLocalization_iff_of_ringEquiv
    (Submonoid.powers (X : O[X])) LaurentPolynomial.invert.toRingEquiv).mp
      (inferInstanceAs (IsLocalization.Away (X : O[X]) O[T;T⁻¹]))

/-! ## The projective line over `O` -/

/-- The overlap into the affine chart `Spec O[Z]` (`Z ↦ T⁻¹`). -/
def P1.negative : Spec (.of O[T;T⁻¹]) ⟶ Spec (.of O[X]) :=
  Spec.map (CommRingCat.ofHom (asOpposite O))

/-- The overlap into the chart at infinity `Spec O[w]` (`w ↦ T`). -/
def P1.positive : Spec (.of O[T;T⁻¹]) ⟶ Spec (.of O[X]) :=
  Spec.map (CommRingCat.ofHom (asLaurent O))

instance P1.negative_open : IsOpenImmersion (P1.negative O) := by
  letI := (asOpposite O).toAlgebra
  letI : Module O[X] O[T;T⁻¹] := Algebra.toModule
  letI := asOpposite_localization O
  exact IsOpenImmersion.of_isLocalization (X : O[X])

instance P1.positive_open : IsOpenImmersion (P1.positive O) := by
  letI := (asLaurent O).toAlgebra
  letI : Module O[X] O[T;T⁻¹] := Algebra.toModule
  letI := asLaurent_localization O
  exact IsOpenImmersion.of_isLocalization (X : O[X])

/-- **`ℙ¹_O`**: `Spec O[Z]` and `Spec O[w]` glued along `Z = 1/w`. -/
def P1 : Scheme := pushout (P1.negative O) (P1.positive O)

/-- The affine chart `Spec O[Z]`. -/
def P1.affine : Spec (.of O[X]) ⟶ P1 O := pushout.inl _ _

/-- The chart at infinity `Spec O[w]`. -/
def P1.infinity : Spec (.of O[X]) ⟶ P1 O := pushout.inr _ _

instance P1.affine_open : IsOpenImmersion (P1.affine O) := (binaryGluing_open _ _).1
instance P1.infinity_open : IsOpenImmersion (P1.infinity O) := (binaryGluing_open _ _).2

theorem P1.covered (z : (P1 O).carrier) :
    (∃ x, P1.affine O x = z) ∨ (∃ y, P1.infinity O y = z) :=
  binaryGluing_jointly_surjective _ _ z

/-- `Spec O[X] → Spec O`. -/
def P1.constants : Spec (.of O[X]) ⟶ Spec (.of O) :=
  Spec.map (CommRingCat.ofHom (C : O →+* O[X]))

theorem P1.constants_compatible :
    P1.negative O ≫ P1.constants O = P1.positive O ≫ P1.constants O := by
  simp only [P1.negative, P1.positive, P1.constants, ← Spec.map_comp, ← CommRingCat.ofHom_comp]
  congr 2
  ext a
  · simp [asOpposite, asLaurent]

/-- The structure map `ℙ¹_O → Spec O`. -/
def P1.structure : P1 O ⟶ Spec (.of O) :=
  pushout.desc (P1.constants O) (P1.constants O) (P1.constants_compatible O)

@[simp] theorem P1.affine_structure : P1.affine O ≫ P1.structure O = P1.constants O :=
  pushout.inl_desc _ _ _

@[simp] theorem P1.infinity_structure : P1.infinity O ≫ P1.structure O = P1.constants O :=
  pushout.inr_desc _ _ _

variable [Nontrivial O] (p : ℕ) [Fact p.Prime] (m : ℕ) (F : O[X])

/-! ## The three rings -/

/-- `O[Z][W]/(W^p − W − F(Z))`. -/
abbrev asAffineRing := PrimeASAlgebra p F

/-- `F♯(w) = w^{pm} F(1/w)`. -/
def asReflect : O[X] := F.reflect (p * m)

/-- `V^p − w^{(p−1)m} V − F♯(w)` over `O[w]`. -/
def asInfinityPolynomial : O[X][X] :=
  X ^ p - C (X ^ ((p - 1) * m)) * X - C (asReflect O p m F)

/-- `O[w][V]/(V^p − w^{(p−1)m} V − F♯(w))`. -/
abbrev asInfinityRing := AdjoinRoot (asInfinityPolynomial O p m F)

/-- `O[T,T⁻¹][W]/(W^p − W − F(T⁻¹))`. -/
abbrev asOverlapRing := PrimeASAlgebra p (asOpposite O F)

/-! ## The scaled Artin–Schreier equation -/

section Scaling
variable {A : Type} [CommRing A] [Nontrivial A] (f : A) (z : Aˣ)

/-- `V^p − z^{p−1} V − z^p f`. -/
def scaledASPolynomial : A[X] := X ^ p - C ((z : A) ^ (p - 1)) * X - C ((z : A) ^ p * f)

omit [Nontrivial A] in
theorem scaledAS_eval₂ {B : Type} [CommRing B] (i : A →+* B) (x : B) :
    (scaledASPolynomial p f z).eval₂ i x =
      x ^ p - i ((z : A) ^ (p - 1)) * x - i ((z : A) ^ p * f) := by
  simp only [scaledASPolynomial, eval₂_sub, eval₂_X_pow, eval₂_mul, eval₂_C, eval₂_X]

omit [Fact p.Prime] in
theorem scaledAS_pow {B : Type} [CommRing B] (hp : p ≠ 0) (x y : B) :
    (x * y) ^ p - y ^ (p - 1) * (x * y) = y ^ p * (x ^ p - x) := by
  have h : y ^ (p - 1) * y = y ^ p := pow_sub_one_mul hp _
  rw [mul_pow]
  linear_combination (-x) * h

/-- `V ↦ z W`. -/
def scaledASForward : AdjoinRoot (scaledASPolynomial p f z) →ₐ[A] PrimeASAlgebra p f :=
  AdjoinRoot.liftAlgHom _ (Algebra.ofId A _)
    (primeASGenerator p f * algebraMap A _ (z : A)) (by
      rw [scaledAS_eval₂]
      change _ - algebraMap A (PrimeASAlgebra p f) _ * _ - algebraMap A (PrimeASAlgebra p f) _ = 0
      rw [map_pow, map_mul, map_pow, scaledAS_pow p (Fact.out : p.Prime).ne_zero,
        primeASGenerator_equation]
      ring)

/-- `W ↦ z⁻¹ V`. -/
def scaledASBackward : PrimeASAlgebra p f →ₐ[A] AdjoinRoot (scaledASPolynomial p f z) :=
  AdjoinRoot.liftAlgHom _ (Algebra.ofId A _)
    (AdjoinRoot.root (scaledASPolynomial p f z) * algebraMap A _ (↑z⁻¹ : A)) (by
    let B := AdjoinRoot (scaledASPolynomial p f z)
    let v : B := AdjoinRoot.root _
    let a : A →+* B := algebraMap A B
    have hrel : v ^ p - a ((z : A) ^ (p - 1)) * v - a ((z : A) ^ p * f) = 0 := by
      have h := AdjoinRoot.eval₂_root (scaledASPolynomial p f z)
      rw [scaledAS_eval₂] at h
      exact h
    have hzz : a (z : A) * a (↑z⁻¹ : A) = 1 := by rw [← map_mul]; simp
    have hu : IsUnit (a (z : A) ^ p) := (IsUnit.of_mul_eq_one _ hzz).pow p
    change eval₂ (algebraMap A B) (v * a (↑z⁻¹ : A)) (primeASPolynomial p f) = 0
    rw [primeASPolynomial_eval₂]
    apply hu.mul_left_cancel
    have key := scaledAS_pow p (Fact.out : p.Prime).ne_zero (v * a (↑z⁻¹ : A)) (a (z : A))
    rw [mul_assoc, mul_comm (a (↑z⁻¹ : A)), hzz, mul_one] at key
    rw [mul_zero, mul_sub, ← key]
    simp only [map_pow, map_mul] at hrel
    linear_combination hrel)

theorem scaledASForward_root :
    scaledASForward p f z (AdjoinRoot.root (scaledASPolynomial p f z)) =
      primeASGenerator p f * algebraMap A _ (z : A) :=
  AdjoinRoot.liftAlgHom_root _ _ _ _

theorem scaledASBackward_generator :
    scaledASBackward p f z (primeASGenerator p f) =
      AdjoinRoot.root (scaledASPolynomial p f z) * algebraMap A _ (↑z⁻¹ : A) :=
  AdjoinRoot.liftAlgHom_root _ _ _ _

/-- `AdjoinRoot (V^p − z^{p−1} V − z^p f) ≃ PrimeASAlgebra p f`, `V ↦ z W`. -/
def scaledASEquiv : AdjoinRoot (scaledASPolynomial p f z) ≃ₐ[A] PrimeASAlgebra p f :=
  AlgEquiv.ofAlgHom (scaledASForward p f z) (scaledASBackward p f z)
    (by
      apply primeASAlgebra_hom_ext
      change scaledASForward p f z (scaledASBackward p f z (primeASGenerator p f)) = _
      rw [scaledASBackward_generator, map_mul, AlgHom.commutes, scaledASForward_root,
        mul_assoc, ← map_mul, Units.mul_inv, map_one, mul_one]
      rfl)
    (by
      apply AdjoinRoot.algHom_ext
      change scaledASBackward p f z (scaledASForward p f z (AdjoinRoot.root _)) = _
      rw [scaledASForward_root, map_mul, AlgHom.commutes, scaledASBackward_generator,
        mul_assoc, ← map_mul, Units.inv_mul, map_one, mul_one]
      rfl)

end Scaling

/-! ## The overlap maps -/

/-- The unit `T^m` of the overlap. -/
def asScale : (O[T;T⁻¹])ˣ where
  val := LaurentPolynomial.T m
  inv := LaurentPolynomial.T (-(m : ℤ))
  val_inv := by rw [← LaurentPolynomial.T_add, add_neg_cancel, LaurentPolynomial.T_zero]
  inv_val := by rw [← LaurentPolynomial.T_add, neg_add_cancel, LaurentPolynomial.T_zero]

variable {O p m F}

theorem asReflect_laurent (hF : F.natDegree ≤ p * m) :
    asLaurent O (asReflect O p m F) = LaurentPolynomial.T (p * m : ℕ) * asOpposite O F := by
  have h := Polynomial.eval₂_reflect_mul_pow LaurentPolynomial.C
    (LaurentPolynomial.T (-1) : O[T;T⁻¹]) (p * m) F hF
  simp only [LaurentPolynomial.invOf_T, neg_neg] at h
  have hT : (LaurentPolynomial.T (-1) : O[T;T⁻¹]) ^ (p * m) * LaurentPolynomial.T (p * m : ℕ) = 1 := by
    rw [LaurentPolynomial.T_pow, ← LaurentPolynomial.T_add]
    simp
  change eval₂ LaurentPolynomial.C (LaurentPolynomial.T 1) (reflect (p * m) F) = _
  change _ = _ * eval₂ LaurentPolynomial.C (LaurentPolynomial.T (-1)) F
  rw [← h]
  linear_combination (eval₂ LaurentPolynomial.C (LaurentPolynomial.T 1) (reflect (p * m) F)) * hT.symm

theorem asInfinityPolynomial_laurent (hF : F.natDegree ≤ p * m) :
    (asInfinityPolynomial O p m F).map (asLaurent O) =
      scaledASPolynomial p (asOpposite O F) (asScale O m) := by
  have h1 : asLaurent O (X ^ ((p - 1) * m)) = ((asScale O m : (O[T;T⁻¹])ˣ) : O[T;T⁻¹]) ^ (p - 1) := by
    change eval₂ LaurentPolynomial.C (LaurentPolynomial.T 1) (X ^ ((p - 1) * m)) =
      (LaurentPolynomial.T (m : ℤ)) ^ (p - 1)
    rw [eval₂_X_pow, LaurentPolynomial.T_pow, LaurentPolynomial.T_pow]
    congr 1
    rw [Nat.cast_mul]
    ring
  have h2 : (LaurentPolynomial.T ((p * m : ℕ) : ℤ) : O[T;T⁻¹]) =
      ((asScale O m : (O[T;T⁻¹])ˣ) : O[T;T⁻¹]) ^ p := by
    change _ = (LaurentPolynomial.T (m : ℤ)) ^ p
    rw [LaurentPolynomial.T_pow]
    congr 1
  rw [asInfinityPolynomial, scaledASPolynomial]
  simp only [Polynomial.map_sub, Polynomial.map_mul, Polynomial.map_pow, Polynomial.map_X,
    Polynomial.map_C]
  rw [asReflect_laurent hF, h1, h2]

/-- The overlap as the base change of the affine chart along `Z ↦ T⁻¹`. -/
def asAffineTensorEquiv :
    letI := (asOpposite O).toAlgebra
    letI : Module O[X] O[T;T⁻¹] := Algebra.toModule
    O[T;T⁻¹] ⊗[O[X]] asAffineRing O p F ≃ₐ[O[T;T⁻¹]] asOverlapRing O p F := by
  letI := (asOpposite O).toAlgebra
  letI : Module O[X] O[T;T⁻¹] := Algebra.toModule
  exact primeASBaseChangeEquiv p (B := O[T;T⁻¹]) F

/-- The overlap as the base change of the infinity chart along `w ↦ T`. -/
def asInfinityTensorEquiv (hF : F.natDegree ≤ p * m) :
    letI := (asLaurent O).toAlgebra
    letI : Module O[X] O[T;T⁻¹] := Algebra.toModule
    O[T;T⁻¹] ⊗[O[X]] asInfinityRing O p m F ≃ₐ[O[T;T⁻¹]] asOverlapRing O p F := by
  letI := (asLaurent O).toAlgebra
  letI : Module O[X] O[T;T⁻¹] := Algebra.toModule
  exact (Ree.InfinityChart.rootBaseChange (B := O[T;T⁻¹]) (asInfinityPolynomial O p m F)).trans
    ((AdjoinRoot.algEquivOfEq _ _ _ (asInfinityPolynomial_laurent hF)).trans
      (scaledASEquiv p (asOpposite O F) (asScale O m)))

/-- `Z ↦ T⁻¹`, `W ↦ W`. -/
def asAffineOverlap : asAffineRing O p F →+* asOverlapRing O p F := by
  letI := (asOpposite O).toAlgebra
  letI : Module O[X] O[T;T⁻¹] := Algebra.toModule
  exact (asAffineTensorEquiv (O := O) (p := p) (F := F)).toRingHom.comp
    Algebra.TensorProduct.includeRight.toRingHom

/-- `w ↦ T`, `V ↦ T^m W`. -/
def asInfinityOverlap (hF : F.natDegree ≤ p * m) : asInfinityRing O p m F →+* asOverlapRing O p F := by
  letI := (asLaurent O).toAlgebra
  letI : Module O[X] O[T;T⁻¹] := Algebra.toModule
  exact (asInfinityTensorEquiv hF).toRingHom.comp Algebra.TensorProduct.includeRight.toRingHom

theorem asAffineOverlap_localization :
    letI := (asAffineOverlap (O := O) (p := p) (F := F)).toAlgebra
    IsLocalization.Away (algebraMap O[X] (asAffineRing O p F) X) (asOverlapRing O p F) := by
  letI := (asOpposite O).toAlgebra
  letI : Module O[X] O[T;T⁻¹] := Algebra.toModule
  letI : IsLocalization.Away (X : O[X]) O[T;T⁻¹] := asOpposite_localization O
  letI := Algebra.TensorProduct.rightAlgebra (R := O[X]) (A := O[T;T⁻¹]) (B := asAffineRing O p F)
  exact (IsLocalization.isLocalization_iff_of_ringEquiv
    (Submonoid.powers (algebraMap O[X] (asAffineRing O p F) X))
      (asAffineTensorEquiv (O := O) (p := p) (F := F)).toRingEquiv).mp
        (inferInstanceAs (IsLocalization.Away
          (algebraMap O[X] (asAffineRing O p F) X)
          (O[T;T⁻¹] ⊗[O[X]] asAffineRing O p F)))

theorem asInfinityOverlap_localization (hF : F.natDegree ≤ p * m) :
    letI := (asInfinityOverlap hF).toAlgebra
    IsLocalization.Away (algebraMap O[X] (asInfinityRing O p m F) X) (asOverlapRing O p F) := by
  letI := (asLaurent O).toAlgebra
  letI : Module O[X] O[T;T⁻¹] := Algebra.toModule
  letI : IsLocalization.Away (X : O[X]) O[T;T⁻¹] := asLaurent_localization O
  letI := Algebra.TensorProduct.rightAlgebra (R := O[X]) (A := O[T;T⁻¹])
    (B := asInfinityRing O p m F)
  exact (IsLocalization.isLocalization_iff_of_ringEquiv
    (Submonoid.powers (algebraMap O[X] (asInfinityRing O p m F) X))
      (asInfinityTensorEquiv hF).toRingEquiv).mp
        (inferInstanceAs (IsLocalization.Away
          (algebraMap O[X] (asInfinityRing O p m F) X)
          (O[T;T⁻¹] ⊗[O[X]] asInfinityRing O p m F)))

/-! ## The glued scheme -/

/-- The overlap into the affine chart. -/
def asToAffine : Spec (.of (asOverlapRing O p F)) ⟶ Spec (.of (asAffineRing O p F)) :=
  Spec.map (CommRingCat.ofHom asAffineOverlap)

/-- The overlap into the infinity chart. -/
def asToInfinity (hF : F.natDegree ≤ p * m) :
    Spec (.of (asOverlapRing O p F)) ⟶ Spec (.of (asInfinityRing O p m F)) :=
  Spec.map (CommRingCat.ofHom (asInfinityOverlap hF))

instance asToAffine_isOpenImmersion : IsOpenImmersion (asToAffine (O := O) (p := p) (F := F)) := by
  letI := (asAffineOverlap (O := O) (p := p) (F := F)).toAlgebra
  letI := asAffineOverlap_localization (O := O) (p := p) (F := F)
  exact IsOpenImmersion.of_isLocalization (algebraMap O[X] (asAffineRing O p F) X)

instance asToInfinity_isOpenImmersion (hF : F.natDegree ≤ p * m) :
    IsOpenImmersion (asToInfinity hF) := by
  letI := (asInfinityOverlap hF).toAlgebra
  letI := asInfinityOverlap_localization hF
  exact IsOpenImmersion.of_isLocalization (algebraMap O[X] (asInfinityRing O p m F) X)

variable (O p m F)

/-- **The Artin–Schreier model** `W^p − W = F(Z)` over `O`, with its chart at infinity. -/
def asModel (hF : F.natDegree ≤ p * m) : Scheme :=
  pushout (asToAffine (O := O) (p := p) (F := F)) (asToInfinity hF)

/-- The affine chart `Spec O[Z][W]/(W^p − W − F)`. -/
def asAffineChart (hF : F.natDegree ≤ p * m) :
    Spec (.of (asAffineRing O p F)) ⟶ asModel O p m F hF :=
  pushout.inl _ _

/-- The chart at infinity `Spec O[w][V]/(V^p − w^{(p−1)m}V − F♯)`. -/
def asInfinityChart (hF : F.natDegree ≤ p * m) :
    Spec (.of (asInfinityRing O p m F)) ⟶ asModel O p m F hF :=
  pushout.inr _ _

instance asAffineChart_isOpenImmersion (hF : F.natDegree ≤ p * m) :
    IsOpenImmersion (asAffineChart O p m F hF) :=
  (binaryGluing_open _ _).1

instance asInfinityChart_isOpenImmersion (hF : F.natDegree ≤ p * m) :
    IsOpenImmersion (asInfinityChart O p m F hF) :=
  (binaryGluing_open _ _).2

theorem asCharts_cover (hF : F.natDegree ≤ p * m) (z : (asModel O p m F hF).carrier) :
    (∃ x, asAffineChart O p m F hF x = z) ∨ (∃ y, asInfinityChart O p m F hF y = z) :=
  binaryGluing_jointly_surjective _ _ z

theorem asCharts_agree (hF : F.natDegree ≤ p * m) :
    asToAffine ≫ asAffineChart O p m F hF = asToInfinity hF ≫ asInfinityChart O p m F hF :=
  pushout.condition

/-! ## The structure map -/

variable {O p m F}

theorem asAffineOverlap_constants :
    (asAffineOverlap (O := O) (p := p) (F := F)).comp
        ((algebraMap O[X] (asAffineRing O p F)).comp C) =
      (algebraMap O[T;T⁻¹] (asOverlapRing O p F)).comp LaurentPolynomial.C := by
  letI := (asOpposite O).toAlgebra
  letI : Module O[X] O[T;T⁻¹] := Algebra.toModule
  ext a
  change (asAffineTensorEquiv (O := O) (p := p) (F := F))
      (Algebra.TensorProduct.includeRight (algebraMap O[X] (asAffineRing O p F) (C a))) = _
  rw [AlgHom.commutes]
  change (asAffineTensorEquiv (O := O) (p := p) (F := F))
      (algebraMap O[T;T⁻¹] (O[T;T⁻¹] ⊗[O[X]] asAffineRing O p F) (asOpposite O (C a))) = _
  rw [AlgEquiv.commutes]
  simp [asOpposite]

theorem asInfinityOverlap_constants (hF : F.natDegree ≤ p * m) :
    (asInfinityOverlap hF).comp ((algebraMap O[X] (asInfinityRing O p m F)).comp C) =
      (algebraMap O[T;T⁻¹] (asOverlapRing O p F)).comp LaurentPolynomial.C := by
  letI := (asLaurent O).toAlgebra
  letI : Module O[X] O[T;T⁻¹] := Algebra.toModule
  ext a
  change (asInfinityTensorEquiv hF)
      (Algebra.TensorProduct.includeRight (algebraMap O[X] (asInfinityRing O p m F) (C a))) = _
  rw [AlgHom.commutes]
  change (asInfinityTensorEquiv hF)
      (algebraMap O[T;T⁻¹] (O[T;T⁻¹] ⊗[O[X]] asInfinityRing O p m F) (asLaurent O (C a))) = _
  rw [AlgEquiv.commutes]
  simp [asLaurent]

variable (O p m F)

/-- The affine chart over `O`. -/
def asAffineStructure : Spec (.of (asAffineRing O p F)) ⟶ Spec (.of O) :=
  Spec.map (CommRingCat.ofHom ((algebraMap O[X] (asAffineRing O p F)).comp C))

/-- The infinity chart over `O`. -/
def asInfinityStructure : Spec (.of (asInfinityRing O p m F)) ⟶ Spec (.of O) :=
  Spec.map (CommRingCat.ofHom ((algebraMap O[X] (asInfinityRing O p m F)).comp C))

theorem asStructures_agree (hF : F.natDegree ≤ p * m) :
    asToAffine ≫ asAffineStructure O p F = asToInfinity hF ≫ asInfinityStructure O p m F := by
  simp only [asToAffine, asToInfinity, asAffineStructure, asInfinityStructure,
    ← Spec.map_comp, ← CommRingCat.ofHom_comp, asAffineOverlap_constants,
    asInfinityOverlap_constants]

/-- The structure map `asModel → Spec O`. -/
def asStructure (hF : F.natDegree ≤ p * m) : asModel O p m F hF ⟶ Spec (.of O) :=
  pushout.desc (asAffineStructure O p F) (asInfinityStructure O p m F) (asStructures_agree O p m F hF)

@[simp] theorem asAffineChart_structure (hF : F.natDegree ≤ p * m) :
    asAffineChart O p m F hF ≫ asStructure O p m F hF = asAffineStructure O p F :=
  pushout.inl_desc _ _ _

@[simp] theorem asInfinityChart_structure (hF : F.natDegree ≤ p * m) :
    asInfinityChart O p m F hF ≫ asStructure O p m F hF = asInfinityStructure O p m F :=
  pushout.inr_desc _ _ _

/-! ## The projection to `ℙ¹_O` -/

variable {O p m F}

/-- `O[T,T⁻¹] → overlap` is compatible with the affine coordinate. -/
theorem asAffineOverlap_base :
    (asAffineOverlap (O := O) (p := p) (F := F)).comp (algebraMap O[X] (asAffineRing O p F)) =
      (algebraMap O[T;T⁻¹] (asOverlapRing O p F)).comp (asOpposite O) := by
  letI := (asOpposite O).toAlgebra
  letI : Module O[X] O[T;T⁻¹] := Algebra.toModule
  apply RingHom.ext
  intro q
  change (asAffineTensorEquiv (O := O) (p := p) (F := F))
      (Algebra.TensorProduct.includeRight (algebraMap O[X] (asAffineRing O p F) q)) = _
  rw [AlgHom.commutes]
  change (asAffineTensorEquiv (O := O) (p := p) (F := F))
      (algebraMap O[T;T⁻¹] (O[T;T⁻¹] ⊗[O[X]] asAffineRing O p F) (asOpposite O q)) = _
  exact (asAffineTensorEquiv (O := O) (p := p) (F := F)).commutes _

theorem asInfinityOverlap_base (hF : F.natDegree ≤ p * m) :
    (asInfinityOverlap hF).comp (algebraMap O[X] (asInfinityRing O p m F)) =
      (algebraMap O[T;T⁻¹] (asOverlapRing O p F)).comp (asLaurent O) := by
  letI := (asLaurent O).toAlgebra
  letI : Module O[X] O[T;T⁻¹] := Algebra.toModule
  apply RingHom.ext
  intro q
  change (asInfinityTensorEquiv hF)
      (Algebra.TensorProduct.includeRight (algebraMap O[X] (asInfinityRing O p m F) q)) = _
  rw [AlgHom.commutes]
  change (asInfinityTensorEquiv hF)
      (algebraMap O[T;T⁻¹] (O[T;T⁻¹] ⊗[O[X]] asInfinityRing O p m F) (asLaurent O q)) = _
  exact (asInfinityTensorEquiv hF).commutes _

variable (O p m F)

/-- The affine chart over `Spec O[Z]`. -/
def asAffineProjection : Spec (.of (asAffineRing O p F)) ⟶ Spec (.of O[X]) :=
  Spec.map (CommRingCat.ofHom (algebraMap O[X] (asAffineRing O p F)))

/-- The infinity chart over `Spec O[w]`. -/
def asInfinityProjection : Spec (.of (asInfinityRing O p m F)) ⟶ Spec (.of O[X]) :=
  Spec.map (CommRingCat.ofHom (algebraMap O[X] (asInfinityRing O p m F)))

theorem asProjection_gluing (hF : F.natDegree ≤ p * m) :
    asToAffine ≫ (asAffineProjection O p F ≫ P1.affine O) =
      asToInfinity hF ≫ (asInfinityProjection O p m F ≫ P1.infinity O) := by
  have ha : asToAffine ≫ asAffineProjection O p F =
      Spec.map (CommRingCat.ofHom (algebraMap O[T;T⁻¹] (asOverlapRing O p F))) ≫ P1.negative O := by
    simp only [asToAffine, asAffineProjection, P1.negative, ← Spec.map_comp,
      ← CommRingCat.ofHom_comp, asAffineOverlap_base]
  have hi : asToInfinity hF ≫ asInfinityProjection O p m F =
      Spec.map (CommRingCat.ofHom (algebraMap O[T;T⁻¹] (asOverlapRing O p F))) ≫ P1.positive O := by
    simp only [asToInfinity, asInfinityProjection, P1.positive, ← Spec.map_comp,
      ← CommRingCat.ofHom_comp, asInfinityOverlap_base]
  rw [← Category.assoc, ha, ← Category.assoc, hi, Category.assoc, Category.assoc]
  congr 1
  exact pushout.condition

/-- **The projection `asModel → ℙ¹_O`** (`(Z, W) ↦ Z`, `(w, V) ↦ w`). -/
def asProjection (hF : F.natDegree ≤ p * m) : asModel O p m F hF ⟶ P1 O :=
  pushout.desc (asAffineProjection O p F ≫ P1.affine O)
    (asInfinityProjection O p m F ≫ P1.infinity O) (asProjection_gluing O p m F hF)

@[simp] theorem asAffineChart_projection (hF : F.natDegree ≤ p * m) :
    asAffineChart O p m F hF ≫ asProjection O p m F hF = asAffineProjection O p F ≫ P1.affine O :=
  pushout.inl_desc _ _ _

@[simp] theorem asInfinityChart_projection (hF : F.natDegree ≤ p * m) :
    asInfinityChart O p m F hF ≫ asProjection O p m F hF =
      asInfinityProjection O p m F ≫ P1.infinity O :=
  pushout.inr_desc _ _ _

theorem asProjection_structure (hF : F.natDegree ≤ p * m) :
    asProjection O p m F hF ≫ P1.structure O = asStructure O p m F hF := by
  apply pushout.hom_ext
  · change asAffineChart O p m F hF ≫ asProjection O p m F hF ≫ P1.structure O =
      asAffineChart O p m F hF ≫ asStructure O p m F hF
    rw [← Category.assoc, asAffineChart_projection, Category.assoc, P1.affine_structure,
      asAffineChart_structure]
    simp only [asAffineProjection, P1.constants, asAffineStructure, ← Spec.map_comp,
      ← CommRingCat.ofHom_comp]
  · change asInfinityChart O p m F hF ≫ asProjection O p m F hF ≫ P1.structure O =
      asInfinityChart O p m F hF ≫ asStructure O p m F hF
    rw [← Category.assoc, asInfinityChart_projection, Category.assoc, P1.infinity_structure,
      asInfinityChart_structure]
    simp only [asInfinityProjection, P1.constants, asInfinityStructure, ← Spec.map_comp,
      ← CommRingCat.ofHom_comp]

end Katz.ComponentModel
