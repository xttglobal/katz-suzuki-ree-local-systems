/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Full.ComponentModel.ASModel
import Mathlib.RingTheory.PolynomialAlgebra
import Mathlib.Algebra.Category.Ring.Constructions

/-! # Base change of the Artin–Schreier chart rings

For a ring map `r : O →+* B` (both nontrivial) we define the base-change ring maps
of the three rings of `asModel`:

* `asAffineBaseChange r p F : asAffineRing O p F →+* asAffineRing B p (F.map r)`;
* `asInfinityBaseChange r p m F : asInfinityRing O p m F →+* asInfinityRing B p m (F.map r)`;
* `asOverlapBaseChange r p F : asOverlapRing O p F →+* asOverlapRing B p (F.map r)`;

prove that they commute with the overlap maps, and that the three relevant squares
of commutative rings are pushouts:

* `asAffineChart_isPushout`: `O → asAffineRing O`, `O → B`, i.e.
  `asAffineRing B = B ⊗_O asAffineRing O` (same for the infinity chart);
* `asAffineOverlap_isPushout`, `asInfinityOverlap_isPushout`: the overlap of the
  base change is the base change of the overlap.
-/
noncomputable section
namespace Katz.ComponentModel
open Polynomial Ladic CategoryTheory CategoryTheory.Limits
open scoped TensorProduct LaurentPolynomial
set_option autoImplicit false
set_option linter.unusedSectionVars false

/-! ## `AdjoinRoot` base change is a pushout of rings -/

section RootPushout
variable {R S : Type} [CommRing R] [CommRing S]

/-- `AdjoinRoot P → AdjoinRoot Q` for `Q = P.map f`. -/
def rootMap (f : R →+* S) (P : R[X]) (Q : S[X]) (h : P.map f = Q) :
    AdjoinRoot P →+* AdjoinRoot Q :=
  AdjoinRoot.map f P Q (by rw [h])

@[simp] theorem rootMap_of (f : R →+* S) (P : R[X]) (Q : S[X]) (h : P.map f = Q) (a : R) :
    rootMap f P Q h (AdjoinRoot.of P a) = AdjoinRoot.of Q (f a) :=
  AdjoinRoot.map_of _ _ _ _ _

@[simp] theorem rootMap_root (f : R →+* S) (P : R[X]) (Q : S[X]) (h : P.map f = Q) :
    rootMap f P Q h (AdjoinRoot.root P) = AdjoinRoot.root Q :=
  AdjoinRoot.map_root _ _ _ _

theorem rootMap_comp_of (f : R →+* S) (P : R[X]) (Q : S[X]) (h : P.map f = Q) :
    (rootMap f P Q h).comp (AdjoinRoot.of P) = (AdjoinRoot.of Q).comp f := by
  ext a
  simp

/-- **`S ⊗_R AdjoinRoot P = AdjoinRoot (P.map f)`**, as a pushout of commutative rings. -/
theorem rootMap_isPushout (f : R →+* S) (P : R[X]) (Q : S[X]) (h : P.map f = Q) :
    IsPushout (CommRingCat.ofHom f) (CommRingCat.ofHom (AdjoinRoot.of P))
      (CommRingCat.ofHom (AdjoinRoot.of Q)) (CommRingCat.ofHom (rootMap f P Q h)) := by
  subst h
  letI := f.toAlgebra
  let e := Ree.InfinityChart.rootBaseChange (B := S) P
  refine (CommRingCat.isPushout_tensorProduct R S (AdjoinRoot P)).of_iso (Iso.refl _)
    (Iso.refl _) (Iso.refl _) e.toRingEquiv.toCommRingCatIso ?_ ?_ ?_ ?_
  · rfl
  · rfl
  · ext s
    change e (s ⊗ₜ[R] 1) = AdjoinRoot.of (P.map f) s
    exact e.commutes s
  · apply CommRingCat.hom_ext
    apply AdjoinRoot.ringHom_ext
    · ext a
      change e (Algebra.TensorProduct.includeRight (algebraMap R (AdjoinRoot P) a)) =
        rootMap f P (P.map f) rfl (AdjoinRoot.of P a)
      rw [rootMap_of, AlgHom.commutes,
        IsScalarTower.algebraMap_apply R S (S ⊗[R] AdjoinRoot P), e.commutes]
      rfl
    · change e (1 ⊗ₜ[R] AdjoinRoot.root P) = rootMap f P (P.map f) rfl (AdjoinRoot.root P)
      rw [rootMap_root]
      exact Ree.InfinityChart.rootBaseChange_root P

end RootPushout

/-! ## Laurent polynomials -/

section Laurent
variable {O B : Type} [CommRing O] [CommRing B] (r : O →+* B)

/-- The unit `T` of `B[T,T⁻¹]`. -/
def asLaurentUnit (B : Type) [CommRing B] : (B[T;T⁻¹])ˣ where
  val := LaurentPolynomial.T 1
  inv := LaurentPolynomial.T (-1)
  val_inv := by rw [← LaurentPolynomial.T_add]; simp
  inv_val := by rw [← LaurentPolynomial.T_add]; simp

/-- Coefficientwise `r` on Laurent polynomials. -/
def asLaurentMap : O[T;T⁻¹] →+* B[T;T⁻¹] :=
  LaurentPolynomial.eval₂ (LaurentPolynomial.C.comp r) (asLaurentUnit B)

@[simp] theorem asLaurentMap_C (a : O) :
    asLaurentMap r (LaurentPolynomial.C a) = LaurentPolynomial.C (r a) := by
  rw [asLaurentMap, LaurentPolynomial.eval₂_C]
  rfl

@[simp] theorem asLaurentMap_T (n : ℤ) :
    asLaurentMap r (LaurentPolynomial.T n) = LaurentPolynomial.T n := by
  rw [asLaurentMap, LaurentPolynomial.eval₂_T]
  rcases Int.eq_nat_or_neg n with ⟨k, rfl | rfl⟩
  · rw [zpow_natCast, Units.val_pow_eq_pow_val]
    change (LaurentPolynomial.T 1 : B[T;T⁻¹]) ^ k = _
    rw [LaurentPolynomial.T_pow, mul_one]
  · rw [zpow_neg, zpow_natCast, ← inv_pow, Units.val_pow_eq_pow_val]
    change (LaurentPolynomial.T (-1) : B[T;T⁻¹]) ^ k = _
    rw [LaurentPolynomial.T_pow, mul_neg_one]

theorem asLaurentMap_opposite :
    (asLaurentMap r).comp (asOpposite O) = (asOpposite B).comp (mapRingHom r) := by
  apply Polynomial.ringHom_ext
  · intro a
    simp [asOpposite]
  · simp [asOpposite]

theorem asLaurentMap_laurent :
    (asLaurentMap r).comp (asLaurent O) = (asLaurent B).comp (mapRingHom r) := by
  apply Polynomial.ringHom_ext
  · intro a
    simp [asLaurent]
  · simp [asLaurent]

theorem asLaurentMap_opposite_apply (q : O[X]) :
    asLaurentMap r (asOpposite O q) = asOpposite B (q.map r) :=
  RingHom.congr_fun (asLaurentMap_opposite r) q

end Laurent

/-! ## The base-change ring maps -/

section BaseChange
variable {O B : Type} [CommRing O] [CommRing B] [Nontrivial O] [Nontrivial B] (r : O →+* B)
  (p : ℕ) [Fact p.Prime] (m : ℕ) (F : O[X])

theorem primeASPolynomial_map {A C : Type} [CommRing A] [CommRing C] [Nontrivial A]
    [Nontrivial C] (g : A →+* C) (a : A) :
    (primeASPolynomial p a).map g = primeASPolynomial p (g a) := by
  simp [primeASPolynomial]

theorem asInfinityPolynomial_map :
    (asInfinityPolynomial O p m F).map (mapRingHom r) = asInfinityPolynomial B p m (F.map r) := by
  simp [asInfinityPolynomial, asReflect, Polynomial.reflect_map]

/-- `O[Z][W]/(W^p − W − F) → B[Z][W]/(W^p − W − F^r)`. -/
def asAffineBaseChange : asAffineRing O p F →+* asAffineRing B p (F.map r) :=
  rootMap (mapRingHom r) _ _ (by rw [primeASPolynomial_map]; rfl)

/-- The infinity chart ring, base-changed along `r`. -/
def asInfinityBaseChange : asInfinityRing O p m F →+* asInfinityRing B p m (F.map r) :=
  rootMap (mapRingHom r) _ _ (asInfinityPolynomial_map r p m F)

/-- The overlap ring, base-changed along `r`. -/
def asOverlapBaseChange : asOverlapRing O p F →+* asOverlapRing B p (F.map r) :=
  rootMap (asLaurentMap r) _ _ (by rw [primeASPolynomial_map, asLaurentMap_opposite_apply])

variable {p m F}

theorem asAffineOverlap_root :
    asAffineOverlap (O := O) (p := p) (F := F) (AdjoinRoot.root (primeASPolynomial p F)) =
      AdjoinRoot.root _ := by
  letI := (asOpposite O).toAlgebra
  letI : Module O[X] O[T;T⁻¹] := Algebra.toModule
  exact primeASTensorForward_generator p (B := O[T;T⁻¹]) F

theorem asInfinityOverlap_root (hF : F.natDegree ≤ p * m) :
    asInfinityOverlap hF (AdjoinRoot.root (asInfinityPolynomial O p m F)) =
      primeASGenerator p (asOpposite O F) *
        algebraMap O[T;T⁻¹] _ ((asScale O m : (O[T;T⁻¹])ˣ) : O[T;T⁻¹]) := by
  letI := (asLaurent O).toAlgebra
  letI : Module O[X] O[T;T⁻¹] := Algebra.toModule
  change scaledASForward p (asOpposite O F) (asScale O m)
    (AdjoinRoot.algEquivOfEq _ _ _ (asInfinityPolynomial_laurent hF)
      (Ree.InfinityChart.rootBaseChange (B := O[T;T⁻¹]) (asInfinityPolynomial O p m F)
        (1 ⊗ₜ[O[X]] AdjoinRoot.root _))) = _
  rw [Ree.InfinityChart.rootBaseChange_root]
  exact (congrArg (scaledASForward p (asOpposite O F) (asScale O m))
    (AdjoinRoot.algEquivOfEq_root _ _ _)).trans (scaledASForward_root _ _ _)

theorem asAffineOverlap_baseChange :
    (asAffineOverlap (O := B) (p := p) (F := F.map r)).comp (asAffineBaseChange r p F) =
      (asOverlapBaseChange r p F).comp (asAffineOverlap (O := O) (p := p) (F := F)) := by
  apply AdjoinRoot.ringHom_ext
  · apply RingHom.ext
    intro q
    have h1 := RingHom.congr_fun (asAffineOverlap_base (O := B) (p := p) (F := F.map r)) (q.map r)
    have h2 := RingHom.congr_fun (asAffineOverlap_base (O := O) (p := p) (F := F)) q
    simp only [RingHom.comp_apply] at h1 h2 ⊢
    rw [asAffineBaseChange, rootMap_of, coe_mapRingHom]
    change asAffineOverlap (algebraMap B[X] _ (q.map r)) =
      asOverlapBaseChange r p F (asAffineOverlap (algebraMap O[X] _ q))
    rw [h1, h2, asOverlapBaseChange]
    change _ = rootMap _ _ _ _ (AdjoinRoot.of _ _)
    rw [rootMap_of, asLaurentMap_opposite_apply]
    rfl
  · change asAffineOverlap (asAffineBaseChange r p F (AdjoinRoot.root _)) =
      asOverlapBaseChange r p F (asAffineOverlap (AdjoinRoot.root _))
    rw [asAffineBaseChange, rootMap_root, asAffineOverlap_root, asAffineOverlap_root,
      asOverlapBaseChange, rootMap_root]

theorem asInfinityOverlap_baseChange (hF : F.natDegree ≤ p * m)
    (hFB : (F.map r).natDegree ≤ p * m) :
    (asInfinityOverlap hFB).comp (asInfinityBaseChange r p m F) =
      (asOverlapBaseChange r p F).comp (asInfinityOverlap hF) := by
  apply AdjoinRoot.ringHom_ext
  · apply RingHom.ext
    intro q
    have h1 := RingHom.congr_fun (asInfinityOverlap_base hFB) (q.map r)
    have h2 := RingHom.congr_fun (asInfinityOverlap_base hF) q
    simp only [RingHom.comp_apply] at h1 h2 ⊢
    rw [asInfinityBaseChange, rootMap_of, coe_mapRingHom]
    change asInfinityOverlap hFB (algebraMap B[X] _ (q.map r)) =
      asOverlapBaseChange r p F (asInfinityOverlap hF (algebraMap O[X] _ q))
    rw [h1, h2, asOverlapBaseChange]
    change _ = rootMap _ _ _ _ (AdjoinRoot.of _ _)
    rw [rootMap_of, ← RingHom.comp_apply (asLaurentMap r), asLaurentMap_laurent]
    rfl
  · change asInfinityOverlap hFB (asInfinityBaseChange r p m F (AdjoinRoot.root _)) =
      asOverlapBaseChange r p F (asInfinityOverlap hF (AdjoinRoot.root _))
    rw [asInfinityBaseChange, rootMap_root, asInfinityOverlap_root, asInfinityOverlap_root,
      map_mul, asOverlapBaseChange, primeASGenerator, primeASGenerator, rootMap_root]
    congr 1
    change _ = rootMap _ _ _ _ (AdjoinRoot.of _ _)
    rw [rootMap_of]
    change _ = AdjoinRoot.of _ (asLaurentMap r (LaurentPolynomial.T (m : ℤ)))
    rw [asLaurentMap_T]
    rfl

theorem asAffineBaseChange_constants :
    (asAffineBaseChange r p F).comp ((algebraMap O[X] (asAffineRing O p F)).comp C) =
      ((algebraMap B[X] (asAffineRing B p (F.map r))).comp C).comp r := by
  ext a
  change asAffineBaseChange r p F (AdjoinRoot.of _ (C a)) = AdjoinRoot.of _ (C (r a))
  rw [asAffineBaseChange, rootMap_of]
  simp

theorem asInfinityBaseChange_constants :
    (asInfinityBaseChange r p m F).comp ((algebraMap O[X] (asInfinityRing O p m F)).comp C) =
      ((algebraMap B[X] (asInfinityRing B p m (F.map r))).comp C).comp r := by
  ext a
  change asInfinityBaseChange r p m F (AdjoinRoot.of _ (C a)) = AdjoinRoot.of _ (C (r a))
  rw [asInfinityBaseChange, rootMap_of]
  simp

/-! ## The pushout squares -/

omit [Nontrivial O] [Nontrivial B] in
/-- `B[X] = B ⊗_O O[X]`. -/
theorem polynomial_isPushout :
    IsPushout (CommRingCat.ofHom r) (CommRingCat.ofHom (C : O →+* O[X]))
      (CommRingCat.ofHom (C : B →+* B[X])) (CommRingCat.ofHom (mapRingHom r)) := by
  letI := r.toAlgebra
  letI : Algebra O[X] B[X] := Polynomial.algebra O B
  exact CommRingCat.isPushout_of_isPushout O B O[X] B[X]

omit [Nontrivial O] [Nontrivial B] in
/-- `B ⊗_O AdjoinRoot P = AdjoinRoot (P.map (mapRingHom r))` for `P` over `O[X]`. -/
theorem rootChart_isPushout (P : O[X][X]) (Q : B[X][X]) (h : P.map (mapRingHom r) = Q) :
    IsPushout (CommRingCat.ofHom r) (CommRingCat.ofHom ((AdjoinRoot.of P).comp C))
      (CommRingCat.ofHom ((AdjoinRoot.of Q).comp C))
      (CommRingCat.ofHom (rootMap (mapRingHom r) P Q h)) := by
  have := (polynomial_isPushout r).paste_vert (rootMap_isPushout (mapRingHom r) P Q h)
  simpa only [← CommRingCat.ofHom_comp] using this

theorem asAffineChart_isPushout :
    IsPushout (CommRingCat.ofHom r)
      (CommRingCat.ofHom ((algebraMap O[X] (asAffineRing O p F)).comp C))
      (CommRingCat.ofHom ((algebraMap B[X] (asAffineRing B p (F.map r))).comp C))
      (CommRingCat.ofHom (asAffineBaseChange r p F)) :=
  rootChart_isPushout r _ _ _

theorem asInfinityChart_isPushout :
    IsPushout (CommRingCat.ofHom r)
      (CommRingCat.ofHom ((algebraMap O[X] (asInfinityRing O p m F)).comp C))
      (CommRingCat.ofHom ((algebraMap B[X] (asInfinityRing B p m (F.map r))).comp C))
      (CommRingCat.ofHom (asInfinityBaseChange r p m F)) :=
  rootChart_isPushout r _ _ _

theorem asAffineOverlap_isPushout :
    IsPushout (CommRingCat.ofHom (asAffineBaseChange r p F))
      (CommRingCat.ofHom (asAffineOverlap (O := O) (p := p) (F := F)))
      (CommRingCat.ofHom (asAffineOverlap (O := B) (p := p) (F := F.map r)))
      (CommRingCat.ofHom (asOverlapBaseChange r p F)) := by
  letI := (asAffineOverlap (O := O) (p := p) (F := F)).toAlgebra
  letI := (asAffineOverlap (O := B) (p := p) (F := F.map r)).toAlgebra
  haveI := asAffineOverlap_localization (O := O) (p := p) (F := F)
  haveI : IsLocalization ((Submonoid.powers (algebraMap O[X] (asAffineRing O p F) X)).map
      (asAffineBaseChange r p F)) (asOverlapRing B p (F.map r)) := by
    rw [Submonoid.map_powers]
    have hX : asAffineBaseChange r p F (algebraMap O[X] (asAffineRing O p F) X) =
        algebraMap B[X] (asAffineRing B p (F.map r)) X := by
      change rootMap _ _ _ _ (AdjoinRoot.of _ _) = AdjoinRoot.of _ _
      rw [rootMap_of]
      simp
    rw [hX]
    exact asAffineOverlap_localization (O := B) (p := p) (F := F.map r)
  exact CommRingCat.isPushout_of_isLocalization _ _ (asAffineOverlap_baseChange r (p := p) (F := F)).symm
    (Submonoid.powers (algebraMap O[X] (asAffineRing O p F) X))

theorem asInfinityOverlap_isPushout (hF : F.natDegree ≤ p * m)
    (hFB : (F.map r).natDegree ≤ p * m) :
    IsPushout (CommRingCat.ofHom (asInfinityBaseChange r p m F))
      (CommRingCat.ofHom (asInfinityOverlap hF))
      (CommRingCat.ofHom (asInfinityOverlap hFB))
      (CommRingCat.ofHom (asOverlapBaseChange r p F)) := by
  letI := (asInfinityOverlap hF).toAlgebra
  letI := (asInfinityOverlap hFB).toAlgebra
  haveI := asInfinityOverlap_localization hF
  haveI : IsLocalization ((Submonoid.powers (algebraMap O[X] (asInfinityRing O p m F) X)).map
      (asInfinityBaseChange r p m F)) (asOverlapRing B p (F.map r)) := by
    rw [Submonoid.map_powers]
    have hX : asInfinityBaseChange r p m F (algebraMap O[X] (asInfinityRing O p m F) X) =
        algebraMap B[X] (asInfinityRing B p m (F.map r)) X := by
      change rootMap _ _ _ _ (AdjoinRoot.of _ _) = AdjoinRoot.of _ _
      rw [rootMap_of]
      simp
    rw [hX]
    exact asInfinityOverlap_localization hFB
  exact CommRingCat.isPushout_of_isLocalization _ _ (asInfinityOverlap_baseChange r hF hFB).symm
    (Submonoid.powers (algebraMap O[X] (asInfinityRing O p m F) X))

end BaseChange

end Katz.ComponentModel
