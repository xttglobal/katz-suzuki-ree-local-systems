/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import Ree.OriginalLocalFourierCubicFactorNativeRingMap
public import Ree.OriginalLocalFourierProductLaurentCubicDeckProjection

/-! The cubic coordinate of the original product is the ring lift W=x²/s,
root→root. Its Scheme map is fixed by reflection; this compares the
constructed product isomorphism with geometry. -/

@[expose] public noncomputable section
namespace Ree
open Polynomial Ladic CategoryTheory Limits AlgebraicGeometry
open scoped LaurentPolynomial
variable {K : Type} [Field K] [CharP K 3]
set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true

def originalPrimeASPhaseCastRing {A : Type} [CommRing A] (f g : A) (h : f = g) :
    PrimeASAlgebra 3 g →+* PrimeASAlgebra 3 f :=
  (RingEquiv.cast (R := PrimeASAlgebra 3) h.symm).toRingHom

theorem originalPrimeASPhaseCastRing_base {A : Type} [CommRing A]
    (f g : A) (h : f = g) (a : A) :
    originalPrimeASPhaseCastRing f g h (algebraMap A _ a) = algebraMap A _ a := by
  cases h
  rfl

theorem originalPrimeASPhaseCastRing_root {A : Type} [CommRing A]
    (f g : A) (h : f = g) :
    originalPrimeASPhaseCastRing f g h (primeASGenerator 3 g) = primeASGenerator 3 f := by
  cases h
  rfl

theorem originalPrimeASPhaseCastRing_spec {A : Type} [CommRing A]
    (f g : A) (h : f = g) :
    (eqToIso (congrArg (primeASCover 3) h)).hom =
      Spec.map (CommRingCat.ofHom (originalPrimeASPhaseCastRing f g h)) := by
  cases h
  change 𝟙 _ = Spec.map (𝟙 _)
  exact (Spec.map_id _).symm

def originalPrimeASBaseChangeRingHom
    {A B : Type} [CommRing A] [CommRing B] [Algebra A B] (f : A) :
    PrimeASAlgebra 3 f →+* PrimeASAlgebra 3 (algebraMap A B f) :=
  (primeASBaseChangeHom 3 (B := B) f).toRingHom

theorem originalPrimeASBaseChangeRingHom_base
    {A B : Type} [CommRing A] [CommRing B] [Algebra A B] (f x : A) :
    originalPrimeASBaseChangeRingHom (B := B) f
        (AdjoinRoot.of (primeASPolynomial 3 f) x) =
      AdjoinRoot.of (primeASPolynomial 3 (algebraMap A B f)) (algebraMap A B x) := by
  exact ((primeASBaseChangeHom 3 (B := B) f).commutes x).trans
    (IsScalarTower.algebraMap_apply A B (PrimeASAlgebra 3 (algebraMap A B f)) x)

theorem originalPrimeASBaseChangeRingHom_root
    {A B : Type} [CommRing A] [CommRing B] [Algebra A B] (f : A) :
    originalPrimeASBaseChangeRingHom (B := B) f (primeASGenerator 3 f) =
      primeASGenerator 3 (algebraMap A B f) :=
  primeASBaseChangeHom_generator 3 (B := B) f

theorem originalLocalFourierCubicFactorNativeScheme_projection (n : ℕ) (s : Kˣ) :
    (originalLocalFourierLaurentCubicBaseChangeIso n s).hom ≫ pullback.fst _ _ =
      Spec.map (CommRingCat.ofHom (originalLocalFourierCubicFactorNativeRingMap n s)) := by
  letI : Algebra (LaurentPolynomial K) (LaurentPolynomial K) :=
    (originalLocalFourierQuadraticLaurentMap s).toAlgebra
  let f := Polynomial.toLaurent (descentPhase n (s : K))
  let t := Polynomial.toLaurent (quadraticLocalCubicPhase n (s : K))
  let g := originalLocalFourierQuadraticLaurentMap s
  let h : t = g f := (originalLocalFourierQuadraticLaurentPhase n s).symm
  let H := originalPrimeASBaseChangeRingHom (B := LaurentPolynomial K) f
  have he : (originalPrimeASPhaseCastRing t (g f) h).comp H =
      originalLocalFourierCubicFactorNativeRingMap n s := by
    apply AdjoinRoot.ringHom_ext
    · apply RingHom.ext
      intro x
      have hx : H (AdjoinRoot.of (primeASPolynomial 3 f) x) =
          AdjoinRoot.of (primeASPolynomial 3 (g f)) (g x) :=
        originalPrimeASBaseChangeRingHom_base (B := LaurentPolynomial K) f x
      change originalPrimeASPhaseCastRing t (g f) h
          (H (AdjoinRoot.of (primeASPolynomial 3 f) x)) =
        originalLocalFourierCubicFactorNativeRingMap n s
          (AdjoinRoot.of (primeASPolynomial 3 f) x)
      exact (congrArg (originalPrimeASPhaseCastRing t (g f) h) hx).trans
        ((originalPrimeASPhaseCastRing_base t (g f) h (g x)).trans
          (originalLocalFourierCubicFactorNativeRingMap_base n s x).symm)
    · change originalPrimeASPhaseCastRing t (g f) h (H (primeASGenerator 3 f)) =
        originalLocalFourierCubicFactorNativeRingMap n s (primeASGenerator 3 f)
      exact (congrArg (originalPrimeASPhaseCastRing t (g f) h)
        (originalPrimeASBaseChangeRingHom_root (B := LaurentPolynomial K) f)).trans
        ((originalPrimeASPhaseCastRing_root t (g f) h).trans
          (originalLocalFourierCubicFactorNativeRingMap_root n s).symm)
  change ((eqToIso (congrArg (primeASCover 3) h)).hom ≫
      (primeASCoverBaseChangeIso 3 (B := LaurentPolynomial K) f).hom) ≫
        pullback.fst _ _ = _
  rw [Category.assoc, primeASCoverBaseChangeIso_fst,
    originalPrimeASPhaseCastRing_spec]
  change Spec.map (CommRingCat.ofHom (originalPrimeASPhaseCastRing t (g f) h)) ≫
    Spec.map (CommRingCat.ofHom H) = _
  rw [← Spec.map_comp]
  exact congrArg (fun a => Spec.map (CommRingCat.ofHom a)) he

theorem originalLocalFourierCubicFactorNativeScheme_reflection (n : ℕ) (s : Kˣ) :
    Spec.map (CommRingCat.ofHom (InfinityChart.originalFourierLaurentCubicReflection n (s : K))) ≫
      Spec.map (CommRingCat.ofHom (originalLocalFourierCubicFactorNativeRingMap n s)) =
    Spec.map (CommRingCat.ofHom (originalLocalFourierCubicFactorNativeRingMap n s)) := by
  rw [← Spec.map_comp]
  exact congrArg (fun a => Spec.map (CommRingCat.ofHom a))
    (originalLocalFourierCubicFactorNativeRingMap_reflection n s)

end Ree
