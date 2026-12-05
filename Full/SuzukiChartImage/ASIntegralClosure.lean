/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Suzuki.WittAlgebra
import Suzuki.ASAlgebraConjugation
import Mathlib.RingTheory.IntegralClosure.IsIntegralClosure.Basic

/-! # Integral closedness is inherited by Artin–Schreier and Witt extensions

Let `ι : S → R` be injective with integrally closed image (every element of
`R` integral over `S` lies in the image). In characteristic two, the induced
map `S[y]/(y² + y − a) → R[y]/(y² + y − ι a)` again has these properties, and
so does the induced map of length-two Artin–Schreier–Witt algebras.

Proof: write `β = p + q y`; with the conjugation `y ↦ y + 1`, the trace
`β + σβ = q` and the norm `β σβ = p² + pq + q² a` are integral over `S`, hence
in the image; then `p` is a root of a monic quadratic over the image. -/
noncomputable section
namespace Suzuki.ChartImage
open Polynomial Suzuki
set_option autoImplicit false
set_option linter.unusedSectionVars false

/-- `ι` is injective and every element of the target integral over the
source lies in the image. -/
def IntegrallyClosedImage {S R : Type*} [CommRing S] [CommRing R] (ι : S →+* R) : Prop :=
  Function.Injective ι ∧ ∀ r : R, ι.IsIntegralElem r → r ∈ ι.range

section AS
variable {A : Type*} [CommRing A] [Nontrivial A]

theorem as_decompose (b : A) (α : ASAlgebra b) :
    ∃ p q : A, α = AdjoinRoot.of _ p + AdjoinRoot.of _ q * asGenerator b := by
  induction α using AdjoinRoot.induction_on with
  | ih f =>
    let g := asPolynomial b
    have hg : g.Monic := asPolynomial_monic b
    have hg1 : g ≠ 1 := by
      intro h
      have := asPolynomial_natDegree b
      rw [show asPolynomial b = g from rfl, h, natDegree_one] at this
      exact absurd this (by norm_num)
    have hdeg : (f %ₘ g).natDegree ≤ 1 := by
      have := natDegree_modByMonic_lt f hg hg1
      rw [show g.natDegree = 2 from asPolynomial_natDegree b] at this
      omega
    refine ⟨(f %ₘ g).coeff 0, (f %ₘ g).coeff 1, ?_⟩
    have hmk : AdjoinRoot.mk g f = AdjoinRoot.mk g (f %ₘ g) := by
      conv_lhs => rw [← modByMonic_add_div f g]
      rw [map_add, map_mul, AdjoinRoot.mk_self, zero_mul, add_zero]
    have hr : AdjoinRoot.mk g (f %ₘ g) = AdjoinRoot.mk g
        (C ((f %ₘ g).coeff 1) * X + C ((f %ₘ g).coeff 0)) :=
      congrArg (AdjoinRoot.mk g) (eq_X_add_C_of_natDegree_le_one hdeg)
    rw [hmk, hr]
    simp only [map_add, map_mul, AdjoinRoot.mk_C, AdjoinRoot.mk_X]
    rw [add_comm]
    rfl

theorem as_indep (b : A) (p q : A)
    (h : AdjoinRoot.of (asPolynomial b) p + AdjoinRoot.of _ q * asGenerator b = 0) :
    p = 0 ∧ q = 0 := by
  have h' : AdjoinRoot.mk (asPolynomial b) (C q * X + C p) = 0 := by
    rw [map_add, map_mul, AdjoinRoot.mk_C, AdjoinRoot.mk_C, AdjoinRoot.mk_X, add_comm]
    exact h
  rw [AdjoinRoot.mk_eq_zero] at h'
  have hz : C q * X + C p = 0 := by
    by_contra hne
    apply (asPolynomial_monic b).not_dvd_of_natDegree_lt hne _ h'
    rw [asPolynomial_natDegree]
    calc (C q * X + C p).natDegree ≤ 1 := natDegree_linear_le
      _ < 2 := by norm_num
  have h0 := congrArg (fun r => r.coeff 0) hz
  have h1 := congrArg (fun r => r.coeff 1) hz
  simp at h0 h1
  exact ⟨h0, h1⟩

end AS

section Map
variable {S R : Type*} [CommRing S] [CommRing R] [Nontrivial S] [Nontrivial R]

/-- The Artin–Schreier algebra map over `ι`, with the target parameter given up
to a propositional equality. -/
def asMap (ι : S →+* R) (a : S) (b : R) (h : ι a = b) : ASAlgebra a →+* ASAlgebra b :=
  AdjoinRoot.lift ((AdjoinRoot.of (asPolynomial b)).comp ι) (asGenerator b) (by
    rw [asPolynomial_eval₂]
    have := asGenerator_equation b
    rw [RingHom.comp_apply, h]
    change asGenerator b ^ 2 + asGenerator b - algebraMap R (ASAlgebra b) b = 0
    rw [this, sub_self])

theorem asMap_of (ι : S →+* R) (a : S) (b : R) (h : ι a = b) (s : S) :
    asMap ι a b h (AdjoinRoot.of _ s) = AdjoinRoot.of _ (ι s) := by
  simp [asMap]

theorem asMap_generator (ι : S →+* R) (a : S) (b : R) (h : ι a = b) :
    asMap ι a b h (asGenerator a) = asGenerator b := by
  simp [asMap, asGenerator]

theorem asMap_comp_of (ι : S →+* R) (a : S) (b : R) (h : ι a = b) :
    (asMap ι a b h).comp (AdjoinRoot.of _) = (AdjoinRoot.of _).comp ι :=
  RingHom.ext (asMap_of ι a b h)

theorem asMap_decomposed (ι : S →+* R) (a : S) (b : R) (h : ι a = b) (p q : S) :
    asMap ι a b h (AdjoinRoot.of _ p + AdjoinRoot.of _ q * asGenerator a) =
      AdjoinRoot.of _ (ι p) + AdjoinRoot.of _ (ι q) * asGenerator b := by
  rw [map_add, map_mul, asMap_of, asMap_of, asMap_generator]

variable [CharP R 2]

theorem asMap_integrallyClosed (ι : S →+* R) (a : S) (b : R) (h : ι a = b)
    (hι : IntegrallyClosedImage ι) : IntegrallyClosedImage (asMap ι a b h) := by
  let of₀ := AdjoinRoot.of (asPolynomial a)
  let of₁ := AdjoinRoot.of (asPolynomial b)
  let φ := asMap ι a b h
  refine ⟨?_, ?_⟩
  · rw [injective_iff_map_eq_zero]
    intro α hα
    obtain ⟨p, q, rfl⟩ := as_decompose a α
    rw [asMap_decomposed] at hα
    obtain ⟨hp, hq⟩ := as_indep b _ _ hα
    rw [show p = 0 from hι.1 (hp.trans (map_zero ι).symm),
      show q = 0 from hι.1 (hq.trans (map_zero ι).symm)]
    simp
  · intro β hβ
    -- integrality over `S` through `of₁ ∘ ι = φ ∘ of₀`
    let ψ : S →+* ASAlgebra b := of₁.comp ι
    have hψφ : φ.comp of₀ = ψ := asMap_comp_of ι a b h
    have hβS : ψ.IsIntegralElem β := by
      letI : Algebra (ASAlgebra a) (ASAlgebra b) := φ.toAlgebra
      letI : Algebra S (ASAlgebra b) := ψ.toAlgebra
      haveI : IsScalarTower S (ASAlgebra a) (ASAlgebra b) :=
        IsScalarTower.of_algebraMap_eq (fun s => (RingHom.congr_fun hψφ s).symm)
      exact isIntegral_trans (R := S) (A := ASAlgebra a) β hβ
    let σ := asConjugation b
    have hσψ : (σ.toRingEquiv.toRingHom).comp ψ = ψ := by
      apply RingHom.ext
      intro s
      exact σ.commutes (ι s)
    have hσβ : ψ.IsIntegralElem (σ β) := by
      have := hβS.map σ.toRingEquiv.toRingHom
      rwa [hσψ] at this
    obtain ⟨p, q, rfl⟩ := as_decompose b β
    have hy : σ (asGenerator b) = asGenerator b + 1 := asConjugation_generator b
    have hσ : σ (of₁ p + of₁ q * asGenerator b) = of₁ p + of₁ q * (asGenerator b + 1) := by
      have hc : ∀ r : R, σ (of₁ r) = of₁ r := fun r => σ.commutes r
      rw [map_add, map_mul, hy, hc, hc]
    have heq := asGenerator_equation b
    have two : (2 : ASAlgebra b) = 0 := CharTwo.two_eq_zero
    have trace : of₁ p + of₁ q * asGenerator b + σ (of₁ p + of₁ q * asGenerator b) = of₁ q := by
      rw [hσ]
      linear_combination (of₁ p + of₁ q * asGenerator b) * two
    have norm : (of₁ p + of₁ q * asGenerator b) * σ (of₁ p + of₁ q * asGenerator b) =
        of₁ (p ^ 2 + p * q + q ^ 2 * b) := by
      rw [hσ]
      simp only [of₁, map_add, map_mul, map_pow]
      change _ = _ + _ + _ * algebraMap R (ASAlgebra b) b
      rw [← heq]
      linear_combination (AdjoinRoot.of (asPolynomial b) p * AdjoinRoot.of (asPolynomial b) q *
        asGenerator b) * two
    have hinj₁ : Function.Injective of₁ := asAlgebra_base_injective b
    -- `q` lies in the image
    have hq : ι.IsIntegralElem q := by
      have h1 : ψ.IsIntegralElem (of₁ q) := by
        rw [← trace]
        exact RingHom.IsIntegralElem.add ψ hβS hσβ
      exact RingHom.IsIntegralElem.of_map (f := ι) (g := of₁) hinj₁ h1
    obtain ⟨q₀, hq₀⟩ := hι.2 q hq
    have hn : ι.IsIntegralElem (p ^ 2 + p * q + q ^ 2 * b) := by
      have h1 : ψ.IsIntegralElem (of₁ (p ^ 2 + p * q + q ^ 2 * b)) := by
        rw [← norm]
        exact RingHom.IsIntegralElem.mul ψ hβS hσβ
      exact RingHom.IsIntegralElem.of_map (f := ι) (g := of₁) hinj₁ h1
    obtain ⟨n₀, hn₀⟩ := hι.2 _ hn
    -- `p` is a root of `X² + q₀ X − (n₀ − q₀² a)`
    have hp : ι.IsIntegralElem p := by
      refine ⟨X ^ 2 + (C q₀ * X - C (n₀ - q₀ ^ 2 * a)), ?_, ?_⟩
      · apply monic_X_pow_add
        exact (degree_sub_le _ _).trans_lt (max_lt ((degree_C_mul_X_le q₀).trans_lt (by norm_num))
          (degree_C_le.trans_lt (by norm_num)))
      · simp only [eval₂_sub, eval₂_add, eval₂_pow, eval₂_X, eval₂_mul, eval₂_C, map_sub,
          map_mul, map_pow, hq₀, hn₀, h]
        ring
    obtain ⟨p₀, hp₀⟩ := hι.2 p hp
    refine ⟨of₀ p₀ + of₀ q₀ * asGenerator a, ?_⟩
    rw [asMap_decomposed, hp₀, hq₀]

end Map

section Witt
variable {S R : Type*} [CommRing S] [CommRing R] [Nontrivial S] [Nontrivial R] [CharP R 2]

/-- The map of length-two Artin–Schreier–Witt algebras over `ι`. -/
def wittMap (ι : S →+* R) (f : W₂ S) : WittAlgebra f →+* WittAlgebra (W₂.map ι f) :=
  asMap (asMap ι (f.coeff 0) ((W₂.map ι f).coeff 0) rfl) (wittSecondParameter f)
    (wittSecondParameter (W₂.map ι f)) (by
      simp only [wittSecondParameter, map_sub, map_pow, AdjoinRoot.algebraMap_eq, asMap_of,
        asMap_generator]
      rfl)

theorem wittMap_integrallyClosed (ι : S →+* R) (f : W₂ S) (hι : IntegrallyClosedImage ι) :
    IntegrallyClosedImage (wittMap ι f) := by
  haveI : CharP (ASAlgebra ((W₂.map ι f).coeff 0)) 2 := asAlgebra_charP _
  exact asMap_integrallyClosed _ _ _ _ (asMap_integrallyClosed _ _ _ _ hι)

theorem wittMap_of_of (ι : S →+* R) (f : W₂ S) (s : S) :
    wittMap ι f (AdjoinRoot.of _ (AdjoinRoot.of _ s)) = AdjoinRoot.of _ (AdjoinRoot.of _ (ι s)) := by
  simp only [wittMap, asMap_of]

theorem wittMap_generatorZero (ι : S →+* R) (f : W₂ S) :
    wittMap ι f (wittGeneratorZero f) = wittGeneratorZero (W₂.map ι f) := by
  change wittMap ι f (AdjoinRoot.of _ (asGenerator (f.coeff 0))) =
    AdjoinRoot.of _ (asGenerator ((W₂.map ι f).coeff 0))
  unfold wittMap
  rw [asMap_of, asMap_generator]

theorem wittMap_generatorOne (ι : S →+* R) (f : W₂ S) :
    wittMap ι f (wittGeneratorOne f) = wittGeneratorOne (W₂.map ι f) := by
  simp only [wittMap, wittGeneratorOne, asMap_generator]

end Witt

end Suzuki.ChartImage
