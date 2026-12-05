/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import SuzukiGrossMonodromyScaling
import Mathlib.Algebra.CharP.Frobenius
import Mathlib.Algebra.CharP.Reduced

/-! The map from the normalized Gross torus to the descended parameter
torus is a universal homeomorphism. Its ring map factors an absolute
Frobenius power in both orders with an explicit reverse ring map. -/
noncomputable section
namespace Suzuki.GrossMonodromy
open AlgebraicGeometry CategoryTheory Ladic Polynomial
set_option autoImplicit false

variable {k : Type} [Field k]
local notation "R" => LaurentPolynomial k
local notation "C₀" => (LaurentPolynomial.C : k →+* R)
local notation "T₀" => (LaurentPolynomial.T 1 : R)

private theorem laurent_ext {A : Type} [CommRing A] (f g : R →+* A)
    (hc : ∀ a : k, f (C₀ a) = g (C₀ a)) (ht : f T₀ = g T₀) : f = g := by
  apply IsLocalization.ringHom_ext (Submonoid.powers (X : k[X]))
  apply Polynomial.ringHom_ext
  · simpa only [RingHom.comp_apply, LaurentPolynomial.algebraMap_eq_toLaurent, Polynomial.toLaurent_C] using hc
  · simpa only [RingHom.comp_apply, LaurentPolynomial.algebraMap_eq_toLaurent, Polynomial.toLaurent_X] using ht

private theorem scale_C (κ : kˣ) (a : k) : laurentScaleRingHom κ (C₀ a) = C₀ a :=
  LaurentPolynomial.eval₂_C _ _ _

private theorem scale_T (κ : kˣ) : laurentScaleRingHom κ T₀ = C₀ κ * T₀ := by
  simp [laurentScaleRingHom, laurentPowerVariableUnit]

private theorem scale_inverse (κ : kˣ) :
    (laurentScaleRingHom κ).comp (laurentScaleRingHom κ⁻¹) = RingHom.id R := by
  apply laurent_ext
  · intro a
    simp only [RingHom.comp_apply, scale_C, RingHom.id_apply]
  · change laurentScaleRingHom κ (laurentScaleRingHom κ⁻¹ T₀) = T₀
    rw [scale_T, map_mul, scale_C, scale_T, ← mul_assoc, ← map_mul, Units.inv_mul, map_one, one_mul]

variable [CharP k 2]

local instance laurentCharTwo : CharP (LaurentPolynomial k) 2 :=
  charP_of_injective_ringHom (LaurentPolynomial.C : k →+* LaurentPolynomial k).injective 2

def coefficientFrobenius (n : ℕ) : R →+* R :=
  LaurentPolynomial.eval₂ ((LaurentPolynomial.C : k →+* R).comp (iterateFrobenius k 2 n)) (laurentPowerVariableUnit k)

private theorem coeffFrob_C (n : ℕ) (a : k) :
    coefficientFrobenius n (C₀ a) = C₀ (a ^ h n) := by
  simp [coefficientFrobenius, iterateFrobenius_def, h]

private theorem coeffFrob_T (n : ℕ) : coefficientFrobenius (k := k) n T₀ = T₀ := by
  simp [coefficientFrobenius, laurentPowerVariableUnit]

theorem laurentFrobeniusFactors (n : ℕ) (κ : kˣ) :
    let φ := (laurentScaleRingHom κ⁻¹).comp (laurentPowerRingHom k (h n))
    let ψ := (coefficientFrobenius (k := k) n).comp (laurentScaleRingHom κ)
    φ.comp ψ = iterateFrobenius R 2 n ∧ ψ.comp φ = iterateFrobenius R 2 n := by
  let p := laurentPowerRingHom k (h n)
  let c := coefficientFrobenius (k := k) n
  let f := iterateFrobenius R 2 n
  have pc : p.comp c = f := by
    apply laurent_ext
    · intro a
      simp [p, c, f, coeffFrob_C, laurentPowerRingHom, iterateFrobenius_def, h, map_pow]
    · simp [p, c, f, coeffFrob_T, laurentPowerRingHom_variable, iterateFrobenius_def, h]
  have cp : c.comp p = f := by
    apply laurent_ext
    · intro a
      simp [p, c, f, coeffFrob_C, laurentPowerRingHom, iterateFrobenius_def, h, map_pow]
    · change coefficientFrobenius n (laurentPowerRingHom k (h n) T₀) = T₀ ^ h n
      rw [laurentPowerRingHom_variable, map_pow, coeffFrob_T]
  constructor
  · apply RingHom.ext
    intro a
    change laurentScaleRingHom κ⁻¹ ((p.comp c) (laurentScaleRingHom κ a)) = f a
    rw [pc]
    simp only [f, iterateFrobenius_def, map_pow]
    have eq := RingHom.congr_fun (scale_inverse κ⁻¹) a
    simpa only [RingHom.comp_apply, inv_inv, RingHom.id_apply] using
      congrArg (fun x : R => x ^ (2 ^ n)) eq
  · apply RingHom.ext
    intro a
    change c (((laurentScaleRingHom κ).comp (laurentScaleRingHom κ⁻¹)) (p a)) = f a
    rw [scale_inverse]
    exact RingHom.congr_fun cp a

/-- Topological invariance of the étale site applied to an integral,
surjective radicial affine morphism. The two Frobenius factorizations
imply those hypotheses, since the kernel is nil and every element
of the target has a power of characteristic exponent in the image.
Stacks, Prop. 58.8.4 (Tag 0BQN), with Tag 04DZ for the universal-homeomorphism criterion. -/
def FrobeniusFactorEtaleInvariance : Prop :=
  ∀ {A B : Type} [CommRing A] [CommRing B] (p : ℕ) [Fact p.Prime] [CharP A p] [CharP B p]
    (n : ℕ) (f : A →+* B) (g : B →+* A),
    f.comp g = iterateFrobenius B p n → g.comp f = iterateFrobenius A p n →
    ∀ {Ω : Type} [Field Ω] [IsAlgClosed Ω] (x : Spec (.of Ω) ⟶ Spec (.of B)),
      Function.Bijective (finiteEtaleBaseChangeFundamentalGroupMap (Spec.map (CommRingCat.ofHom f)) x)

theorem grossToDescendedFundamentalGroup_surjective {Ω : Type} [Field Ω] [IsAlgClosed Ω]
    [Algebra (LaurentSeries GeometricConstants) Ω] (n : ℕ) (κ : GeometricConstantsˣ)
    (invariance : FrobeniusFactorEtaleInvariance) :
    Function.Surjective (grossToDescendedFundamentalGroup (Ω := Ω) n κ) := by
  have eq : grossToDescendedSchemeMap n κ = Spec.map (CommRingCat.ofHom
      ((laurentScaleRingHom κ⁻¹).comp (laurentPowerRingHom GeometricConstants (h n)))) :=
    (Spec.map_comp _ _).symm
  unfold grossToDescendedFundamentalGroup
  rw [eq]
  obtain ⟨forward, backward⟩ := laurentFrobeniusFactors n κ
  exact (invariance 2 n _ _ forward backward _).surjective

end Suzuki.GrossMonodromy
