/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import ReeRationalStalkTrace
import ReeDefiningFieldCoefficientTrace
import ReePrymInfinity

/-! Katz's polynomial Fourier theorem in its ordinary generality, and
specialization to the Ree sheaf. The published inputs are quantified
over all polynomials of degree at least two prime to three and all
irreducible representations of the stated Ree degree.

Katz, *G₂ and some exceptional Witt vector identities*, §3;
Laumon, *Transformation de Fourier, constantes d'équations
fonctionnelles et conjecture de Weil*, 2.4.3; Ward, *On Ree's
series of simple groups*, character table. -/
noncomputable section
namespace Katz.PolynomialFourier
open CategoryTheory AlgebraicGeometry Ladic Polynomial
set_option backward.isDefEq.respectTransparency false
variable {k : Type} [Field k] [CharP k 3] (ℓ : ℕ) [Fact ℓ.Prime]
local notation "T" => primeCoefficientField 3 ℓ

def twistedPolynomialSheaf (f : k[X]) :
    SheafOfModules.{1} (largeCoefficientRing (Spec (.of k[X])) T) :=
  let phase := f.map (C : k →+* k[X]) + C (X : k[X]) * X
  let cubic := primeASLadicSheaf 3 ℓ (Polynomial.toLaurent phase)
  let product := coefficientTensor (Ree.quadraticInputSheaf k[X] ℓ) cubic
  (affineLineCoefficientCohomologyFunctor k[X] T 1).obj
    ((largeCoefficientOpenExtension T (Ree.multiplicativeLineInclusion k[X])).obj product)

def rationalPoint {Ω : Type} [Field Ω] [Algebra k Ω] (t : k) :=
  Spec.map (CommRingCat.ofHom (algebraMap k Ω)) ≫ Spec.map (CommRingCat.ofHom (evalRingHom t))

theorem point_fixed {Ω : Type} [Field Ω] [IsAlgClosed Ω] [Algebra k Ω]
    (σ : Ω ≃ₐ[k] Ω) (t : k) :
    (krullFieldSpecIso σ).inv ≫ rationalPoint (Ω := Ω) t = rationalPoint (Ω := Ω) t := by
  rw [rationalPoint, ← Category.assoc, ((krullFieldSpecIso σ).inv_comp_eq).mpr (krullFieldSpecIso_base σ).symm]

def polynomialStalkTrace {Ω : Type} [Field Ω] [IsAlgClosed Ω] [Algebra k Ω]
    (σ : Ω ≃ₐ[k] Ω) (x : Spec (.of Ω) ⟶ Spec (.of k[X]))
    (hx : (krullFieldSpecIso σ).inv ≫ x = x) (A : SheafOfModules (largeCoefficientRing (Spec (.of k[X])) T)) : T :=
  LinearMap.trace T _ (((Suzuki.pointSectionsAction T x
    (krullFieldSpecIso σ).inv hx).app A).hom)

/-- Katz–Rojas-León–Tiep, Rigid Local Systems with Monodromy Group
the Conway Group Co₃, §1, p. 2. The polynomial Fourier rank and trace theorem, in characteristic
three, with the Kummer zero value and the cubic character convention of
the two finite torsors. Passing to the continuous coefficient sheaf
uses the usual constructible adic comparison. -/
def PolynomialFourierRankTrace : Prop :=
  ∀ {k Ω : Type} [Field k] [CharP k 3] [Fintype k] [DecidableEq k]
    [Algebra (ZMod 3) k] [Field Ω] [IsAlgClosed Ω] [Algebra k Ω] [Algebra.IsAlgebraic k Ω]
    (ℓ : ℕ) [Fact ℓ.Prime], ℓ ≠ 3 → ∀ (f : k[X]), 3 ≤ f.natDegree → ¬3 ∣ f.natDegree →
    IsLisseOfRank (twistedPolynomialSheaf ℓ f) f.natDegree ∧
    ∀ (σ : Ω ≃ₐ[k] Ω), (∀ z : Ω, σ z = z^(Fintype.card k)) → ∀ (t : k)
      (x : Spec (.of Ω) ⟶ Spec (.of k[X])) (_ : x = rationalPoint t)
      (hx : (krullFieldSpecIso σ).inv ≫ x = x)
      (A : SheafOfModules (largeCoefficientRing (Spec (.of k[X])) (primeCoefficientField 3 ℓ))),
      A = twistedPolynomialSheaf ℓ f → polynomialStalkTrace ℓ σ x hx A =
        -∑ x : k, ((quadraticChar k x : ℤ) : primeCoefficientField 3 ℓ) *
          Ree.RationalEquationField.definingAdditiveValue ℓ (Algebra.trace (ZMod 3) k (f.eval x + t*x))

end Katz.PolynomialFourier

namespace Ree.RationalEquationField
open CategoryTheory AlgebraicGeometry Ladic Polynomial Katz.PolynomialFourier DefiningField
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 140000
set_option synthInstance.maxHeartbeats 3500
set_option Elab.async false
variable {n : ℕ} (ℓ : ℕ) [Fact ℓ.Prime]
local notation "K₀" => FieldOf n
local notation "Ω₀" => LaurentTower.Constants n
local instance (m : ℕ) : Fintype (FieldOf m) := Fintype.ofFinite _
local instance (m : ℕ) : DecidableEq (FieldOf m) := Classical.decEq _
local notation "T" => primeCoefficientField 3 ℓ

theorem quadraticFourier_original (m : ℕ) {K : Type} [Field K] [CharP K 3] :
    twistedPolynomialSheaf ℓ (katzPoly (k := K) m) = fourierCoefficientSheaf (K := K) ℓ m := by
  have h : (katzPoly (k := K) m).map (C : K →+* K[X]) + C (X : K[X]) * X =
      fourierPhase (K := K) m := by simp [fourierPhase, katzPoly, phasePoly]
  unfold twistedPolynomialSheaf
  rw [h]
  rfl

private theorem originalCoefficientSum (t : K₀) :
    (∑ x : K₀, ((quadraticChar K₀ x : ℤ) : T) *
      definingAdditiveValue ℓ (Algebra.trace (ZMod 3) K₀ ((katzPoly n).eval x + t*x))) =
        definingCoefficientSum ℓ n t := rfl

private theorem originalSheaf : fourierCoefficientSheaf (K := K₀) ℓ n =
    reeDefiningFieldFourierSheaf (n := n) ℓ := rfl

theorem katzPolynomialFourier_rank_trace (classicalFourier : PolynomialFourierRankTrace)
    (hℓ : ℓ ≠ 3) :
    IsLisseOfRank (reeDefiningFieldFourierSheaf (n := n) ℓ) (D n) ∧
    ∀ t : K₀, LinearMap.trace T _ (rationalFourierStalkOperator ℓ t) = -definingCoefficientSum ℓ n t := by
  let f := katzPoly (k := K₀) n
  have degree : f.natDegree = D n := by
    simpa only [prymPhase, C_0, zero_mul, add_zero, f] using prymPhase_degree n (0:K₀)
  have big : 3 ≤ D n := by
    rw [D_sub_one]
    have h := q_gt_one n
    exact Nat.succ_le_succ (Nat.mul_le_mul h (show 1 ≤ q n - 1 by omega))
  have prime : ¬3 ∣ D n := by rw [Nat.dvd_iff_mod_eq_zero]; have := D_mod_three n; omega
  obtain ⟨rank,tr⟩ := classicalFourier (k := K₀) (Ω := Ω₀) ℓ hℓ f
    (by simpa only [degree] using big) (by simpa only [degree] using prime)
  have eq := quadraticFourier_original ℓ n (K := K₀)
  have fr (z : Ω₀) : definingKrullFrobenius n z = z^Fintype.card K₀ := by
    change z^(q n) = _
    rw [← Nat.card_eq_fintype_card, reeField_card]
  constructor
  · rw [degree] at rank
    exact (congrArg (fun A => IsLisseOfRank A (D n)) (eq.trans (originalSheaf ℓ))).mp rank
  · intro t
    have nativeTrace := tr (definingKrullFrobenius n) fr t
      (rationalFourierPoint t) rfl (rationalFourierPoint_fixed t)
      (reeDefiningFieldFourierSheaf (n := n) ℓ) (eq.trans (originalSheaf ℓ)).symm
    exact nativeTrace.trans (congrArg Neg.neg (originalCoefficientSum ℓ t))

/-- Ward's table, over any algebraically closed characteristic-zero
field, stated for every irreducible representation of the degree.
Ward, Trans. Amer. Math. Soc. 121 (1966), pp. 87–88; Kemper, Lübeck and
Magaard, Comm. Algebra 29 (2001), 407–413, identify `ReeMatrixGroup`
with ²G₂(q). -/
def WardDegreeDCharacterTable : Prop :=
  ∀ (m : ℕ), 1 ≤ m → ∀ (E : Type) [Field E] [IsAlgClosed E] [CharZero E]
    (r : Suzuki.MonodromyRep (ReeMatrixGroup m) E (D m)),
    Suzuki.IsIrreducibleMatrixRep r → ∀ g : ReeMatrixGroup m,
      ∃ z ∈ wardValues m, LinearMap.trace E (Fin (D m) → E) (matrixRepresentation r g) = (z : E)

theorem ward_matrixDegreeD {m : ℕ} (hm : 1 ≤ m) (ward : WardDegreeDCharacterTable)
    (E : Type) [Field E] [IsAlgClosed E] [CharZero E] [Fintype (ReeField m)] :
    ∀ g : ReeMatrixGroup m, ∃ z ∈ wardValues m, LinearMap.trace E (Fin (D m) → E)
      (matrixRepresentation (matrixDegreeDRep (E := E) m) g) = (z : E) :=
  ward m hm E (matrixDegreeDRep m) (matrixDegreeDRep_isIrreducible m hm)

end Ree.RationalEquationField
