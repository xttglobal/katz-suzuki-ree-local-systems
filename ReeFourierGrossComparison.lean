/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import ReeFourierGrossBoundary
import Mathlib.RingTheory.Localization.InvSubmonoid

/-! Apply relative proper base change to the initial Ree tensor and the
local curve. All transport takes place on the geometric stalk. A
semilinear lift is used by its commuting scheme diagram. -/

noncomputable section
namespace Ree.FourierGrossStalk
open Polynomial CategoryTheory CategoryTheory.Limits AlgebraicGeometry Ladic
open Katz.GaussChartSpecialization Ree.InfinityChart Ree.LaurentTower
set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true
set_option maxHeartbeats 450000

variable {F K : Type} [Field F] [CharP F 3] [Field K] [CharP K 3] [Algebra F K]

private abbrev A := LaurentPolynomial F
private abbrev V₀ (n : ℕ) (s : Kˣ) := (originalLocalFourierProductCover n s).left
private abbrev V (n : ℕ) (s : Kˣ) := Spec (.of (OriginalLocalFourierProductAlgebra n (s : K)))
private abbrev j (n : ℕ) (s : Kˣ) := originalGeometryFibreOpen n (s : K) s.ne_zero
private abbrev p (n : ℕ) (s : Kˣ) := gluedStructure n (s : K) s.ne_zero
private abbrev qDeck (n : ℕ) (s : Kˣ) := originalGeometryFibreQuadraticDeck n (s : K) s.ne_zero
private abbrev cDeck (n : ℕ) (s : Kˣ) := originalGeometryFibreCubicDeck n (s : K) s.ne_zero 1

/-- The geometric stalk of the descended relative Fourier sheaf at the
evaluation (u=s^{q(q-1)}). -/
abbrev originalStalk (n ℓ : ℕ) [Fact ℓ.Prime] (s : Kˣ) :=
  (Suzuki.pointSections (primeCoefficientField 3 ℓ) (descendedPoint (F := F) n s)).obj
    (descendedFourierCoefficientCohomologySheaf F ℓ n 1)

abbrev originalCharacter (n ℓ : ℕ) [Fact ℓ.Prime] (s : Kˣ) :=
  originalGeometryCharacter n (s : K) s.ne_zero (primeCoefficientField 3 ℓ)
    (↑((originalFourierProductCharacter ℓ) cubic)⁻¹ : primeCoefficientField 3 ℓ)

theorem rawStalk_fillingEquivariant (n ℓ : ℕ) [Fact ℓ.Prime] [NeZero (ℓ : K)]
    [IsAlgClosed K] (s : Kˣ)
    (compare : RelativeProductCompactBaseChange ℓ (primeCoefficientField 3 ℓ)) :
    let E := primeCoefficientField 3 ℓ
    let b := descendedPoint (F := F) n s
    let C := relativeCharacter E (multiplicativeLineInclusion (A (F := F)))
      (descendedProjection (F := F)) (affineLineCompactification (A (F := F)))
      (descendedProductDeck (F := F) n) (originalFourierProductCharacter ℓ)
    ∃ iso : (Suzuki.pointSections E b).obj C ≃ₗ[E] originalCharacter n ℓ s,
      ∀ (σ : Spec (.of K) ≅ Spec (.of K)) (hb : σ.hom ≫ b = b)
        (a₀ : V₀ n s ≅ V₀ n s) (a : CompactPairAut (j n s)),
        a₀.hom ≫ fillingOpen n s = fillingOpen n s ≫ a.affine.hom →
        a₀.hom ≫ localProductToTotal (F := F) n s = localProductToTotal (F := F) n s →
        a.proper.hom ≫ p n s = p n s ≫ σ.hom →
        ∀ x, (iso (((Suzuki.pointSectionsAction E b σ.hom hb).app C) x) : CompactHOne E (j n s)) =
          compactHOneAction E a (iso x : CompactHOne E (j n s)) := by
  let E := primeCoefficientField 3 ℓ
  let b := descendedPoint (F := F) n s
  let χ := originalFourierProductCharacter ℓ
  have hχ : (↑(χ sign) : E) = -1 := by
    simp [χ, originalFourierProductCharacter, sign, quadraticSignCharacter_neg_one]
  have hcart := localProductSquare (F := F) n s
  rw [← fillingOpen_structure n s] at hcart
  let U := descendedProductCover (F := F) n
  let i := fillingOpen n s
  let toTotal := localProductToTotal (F := F) n s
  have hD (d : OriginalFourierCoverGroup) :
      (fillingDeck n s d).hom ≫ toTotal = toTotal ≫ (descendedProductDeck (F := F) n d).inv.left :=
    ((congrArg (· ≫ toTotal) (fillingDeck_hom n s d)).trans
      (localProductToTotal_deck (F := F) n s d))
  letI : NeZero (ℓ : F) := ⟨fun h => (NeZero.ne (ℓ : K)) <| by
    rw [← map_natCast (algebraMap F K), h, map_zero]⟩
  letI : IsScalarTower F F[X] (LaurentPolynomial F) := IsScalarTower.of_algebraMap_eq fun x => by
    change LaurentPolynomial.C x = Polynomial.toLaurent (Polynomial.C x)
    exact (Polynomial.toLaurent_C x).symm
  letI : Algebra.FiniteType F (LaurentPolynomial F) :=
    Algebra.FiniteType.trans (inferInstance : Algebra.FiniteType F F[X])
      (IsLocalization.finiteType_of_monoid_fg (Submonoid.powers (X : F[X])) (LaurentPolynomial F))
  have hc := @compare.compare K F (LaurentPolynomial F) _ _ _ _ _ _ _ _ _ _
    (multiplicativeLineInclusion (A (F := F))) _
    (descendedProjection (F := F)) (affineLineCompactification (A (F := F)))
    U (descendedProductCover_finite n) (descendedProductCover_etale n)
    (descendedProductDeck (F := F) n) χ hχ b
    _ _ _ (Spec (.of (ProperAffineZeroAlgebra n (s : K)))) toTotal i (fillingOpen_isOpen n s)
    (j n s) (originalGeometryFibreOpen_isOpen n (s : K) s.ne_zero)
    (p n s) (gluedStructure_proper n (s : K) s.ne_zero) hcart
  have hc' := @hc (zeroBoundary n s) (zeroBoundary_closed n s)
    (zeroBoundary_finite n s) (zeroBoundary_range n s)
  exact hc' (fillingDeck n s sign) (fillingDeck n s cubic)
    (qDeck n s) (cDeck n s) (fillingOpen_sign n s) (fillingOpen_cubic n s)
    (hD sign) (hD cubic) (fillingDeck_overPoint n s sign)
    (fillingDeck_overPoint n s cubic) (zeroBoundary_fixed n s)

end Ree.FourierGrossStalk
