/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import ReeFourierGrossAffineApplication
import ReeTamePowerFilling

/-! Standard pointed finite-cover facts on the power cover and on the
affine parameter line after its relative Frobenius. -/

noncomputable section
namespace Katz
open CategoryTheory AlgebraicGeometry Ladic Ree Polynomial
set_option autoImplicit false
set_option linter.unusedVariables false

def PointedPowerCoverSubgroup : Prop :=
  ∀ {k Ω : Type} [Field k] [IsAlgClosed k] [Field Ω] [IsAlgClosed Ω]
    {U : Scheme} (c : U ≅ multiplicativeParameter k)
    (m : ℕ) (positive : 0 < m) (primeToChar : (m : k) ≠ 0)
    (x : Spec (.of Ω) ⟶ multiplicativeParameter k) (y : Spec (.of Ω) ⟶ U)
    (hx : x ≫ (laurentPowerSchemeMap k m ≫ c.inv) = y),
    ∃ deck : FiniteEtaleFundamentalGroup y →* rootsOfUnity m k,
      Function.Injective (pointedPullback (laurentPowerSchemeMap k m ≫ c.inv) x y hx) ∧
      (pointedPullback (laurentPowerSchemeMap k m ≫ c.inv) x y hx).range = deck.ker

/-- The relative Frobenius of the affine line is a universal
homeomorphism, with the same geometric étale category. -/
def AffinePowerFundamentalInvariance : Prop :=
  ∀ {k Ω : Type} [Field k] [Field Ω] [IsAlgClosed Ω]
    (p d : ℕ) [Fact p.Prime] [CharP k p] (x : Spec (.of Ω) ⟶ affineParameter k),
      Function.Bijective (finiteEtaleBaseChangeFundamentalGroupMap
        (Spec.map (CommRingCat.ofHom (Polynomial.eval₂RingHom (Polynomial.C : k →+* k[X]) (X ^ (p ^ d))))) x)

/-- Every connected finite étale cover of the affine line remains
connected over the dense multiplicative open. -/
def AffineOpenFundamentalSurjectivity : Prop :=
  ∀ {k Ω : Type} [Field k] [Field Ω] [IsAlgClosed Ω]
    (x : Spec (.of Ω) ⟶ multiplicativeParameter k),
    Function.Surjective (finiteEtaleBaseChangeFundamentalGroupMap (multiplicativeLineInclusion k) x)

end Katz

namespace Ree.RationalEquationField
open CategoryTheory AlgebraicGeometry Ladic Katz
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

variable {n : ℕ} (hn : 1 ≤ n)
variable (x : Spec (.of (reeGenericClosure n)) ⟶ actualGm n)
variable (hx : x ≫ reeMarkedKummerToFree hn = reeFreeGroupPoint n)

theorem reeMarkedKummer_subgroup (std : PointedPowerCoverSubgroup) :
    ∃ deck : reeFreeGeometricFundamentalGroup n →* reeKummerRoots n,
      Function.Injective (reeMarkedKummerFundamentalMap hn x hx) ∧
      (reeMarkedKummerFundamentalMap hn x hx).range = deck.ker := by
  have he : (e n : LaurentTower.Constants n) ≠ 0 := by
    have h := natCast_of_mod_three (k := LaurentTower.Constants n) (e_mod_three n)
    rw [h]
    exact one_ne_zero
  exact std (originalOrbitBranchGmIso hn) (e n) (e_pos n) he x (reeFreeGroupPoint n) hx

/-- The pointed map through the affine parameter Frobenius is an
isomorphism. We keep its map and chosen basepoint. -/
def reeAffineFrobeniusFundamentalEquiv (std : AffinePowerFundamentalInvariance) :
    FiniteEtaleFundamentalGroup (x ≫ multiplicativeLineInclusion (LaurentTower.Constants n)) ≃*
      FiniteEtaleFundamentalGroup (reeOriginalFourierPoint x) := by
  letI : Fact (Nat.Prime 3) := ⟨Nat.prime_three⟩
  exact MulEquiv.ofBijective _ (std 3 (2 * n + 1) _)

theorem reeOriginalFourierFundamentalMap_onto (frob : AffinePowerFundamentalInvariance)
    (openSurj : AffineOpenFundamentalSurjectivity) :
    Function.Surjective (reeOriginalFourierFundamentalMap x) :=
  (reeAffineFrobeniusFundamentalEquiv x frob).surjective.comp (openSurj x)

end Ree.RationalEquationField
