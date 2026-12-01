/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import ReeChartModels
import ReeGaussSignedAction

/-! The concrete Gaussian residue maps: sign on the transverse coordinate,
Artin–Schreier deck translation, and exchange of the two critical sheets. -/

noncomputable section
namespace Ree.LaurentTower
open Ladic Polynomial
open scoped TensorProduct
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1200000
set_option synthInstance.maxHeartbeats 100000

local instance : Fact (Nat.Prime 3) := ⟨by decide⟩

section Coefficients
variable {R : Type} [CommRing R] [Nontrivial R] [CharP R 3] (f : R)
variable (r : R ≃+* R) (hf : r f = f)

/-- Lift a base automorphism that preserves the Artin–Schreier equation,
with the specified deck translation on the ordinate. -/
def reeGaussianASAction (d : ZMod 3) : PrimeASAlgebra 3 f ≃+* PrimeASAlgebra 3 f := by
  let rel := primeASPolynomial 3 f
  refine (AdjoinRoot.mapRingEquiv r rel rel ?_).trans (primeASDeckEquiv 3 f d).toRingEquiv
  simp only [rel, primeASPolynomial, Polynomial.map_sub, Polynomial.map_pow, Polynomial.map_X,
    Polynomial.map_C]
  change Associated (X^3 - X - C (r f)) (X^3 - X - C f)
  rw [hf]

theorem reeGaussianASAction_base (d : ZMod 3) (x : R) :
    reeGaussianASAction f r hf d (algebraMap R (PrimeASAlgebra 3 f) x) =
      algebraMap R (PrimeASAlgebra 3 f) (r x) := by
  simp only [reeGaussianASAction, RingEquiv.trans_apply, AdjoinRoot.algebraMap_eq,
    AdjoinRoot.coe_mapRingEquiv, AdjoinRoot.map_of]
  exact (primeASDeckEquiv 3 f d).commutes (r x)

theorem reeGaussianASAction_root (d : ZMod 3) :
    reeGaussianASAction f r hf d (primeASGenerator 3 f) =
      primeASGenerator 3 f + algebraMap R (PrimeASAlgebra 3 f) (primeASConstant 3 d) := by
  simp only [reeGaussianASAction, RingEquiv.trans_apply, primeASGenerator,
    AdjoinRoot.coe_mapRingEquiv, AdjoinRoot.map_root]
  exact primeASDeckEquiv_generator 3 f d

end Coefficients

section Residues
variable (k : Type) [Field k] [CharP k 3]
local notation "B" => PrimeASAlgebra 3 (X^2 : k[X])
local notation "R" => k[X]

theorem reeSignedPolynomial_square (s : Bool) :
    reeSignedPolynomial (RingEquiv.refl k) s ((X : k[X])^2) = X^2 := by
  cases s
  · change ((X : k[X])^2).map (RingHom.id k) = X^2
    rw [Polynomial.map_id]
  · rw [reeSignedPolynomial, if_pos rfl, unitGaussCoupledPolynomial_apply]
    simp only [RingEquiv.toRingHom_refl, Polynomial.map_id, pow_comp, X_comp]
    ring

/-- The critical residue has two Gaussian sheets. Both use the same
ordinate translation, and the quadratic sign can exchange the sheets. -/
def reeCriticalResidueAction (coordinateSign sheetSign : Bool) (d : ZMod 3) :
    CriticalResidue k ≃+* CriticalResidue k :=
  let γ := reeGaussianASAction (X^2 : k[X]) (reeSignedPolynomial (RingEquiv.refl k) coordinateSign)
    (reeSignedPolynomial_square k coordinateSign) d
  (γ.prodCongr γ).trans (if sheetSign then (RingEquiv.prodComm : B × B ≃+* B × B)
    else RingEquiv.refl (B × B))

theorem reeCriticalResidueAction_base (coordinateSign sheetSign : Bool) (d : ZMod 3)
    (p : R) :
    reeCriticalResidueAction k coordinateSign sheetSign d (algebraMap R (CriticalResidue k) p) =
      algebraMap R (CriticalResidue k) (reeSignedPolynomial (RingEquiv.refl k) coordinateSign p) := by
  have h := reeGaussianASAction_base (X^2 : k[X])
    (reeSignedPolynomial (RingEquiv.refl k) coordinateSign)
    (reeSignedPolynomial_square k coordinateSign) d p
  cases sheetSign <;> exact Prod.ext h h

/-- At the origin the integration coordinate is unchanged, and the
quadratic sign acts on the root of Z²=W in the constant tensor model. -/
def reeOriginResidueAction (quadraticSign : Bool) (d : ZMod 3) : OriginResidue k ≃ₐ[R] OriginResidue k :=
  Algebra.TensorProduct.congr (primeASDeckEquiv 3 (X : R) d)
    (if quadraticSign then quadraticKummerDeckEquiv (X : R) (-1)
      else AlgEquiv.refl)

theorem reeOriginResidueAction_base (quadraticSign : Bool) (d : ZMod 3) (p : R) :
    reeOriginResidueAction k quadraticSign d (algebraMap R (OriginResidue k) p) =
      algebraMap R (OriginResidue k) (reeSignedPolynomial (RingEquiv.refl k) false p) := by
  rw [(reeOriginResidueAction k quadraticSign d).commutes]
  change algebraMap R (OriginResidue k) p =
    algebraMap R (OriginResidue k) (p.map (RingHom.id k))
  rw [Polynomial.map_id]

end Residues

end Ree.LaurentTower
