/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import ReePrimeMarkedFrobenius
import Ladic.FiniteEtaleKrullFieldFundamentalGroup
import Ladic.FiniteEtaleBaseChangeFiber
import Ladic.TorsorFiberMonodromy

/-! The common arithmetic fundamental group at a rational point over the
defining field. A seventh-field point of an arithmetic torsor forces the
seventh power of its Frobenius operator to be one. -/
noncomputable section
namespace Ree.RationalEquationField
open CategoryTheory AlgebraicGeometry Ladic Module DefiningField
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 500000
local instance (n : ℕ) : Fintype (ReeField n) := Fintype.ofFinite _
local instance (n : ℕ) : DecidableEq (ReeField n) := Classical.decEq _
private abbrev k (n : ℕ) := ReeField n
private abbrev Ω (n : ℕ) := LaurentTower.Constants n

def definingKrullFrobenius (n : ℕ) : Ω n ≃ₐ[k n] Ω n where
  __ := originalEquationQFrobeniusConstants n
  commutes' := originalEquationQFrobeniusConstants_finite n

private theorem krullFrobPower (n m : ℕ) (x : Ω n) :
    (definingKrullFrobenius n ^ m) x = x ^ (q n ^ m) := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [pow_succ', AlgEquiv.mul_apply, ih]
    change (x ^ q n ^ m)^q n = x^q n ^ (m+1)
    rw [← pow_mul, pow_succ]

private theorem seventhFieldFixed (n : ℕ) (i : ReeField (7*n+3) →+* Ω n)
    (z : ReeField (7*n+3)) : (definingKrullFrobenius n ^ 7) (i z) = i z := by
  have card : Fintype.card (ReeField (7*n+3)) = q n ^ 7 := by
    rw [← Nat.card_eq_fintype_card, reeField_card]
    unfold q
    rw [← pow_mul]
    congr 1
    omega
  rw [krullFrobPower, ← map_pow, ← card, FiniteField.pow_card]

variable {n : ℕ} {X : Scheme} (u : Spec (.of (k n)) ⟶ X)
abbrev reeDefiningPoint := Spec.map (CommRingCat.ofHom (algebraMap (k n) (Ω n))) ≫ u

def rationalPointKrullMap : (Ω n ≃ₐ[k n] Ω n) →* FiniteEtaleFundamentalGroup (reeDefiningPoint u) :=
  (finiteEtaleBaseChangeFundamentalGroupMap u _).comp finiteEtaleKrullFieldFundamentalGroupMap

/-- The geometric Frobenius at the chosen rational point of the defining-field scheme. -/
def rationalPointGeometricFrobenius : FiniteEtaleFundamentalGroup (reeDefiningPoint u) :=
  (rationalPointKrullMap u (definingKrullFrobenius n))⁻¹

private theorem krullPoint_action (σ : Ω n ≃ₐ[k n] Ω n) (Y : FiniteEtaleOver X)
    (p : (finiteEtaleGeometricFiber (reeDefiningPoint u)).obj Y) :
    ((rationalPointKrullMap u σ).hom.app Y p).val = (krullFieldSpecIso σ).hom ≫ p.val := by
  change ((finiteEtaleBaseChangeFundamentalGroupMap u _
    (finiteEtaleFiberPrecompose _ (krullFieldSpecIso σ) (krullFieldSpecIso_base σ))).hom.app Y p).val = _
  rw [finiteEtaleBaseChangeFundamentalGroupMap_precompose, finiteEtaleFiberPrecompose_apply]

private theorem krullSpecFixed {K L T : Type} [Field K] [Field L] [Field T] [Algebra K L]
    (σ : L ≃ₐ[K] L) (j : T →+* L) (fixes : ∀ z, σ (j z) = j z) :
    (krullFieldSpecIso σ).hom ≫
      Spec.map (CommRingCat.ofHom j) = Spec.map (CommRingCat.ofHom j) := by
  change Spec.map (CommRingCat.ofHom σ.toRingHom) ≫
    Spec.map (CommRingCat.ofHom j) = Spec.map (CommRingCat.ofHom j)
  rw [← Spec.map_comp]
  apply congrArg Spec.map
  apply CommRingCat.hom_ext
  exact RingHom.ext fixes

/-- This uses a morphism from the degree-seven finite field. -/
theorem seventhPointFrobenius_trivial (Y : FiniteEtaleOver X)
    (p : (finiteEtaleGeometricFiber (reeDefiningPoint u)).obj Y)
    (j : ReeField (7*n+3) →+* Ω n) (r : Spec (.of (ReeField (7*n+3))) ⟶ Y.left)
    (lift : p.val = Spec.map (CommRingCat.ofHom j) ≫ r) :
    (((rationalPointKrullMap u (definingKrullFrobenius n)) ^ 7).hom.app Y) p = p := by
  rw [← map_pow]
  apply Subtype.ext
  rw [krullPoint_action, lift, ← Category.assoc,
    krullSpecFixed (definingKrullFrobenius n ^ 7) j (seventhFieldFixed n j)]

variable (Y : FiniteEtaleOver X) (deck : ReeMatrixGroup n →* Aut Y)
    (p : (finiteEtaleGeometricFiber (reeDefiningPoint u)).obj Y)
    (regular : Function.Bijective (fun g : ReeMatrixGroup n =>
      (finiteEtaleGeometricFiber (reeDefiningPoint u)).map (deck g).hom p))
include regular

theorem seventhPoint_torsorFrobenius (j : ReeField (7*n+3) →+* Ω n)
    (r : Spec (.of (ReeField (7*n+3))) ⟶ Y.left)
    (lift : p.val = Spec.map (CommRingCat.ofHom j) ≫ r) :
    (torsorFiberMonodromy _ Y deck p regular (rationalPointGeometricFrobenius u))^7 = 1 := by
  let M := torsorFiberMonodromy _ Y deck p regular
  let F := rationalPointKrullMap u (definingKrullFrobenius n)
  have atOne : torsorFiberEquiv _ Y deck p regular 1 = p := by
    change (finiteEtaleGeometricFiber _).map (deck 1).hom p = p
    rw [map_one]
    change (finiteEtaleGeometricFiber _).map (𝟙 Y) p = p
    rw [(finiteEtaleGeometricFiber (reeDefiningPoint u)).map_id]
    rfl
  have h : M (F^7) = 1 := by
    change (((torsorFiberEquiv _ Y deck p regular).symm ((F^7).hom.app Y p))⁻¹ : ReeMatrixGroup n) = 1
    have atP := (torsorFiberEquiv _ Y deck p regular).symm_apply_eq.mpr atOne.symm
    rw [show (F^7).hom.app Y p = p from seventhPointFrobenius_trivial u Y p j r lift,
      atP, inv_one]
  change (M F⁻¹)^7 = 1
  rw [map_inv, inv_pow, ← map_pow, h, inv_one]

/-- Fourier and Gross use one geometric Frobenius on one arithmetic
fundamental group. The two numerical Fourier facts are separate from the
Gross lift over the seventh field. -/
theorem seventhPoint_unscaled_geometric_obstruction
    (j : ReeField (7*n+3) →+* Ω n) (r : Spec (.of (ReeField (7*n+3))) ⟶ Y.left)
    (lift : p.val = Spec.map (CommRingCat.ofHom j) ≫ r)
    (str : X ⟶ Spec (.of (k n))) (φ : AddChar (ZMod 3) ℂ) (hp : φ ≠ 0)
    {V : Type*} [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V] [Nontrivial V]
    (A : Representation ℂ (FiniteEtaleFundamentalGroup (reeDefiningPoint u)) V)
    (hD : finrank ℂ V = D n)
    (irreducible : ∀ U : Submodule ℂ V, (∀ s : (finiteEtaleBaseChangeFundamentalGroupMap str
      (reeDefiningPoint u)).ker, ∀ x ∈ U, A s x ∈ U) → U = ⊥ ∨ U = ⊤)
    (traceA : LinearMap.trace ℂ V (A (rationalPointGeometricFrobenius u)) =
      normalizedTrace n φ (1 : k n))
    (pure : ‖LinearMap.det (A (rationalPointGeometricFrobenius u))‖ = 1) :
    ¬ ∃ e : V ≃ₗ[ℂ] (Fin (D n) → ℂ), ∀ s : (finiteEtaleBaseChangeFundamentalGroupMap str
      (reeDefiningPoint u)).ker, ∀ x, e (A s x) =
      matrixRepresentation (matrixDegreeDRep (E := ℂ) n) (torsorFiberMonodromy _ Y deck p regular s) (e x) := by
  let ρ := matrixRepresentation (matrixDegreeDRep (E := ℂ) n)
  let M := torsorFiberMonodromy _ Y deck p regular
  apply GrossMarkedPoint.unscaled_geometric_restrictions n φ hp _ (rationalPointGeometricFrobenius u)
    hD A (ρ.comp M) irreducible traceA pure
  change (ρ (M (rationalPointGeometricFrobenius u)))^7 = 1
  rw [← map_pow, show (M (rationalPointGeometricFrobenius u))^7 = 1 from
    seventhPoint_torsorFrobenius u Y deck p regular j r lift, map_one]

end Ree.RationalEquationField
