/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import SuzukiGrossMonodromyKummerFourier
import SuzukiGrossMonodromyTame

/-! The geometric Kummer subgroup and its map to the filled
inverse-coordinate affine line. -/
noncomputable section
namespace Suzuki.GrossMonodromy
open AlgebraicGeometry CategoryTheory Ladic
set_option autoImplicit false

section FiniteCover
variable {X : Scheme} {Ω : Type} [Field Ω] [IsAlgClosed Ω]
  (ξ : Spec (.of Ω) ⟶ X) (Y : FiniteEtaleOver X)
  (z : (finiteEtaleGeometricFiber ξ).obj Y)

/-- A pointed finite-étale cover induces the base-change homomorphism,
with the geometric point equality used as its comparison. -/
def nativePointedCoverFundamentalMap :
    FiniteEtaleFundamentalGroup z.val →* FiniteEtaleFundamentalGroup ξ :=
  (Aut.autMulEquivOfIso (eqToIso (congrArg finiteEtaleGeometricFiber z.property))).toMonoidHom.comp
    (finiteEtaleBaseChangeFundamentalGroupMap Y.hom z.val)

/-- The stabilizer description from the Galois-category theorem (SGA 1,
Exposé V §7, Stacks 0BND/03SF), applied to the map and the torsor fibre. -/
def ConnectedRegularCoverSubgroup : Prop :=
  ∀ {X : Scheme} {Ω : Type} [Field Ω] [IsAlgClosed Ω]
    (ξ : Spec (.of Ω) ⟶ X) (Y : FiniteEtaleOver X) [ConnectedSpace Y.left]
    {H : Type} [Group H] [Finite H]
    (a : H →* Aut Y) (z : (finiteEtaleGeometricFiber ξ).obj Y)
    (regular : Function.Bijective (fun h : H =>
      (finiteEtaleGeometricFiber ξ).map (a h).hom z)),
    Function.Injective (nativePointedCoverFundamentalMap ξ Y z) ∧
      (nativePointedCoverFundamentalMap ξ Y z).range =
        (torsorFiberMonodromy (finiteEtaleGeometricFiber ξ) Y a z regular).ker

variable [ConnectedSpace Y.left] {H : Type} [Group H] [Finite H]
  (a : H →* Aut Y)
  (regular : Function.Bijective (fun h : H => (finiteEtaleGeometricFiber ξ).map (a h).hom z))

/-- The abstract kernel is canonically the group of the pointed cover. -/
def connectedRegularCoverSubgroupEquiv (comparison : ConnectedRegularCoverSubgroup) :
    FiniteEtaleFundamentalGroup z.val ≃*
      (torsorFiberMonodromy (finiteEtaleGeometricFiber ξ) Y a z regular).ker :=
  let result := comparison ξ Y a z regular
  (MonoidHom.ofInjective result.1).trans (MulEquiv.subgroupCongr result.2)

theorem connectedRegularCoverSubgroupEquiv_over (comparison : ConnectedRegularCoverSubgroup) :
    (torsorFiberMonodromy (finiteEtaleGeometricFiber ξ) Y a z regular).ker.subtype.comp
      (connectedRegularCoverSubgroupEquiv ξ Y z a regular comparison).toMonoidHom =
        nativePointedCoverFundamentalMap ξ Y z := by
  apply MonoidHom.ext
  intro x
  rfl

end FiniteCover

section Kummer
variable {k : Type} [Field k] [CharP k 2] {Ω : Type} [Field Ω] [IsAlgClosed Ω]
  (n : ℕ) (ξ : Spec (.of Ω) ⟶ multiplicativeLine k)
  (action : Multiplicative (ZMod (e n)) →* Aut (kummerCover k n))
  (z : (torusFiber ξ).obj (kummerCover k n))
  (regular : torsorRegular ξ (kummerCover k n) action z)

local notation "deck" => torsorFiberMonodromy (torusFiber ξ) (kummerCover k n) action z regular

/-- The Kummer source has the same Laurent coordinate (b) as the
power cover. At its tame point, (b⁻¹) is the affine coordinate. -/
abbrev inverseKummerAffineInclusion (k : Type) [Field k] :
    multiplicativeLine k ⟶ Spec (.of (Polynomial k)) :=
  wittLaurentParameter k (↑((laurentPowerVariableUnit k)⁻¹) : LaurentPolynomial k)

abbrev filledKummerPoint :=
  z.val ≫ inverseKummerAffineInclusion k

/-- Filling on the source of the pointed Kummer cover. -/
def nativeKummerSourceFillingMap :
    FiniteEtaleFundamentalGroup z.val →* FiniteEtaleFundamentalGroup (filledKummerPoint n ξ z) :=
  finiteEtaleBaseChangeFundamentalGroupMap (inverseKummerAffineInclusion k) z.val

def nativeKummerSubgroupEquiv (comparison : ConnectedRegularCoverSubgroup) :
    FiniteEtaleFundamentalGroup z.val ≃* (deck).ker := by
  letI : NeZero (e n) := ⟨(e_pos n).ne'⟩
  letI : ConnectedSpace (kummerCover k n).left := by
    change ConnectedSpace (PrimeSpectrum (LaurentPolynomial k))
    infer_instance
  exact connectedRegularCoverSubgroupEquiv ξ (kummerCover k n) z action regular comparison

/-- The homomorphism from the Kummer kernel to the geometric group of
the filled inverse affine line. -/
def filledKummerFundamentalMap (comparison : ConnectedRegularCoverSubgroup) :
    (deck).ker →* FiniteEtaleFundamentalGroup (filledKummerPoint n ξ z) :=
  (nativeKummerSourceFillingMap n ξ z).comp
    (nativeKummerSubgroupEquiv n ξ action z regular comparison).symm.toMonoidHom

theorem filledKummerFundamentalMap_on_source (comparison : ConnectedRegularCoverSubgroup) :
    (filledKummerFundamentalMap n ξ action z regular comparison).comp
      (nativeKummerSubgroupEquiv n ξ action z regular comparison).toMonoidHom =
        finiteEtaleBaseChangeFundamentalGroupMap (inverseKummerAffineInclusion k) z.val := by
  apply MonoidHom.ext
  intro x
  change finiteEtaleBaseChangeFundamentalGroupMap (inverseKummerAffineInclusion k) z.val
    ((nativeKummerSubgroupEquiv n ξ action z regular comparison).symm
      (nativeKummerSubgroupEquiv n ξ action z regular comparison x)) = _
  simp only [MulEquiv.symm_apply_apply]
  rfl

theorem nativeKummerSubgroupEquiv_over (comparison : ConnectedRegularCoverSubgroup) :
    (deck).ker.subtype.comp (nativeKummerSubgroupEquiv n ξ action z regular comparison).toMonoidHom =
      nativePointedCoverFundamentalMap ξ (kummerCover k n) z := by
  letI : NeZero (e n) := ⟨(e_pos n).ne'⟩
  letI : ConnectedSpace (kummerCover k n).left := by
    change ConnectedSpace (PrimeSpectrum (LaurentPolynomial k))
    infer_instance
  exact connectedRegularCoverSubgroupEquiv_over ξ (kummerCover k n) z action regular comparison

end Kummer
end Suzuki.GrossMonodromy
