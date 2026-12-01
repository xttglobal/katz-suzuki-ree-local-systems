/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import SuzukiGrossMonodromyFields
import SuzukiGrossMonodromyCoordinates
import Suzuki.LaurentValuations

/-! The marked branch of Gross's cover. The plane equation and the two
numerical valuations are the published inputs. The archive then selects
the necessary coordinate scaling and compares the generated embedded
fields. -/
noncomputable section
namespace Suzuki.GrossMonodromy
open AlgebraicGeometry CategoryTheory Ladic
set_option autoImplicit false

variable {k L Ω : Type} [Field k] [CharP k 2] [Field L]
  [Field Ω] [CharP Ω 2] [Algebra (LaurentSeries k) L] [Algebra (LaurentSeries k) Ω]
local notation "F" => LaurentSeries k
local notation "DiscValue" => WithZero (Multiplicative ℤ)

/-- Gross's marked local plane coordinates. The equation and generators
are those in Giulietti–Korchmáros–Torres §3 and Matthews §2. The
ramification index at the chosen point is the order of its Borel
stabilizer, by Gross's Corollary in §1. -/
structure GrossPlaneCoordinates (n : ℕ) where
  U : F
  R : L
  Z : L
  plane : Z ^ q n + Z = R ^ h n * (R ^ q n + R)
  invariant : algebraMap F L U = (R ^ q n + R) ^ (q n - 1)
  generated : IntermediateField.adjoin F ({R, Z} : Set L) = ⊤
  valuation : Valuation L DiscValue
  pole : valuation R = WithZero.exp (q n : ℤ)
  ramification : valuation (algebraMap F L U) = Valued.v U ^ (q n ^ 2 * (q n - 1))

variable {n : ℕ} (m : GrossPlaneCoordinates (k := k) (L := L) n)
  (a : L →ₐ[LaurentSeries k] Ω)

private def grossS : Ω := a m.R ^ q n + a m.R

private theorem grossSolution :
    CoordinateComparison.IsSolution n (algebraMap F Ω m.U)
      (grossS m a) (a m.R) (a m.Z) := by
  refine ⟨?_, rfl, ?_⟩
  · simpa only [map_pow, map_add, AlgHom.commutes, grossS] using (congrArg a m.invariant).symm
  · simpa only [map_pow, map_add, map_mul, grossS] using congrArg a m.plane

private theorem grossGeneratedField :
    a.fieldRange = IntermediateField.adjoin F ({grossS m a, a m.R, a m.Z} : Set Ω) := by
  have hadj : a.fieldRange = IntermediateField.adjoin F ({a m.R, a m.Z} : Set Ω) := by
    rw [AlgHom.fieldRange_eq_map, ← m.generated, IntermediateField.adjoin_map]
    simp only [Set.image_insert_eq, Set.image_singleton]
  rw [hadj]
  apply le_antisymm
  · apply IntermediateField.adjoin_le_iff.mpr
    exact fun x hx => IntermediateField.subset_adjoin F _
      (Set.mem_insert_of_mem _ hx)
  · apply IntermediateField.adjoin_le_iff.mpr
    rintro x (rfl | hx)
    · have hR : a m.R ∈ IntermediateField.adjoin F ({a m.R, a m.Z} : Set Ω) :=
        IntermediateField.subset_adjoin F _ (Set.mem_insert _ _)
      exact add_mem (pow_mem hR _) hR
    · exact IntermediateField.subset_adjoin F _ hx

include m in
/-- Use the plane equation, the order of the pole and the Borel
ramification index to determine the field of the specified branch. This
matches it with every chart tower over the normalized coordinate. -/
theorem gross_normalizedBranchField
    (hn : 1 ≤ n) (c : SuzukiField n →+* k) {Δ : Type*}
    [LinearOrderedCommGroupWithZero Δ] (v : Valuation Ω Δ)
    [(Valued.v : Valuation F DiscValue).HasExtension v]
    [HenselianLocalRing (v.comap a.fieldRange.val.toRingHom).valuationSubring] :
    ∃ κ : k, κ ≠ 0 ∧ ∀ {s r z : Ω},
      CoordinateComparison.IsSolution n (algebraMap F Ω (κ • localS k)) s r z →
      HenselianLocalRing (v.comap (IntermediateField.adjoin F
        ({s, r, z} : Set Ω)).val.toRingHom).valuationSubring →
      IntermediateField.adjoin F ({s, r, z} : Set Ω) = a.fieldRange := by
  have hU := CoordinateComparison.gross_quotient_simple_pole m.valuation n m.R m.U
    m.pole m.invariant m.ramification
  have hField := grossGeneratedField m a
  letI : HenselianLocalRing (v.comap (IntermediateField.adjoin F
      ({grossS m a, a m.R, a m.Z} : Set Ω)).val.toRingHom).valuationSubring := by
    rw [← hField]
    infer_instance
  obtain ⟨κ, hκ, hh⟩ := CoordinateComparison.completed_comparison hn c v (localS k) m.U
    (localS_valuation k) hU (grossSolution m a)
  exact ⟨κ, hκ, fun hs hL => (hh hs hL).trans hField.symm⟩

end Suzuki.GrossMonodromy
