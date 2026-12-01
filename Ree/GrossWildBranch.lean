/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import Ree.GrossFixedLocusConjugation
public import Ree.GrossWildSylow

/-! Wild fixed points of the full Ree action all lie in the marked orbit.
In particular, every geometric inertia element whose order is divisible by
3 lies over the single marked quotient point. The tame branch orbit
remains a separate problem. -/

@[expose] public noncomputable section
namespace Ree.RationalEquationField
open CategoryTheory AlgebraicGeometry

theorem reeThreePower_fixedLocus_singleton (n : ℕ) (g : ReeMatrixGroup n)
    (hg : g ≠ 1) (hp : ∃ k : ℕ, orderOf g = 3 ^ k) :
    ∃ x ∈ reeMarkedOrbit n, reeFixedLocus n g = {x} := by
  obtain ⟨c, a, rfl⟩ := reeThreePower_conjugate_wild n g hp
  have ha : a ≠ 1 := by
    intro he
    apply hg
    simp only [he, map_one, mul_one, mul_inv_cancel]
  refine ⟨(matrixCurveAction n c).hom (markedPoint n), ⟨c, rfl⟩, ?_⟩
  rw [reeFixedLocus_conjugate, reeWild_fixedLocus n a ha, Set.image_singleton]

theorem reeWildOrder_fixedLocus_subset_markedOrbit (n : ℕ) (g : ReeMatrixGroup n)
    (hg : 3 ∣ orderOf g) : reeFixedLocus n g ⊆ reeMarkedOrbit n := by
  let u := g ^ (orderOf g / 3)
  have hu : orderOf u = 3 := orderOf_pow_orderOf_div (orderOf_pos g).ne' hg
  have hu1 : u ≠ 1 := by
    intro he
    rw [he, orderOf_one] at hu
    norm_num at hu
  obtain ⟨x, hx, he⟩ := reeThreePower_fixedLocus_singleton n u hu1 ⟨1, by simpa using hu⟩
  intro z hz
  have hz' := reeFixedLocus_subset_pow n g (orderOf g / 3) hz
  rw [he] at hz'
  exact Set.mem_singleton_iff.mp hz' ▸ hx

theorem reeWildOrder_fixedLocus_quotient_image_subset (n : ℕ) (g : ReeMatrixGroup n)
    (hg : 3 ∣ orderOf g) :
    reeQuotientCurve n '' reeFixedLocus n g ⊆ {reeQuotientCurve n (markedPoint n)} := by
  rw [← reeMarkedOrbit_quotient_image n]
  exact Set.image_mono (reeWildOrder_fixedLocus_subset_markedOrbit n g hg)

theorem reeThreePower_fixedLocus_quotient_image (n : ℕ) (g : ReeMatrixGroup n)
    (hg : g ≠ 1) (hp : ∃ k : ℕ, orderOf g = 3 ^ k) :
    reeQuotientCurve n '' reeFixedLocus n g = {reeQuotientCurve n (markedPoint n)} := by
  obtain ⟨x, hx, he⟩ := reeThreePower_fixedLocus_singleton n g hg hp
  rw [he, Set.image_singleton]
  have h := Set.mem_image_of_mem (reeQuotientCurve n) hx
  rw [reeMarkedOrbit_quotient_image] at h
  exact congrArg (fun z => ({z} : Set (gluedBaseScheme n))) (Set.mem_singleton_iff.mp h)

end Ree.RationalEquationField
