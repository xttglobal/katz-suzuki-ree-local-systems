/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Ladic.CompactContinuousRationalDenominators

/-! A single integral denominator clears all transition functions on a
finite family of compact overlaps. -/
noncomputable section
namespace Ladic
universe v t
variable (p : ℕ) [Fact p.Prime]
variable {I : Type t} [Finite I] {S : I → Type v}
  [∀ i, TopologicalSpace (S i)] [∀ i, CompactSpace (S i)]

theorem finiteContinuousRational_uniform_denominator (f : ∀ i, C(S i, ℚ_[p])) :
    ∃ n : ℕ, ∀ i x, ‖(p : ℚ_[p]) ^ n * f i x‖ ≤ 1 := by
  let compactSigmaMap : C((Σ i, S i), ℚ_[p]) := {
    toFun := fun x => f x.1 x.2
    continuous_toFun := continuous_sigma_iff.mpr (fun i => (f i).continuous) }
  obtain ⟨n, hn⟩ := compactContinuousRational_uniform_denominator p compactSigmaMap
  exact ⟨n, fun i x => hn ⟨i, x⟩⟩

theorem finiteContinuousRational_integral_lift (f : ∀ i, C(S i, ℚ_[p])) :
    ∃ (n : ℕ) (g : ∀ i, C(S i, ℤ_[p])),
      ∀ i x, (p : ℚ_[p]) ^ n * f i x = (g i x : ℚ_[p]) := by
  obtain ⟨n, hn⟩ := finiteContinuousRational_uniform_denominator p f
  let g : ∀ i, C(S i, ℤ_[p]) := fun i => {
    toFun := fun x => ⟨(p : ℚ_[p]) ^ n * f i x, hn i x⟩
    continuous_toFun := (continuous_const.mul (f i).continuous).subtype_mk (hn i) }
  exact ⟨n, g, fun _ _ => rfl⟩

theorem finiteContinuousLiftedRational_integral_lift
    (f : ∀ i, C(S i, ULift.{t} ℚ_[p])) :
    ∃ (n : ℕ) (g : ∀ i, C(S i, ULift.{t} ℤ_[p])),
      ∀ i x, (p : ℚ_[p]) ^ n * (f i x).down = ((g i x).down : ℚ_[p]) := by
  let f₀ : ∀ i, C(S i, ℚ_[p]) := fun i => {
    toFun := fun x => (f i x).down
    continuous_toFun := continuous_uliftDown.comp (f i).continuous }
  obtain ⟨n, g₀, hg₀⟩ := finiteContinuousRational_integral_lift p f₀
  let g : ∀ i, C(S i, ULift.{t} ℤ_[p]) := fun i => {
    toFun := fun x => ULift.up (g₀ i x)
    continuous_toFun := continuous_uliftUp.comp (g₀ i).continuous }
  exact ⟨n, g, hg₀⟩

end Ladic
