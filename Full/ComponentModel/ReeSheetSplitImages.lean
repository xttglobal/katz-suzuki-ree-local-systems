/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Full.ComponentModel.ReeSheetSplitChart

/-! # `SplitData` from a product decomposition of the generic chart ring

Abstract chart rings `R : ChartRings O B T D`, a ring isomorphism `P : T ≃ H × H` (for a
critical Ree chart: the Gaussian package equivalence, the two factors being the two sheets),
and bounded scalars `σB : S → B` over `σT = g ∘ σB : S → T`, with `P (σT s) = (σH s, σH s)`.

`splitData_of_images` builds `SplitData R F` from:

* `e, dp, dn ∈ B` with `P (g e) = (1, 0)`, `P (g dp) = (y, 0)`, `P (g dn) = (0, y)`;
* `P Z = (σH Zp, zm)` with `zm · σH τm = 1`, and `q (σB τm) = 0`;
* `P W = (y + σH t, y + σH t)`.

The values: `τ = (1 − e) σB τm`; the integral parts are images of `g`:
`g e · Z = g (e σB Zp)`, `g e · W = g (dp + e σB t)`, `(1 − g e) W = g (dn + (1 − e) σB t)`.
-/
noncomputable section
namespace Katz.ComponentModel
open Polynomial
set_option autoImplicit false
set_option linter.unusedSectionVars false

variable {O : Type} [CommRing O] [IsLocalRing O] {B T D : Type} [CommRing B]
  [CommRing T] [CommRing D] (R : ChartRings O B T D) (F : O[X])
  {S H : Type} [CommRing S] [CommRing H] (σB : S →+* B) (σH : S →+* H) (P : T ≃+* H × H)
  (hP : ∀ s, P (R.g (σB s)) = (σH s, σH s))
  (e dp dn : B) (he : IsIdempotentElem e) (y : H)
  (hPe : P (R.g e) = (1, 0)) (hPp : P (R.g dp) = (y, 0)) (hPn : P (R.g dn) = (0, y))
  (Z W : T) (hrel : W ^ 3 - W = F.eval₂ (R.g.comp R.ι) Z) (hF0 : F.coeff 0 = 0)
  (Zp τm t : S) (zm : H) (hZ : P Z = (σH Zp, zm)) (hzm : zm * σH τm = 1)
  (hτm : R.q (σB τm) = 0) (hW : P W = (y + σH t, y + σH t))

include hP hPe hZ in
theorem split_pos_Z : R.g e * Z = R.g (e * σB Zp) := by
  apply P.injective
  simp only [map_mul, map_add, map_sub, map_one, hPe, hZ, hP]
  ext <;> simp

include hP hPe hPp hW in
theorem split_pos_W : R.g e * W = R.g (dp + e * σB t) := by
  apply P.injective
  simp only [map_mul, map_add, map_sub, map_one, hPe, hW, hP, hPp]
  ext <;> simp

include hP hPe hPn hW in
theorem split_neg_W : (1 - R.g e) * W = R.g (dn + (1 - e) * σB t) := by
  apply P.injective
  simp only [map_mul, map_add, map_sub, map_one, hPe, hW, hP, hPn]
  ext <;> simp

include hP hPe hZ hzm in
theorem split_neg_inv : Z * R.g ((1 - e) * σB τm) = 1 - R.g e := by
  apply P.injective
  simp only [map_mul, map_add, map_sub, map_one, hPe, hZ, hP]
  ext
  · simp
  · simpa using hzm

/-- **`SplitData` from the product decomposition.** -/
def splitData_of_images : SplitData R F where
  e := e
  idem := he
  Z := Z
  W := W
  relation := hrel
  coeff_zero := hF0
  integralZ := by
    rw [split_pos_Z (hP := hP) (hPe := hPe) (hZ := hZ)]
    exact RingHom.isIntegralElem_map R.g
  integralW := by
    rw [split_pos_W (hP := hP) (hPe := hPe) (hPp := hPp) (hW := hW)]
    exact RingHom.isIntegralElem_map R.g
  integralW' := by
    rw [split_neg_W (hP := hP) (hPe := hPe) (hPn := hPn) (hW := hW)]
    exact RingHom.isIntegralElem_map R.g
  τ := (1 - e) * σB τm
  τ_neg := by rw [← mul_assoc, mul_sub, mul_one, he.eq, sub_self, zero_mul]
  τ_inv := split_neg_inv (hP := hP) (hPe := hPe) (hZ := hZ) (hzm := hzm)
  τ_small := by rw [map_mul, hτm, mul_zero]

end Katz.ComponentModel

#print axioms Katz.ComponentModel.splitData_of_images
