/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import Ree.BruhatNormCoordinates

@[expose] public noncomputable section

namespace Ree

theorem bruhatLeft_norm_coordinates (n : ℕ) (a b c : ReeField n) :
    let L := bruhatLeft n a b c
    let u := b + a * reeTitsTheta n a
    let v := c - a*b
    let w := reeNorm n a u v
    L.1 = -reeNormV n a u v / w ∧
    L.2.1 + L.1 * reeTitsTheta n L.1 = -reeNormU n a u v / w ∧
    L.2.2 - L.1*L.2.1 = -v / w := by
  dsimp only
  unfold bruhatLeft
  dsimp only
  rw [klmSigma_entry16_normV, klmSigma_entry26_normU, klmSigma_corner_norm]
  have he : klmSigmaMatrix n a b c 0 3 = a*b-c := by simp [klmSigmaMatrix_eq]
  rw [he]
  constructor
  · simp only [neg_neg, div_neg, neg_div]
  constructor <;> simp only [neg_neg, div_neg, neg_div] <;> ring

theorem bruhatLeft_corner (n : ℕ) (a b c : ReeField n)
    (hN : klmSigmaMatrix n a b c 0 6 ≠ 0) :
    let L := bruhatLeft n a b c
    klmSigmaMatrix n L.1 L.2.1 L.2.2 0 6 = 1 / klmSigmaMatrix n a b c 0 6 := by
  dsimp only
  obtain ⟨ha, hb, hc⟩ := bruhatLeft_norm_coordinates n a b c
  have hw : reeNorm n a (b+a*reeTitsTheta n a) (c-a*b) ≠ 0 := by
    simpa only [klmSigma_corner_norm, neg_ne_zero] using hN
  rw [klmSigma_corner_norm, hb, hc, ha, reeNorm_inversion n a _ _ hw,
    klmSigma_corner_norm]
  simp [div_neg]

theorem bruhatLeft_entry16 (n : ℕ) (a b c : ReeField n)
    (hN : klmSigmaMatrix n a b c 0 6 ≠ 0) :
    let L := bruhatLeft n a b c
    klmSigmaMatrix n L.1 L.2.1 L.2.2 1 6 = -a / klmSigmaMatrix n a b c 0 6 := by
  dsimp only
  obtain ⟨ha, hb, hc⟩ := bruhatLeft_norm_coordinates n a b c
  have hw : reeNorm n a (b+a*reeTitsTheta n a) (c-a*b) ≠ 0 := by
    simpa only [klmSigma_corner_norm, neg_ne_zero] using hN
  rw [klmSigma_entry16_normV, hb, hc, ha, reeNormV_inversion n a _ _ hw,
    klmSigma_corner_norm]
  simp [div_neg, neg_div]

theorem bruhatLeft_entry26 (n : ℕ) (a b c : ReeField n)
    (hN : klmSigmaMatrix n a b c 0 6 ≠ 0) :
    let L := bruhatLeft n a b c
    klmSigmaMatrix n L.1 L.2.1 L.2.2 2 6 =
      (b+a*reeTitsTheta n a) / klmSigmaMatrix n a b c 0 6 := by
  dsimp only
  obtain ⟨ha, hb, hc⟩ := bruhatLeft_norm_coordinates n a b c
  have hw : reeNorm n a (b+a*reeTitsTheta n a) (c-a*b) ≠ 0 := by
    simpa only [klmSigma_corner_norm, neg_ne_zero] using hN
  rw [klmSigma_entry26_normU, hb, hc, ha, reeNormU_inversion n a _ _ hw,
    klmSigma_corner_norm]
  simp only [div_neg]
  ring

theorem bruhatLeft_column (n : ℕ) (a b c : ReeField n)
    (hN : klmSigmaMatrix n a b c 0 6 ≠ 0) (i : Fin 7) :
    let L := bruhatLeft n a b c
    klmSigmaMatrix n L.1 L.2.1 L.2.2 i 6 =
      klmSigmaMatrix n a b c i.rev 6 / klmSigmaMatrix n a b c 0 6 := by
  dsimp only
  fin_cases i
  · change klmSigmaMatrix n _ _ _ 0 6 = klmSigmaMatrix n a b c 6 6 / _
    rw [bruhatLeft_corner n a b c hN]
    simp [klmSigmaMatrix_eq]
  · change klmSigmaMatrix n _ _ _ 1 6 = klmSigmaMatrix n a b c 5 6 / _
    rw [bruhatLeft_entry16 n a b c hN]
    simp [klmSigmaMatrix_eq]
  · change klmSigmaMatrix n _ _ _ 2 6 = klmSigmaMatrix n a b c 4 6 / _
    rw [bruhatLeft_entry26 n a b c hN]
    simp [klmSigmaMatrix_eq]
  · simp [Fin.rev, klmSigmaMatrix_eq, bruhatLeft]
  · simp [Fin.rev, klmSigmaMatrix_eq, bruhatLeft]
  · simp [Fin.rev, klmSigmaMatrix_eq, bruhatLeft]
    ring
  · change (1 : ReeField n) = klmSigmaMatrix n a b c 0 6 / klmSigmaMatrix n a b c 0 6
    exact (div_self hN).symm

end Ree
