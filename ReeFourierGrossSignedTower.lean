/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Ree.OriginalOrbitBranchCompletedValuation
import Ree.OriginalBranchNormalizedCompletedEquationComparison
import Ree.GeneratingTowerBaseEquivalence
import Ree.OriginalLaurentCriticalClusterScalars
import Ree.LaurentTameDegree
import Ree.ActualLaurentInertiaFieldPoint
import Ree.LaurentAutomorphismParameters

/-! The chart Laurent coordinate is carried to the branch-zero
completion. The bounded corrections in the original equation field retain
the chosen wild and tame labels. -/

noncomputable section
namespace Ree.RationalEquationField
open CoordinateChange
open scoped LaurentSeries
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 450000

private def negatePowerSeriesCoordinate (k : Type) [Field k] :
    PowerSeries k ≃+* PowerSeries k := by
  let s := PowerSeries.rescale (-1 : k)
  have hh : s.comp s = RingHom.id _ := by
    apply RingHom.ext
    intro f
    change PowerSeries.rescale (-1 : k) (PowerSeries.rescale (-1 : k) f) = f
    rw [PowerSeries.rescale_rescale, neg_mul_neg, one_mul, PowerSeries.rescale_one]
    rfl
  exact RingEquiv.ofRingHom s s hh hh

private def negateLaurentCoordinate (k : Type) [Field k] :
    LaurentSeries k ≃+* LaurentSeries k :=
  IsFractionRing.ringEquivOfRingEquiv (negatePowerSeriesCoordinate k)

private theorem negatePowerSeriesCoordinate_C (k : Type) [Field k] (c : k) :
    negatePowerSeriesCoordinate k (PowerSeries.C c) = PowerSeries.C c := by
  change PowerSeries.rescale (-1 : k) (PowerSeries.C c) = _
  ext d
  simp only [PowerSeries.coeff_rescale, PowerSeries.coeff_C]
  split_ifs with h
  · rw [h, pow_zero, one_mul]
  · exact mul_zero _

private theorem negateLaurentCoordinate_isEquiv (k : Type) [Field k] :
    (Valued.v : Valuation (LaurentSeries k) (WithZero (Multiplicative ℤ))).IsEquiv
      ((Valued.v : Valuation (LaurentSeries k) (WithZero (Multiplicative ℤ))).comap
        (negateLaurentCoordinate k).toRingHom) := by
  apply Valuation.isEquiv_of_val_le_one
  intro x
  change Valued.v x ≤ 1 ↔ Valued.v (negateLaurentCoordinate k x) ≤ 1
  rw [LaurentSeries.val_le_one_iff_eq_coe, LaurentSeries.val_le_one_iff_eq_coe]
  let e := negatePowerSeriesCoordinate k
  let F := negateLaurentCoordinate k
  have preserves (p : PowerSeries k) : F (p : LaurentSeries k) = (e p : LaurentSeries k) :=
    IsFractionRing.ringEquivOfRingEquiv_algebraMap e p
  constructor
  · rintro ⟨p, rfl⟩
    exact ⟨e p, (preserves p).symm⟩
  · rintro ⟨p, hp⟩
    refine ⟨e.symm p, F.injective ?_⟩
    rw [preserves, e.apply_symm_apply]
    exact hp

private theorem negateLaurentCoordinate_C (k : Type) [Field k] (c : k) :
    negateLaurentCoordinate k (algebraMap k (LaurentSeries k) c) =
      algebraMap k (LaurentSeries k) c := by
  change IsFractionRing.ringEquivOfRingEquiv (negatePowerSeriesCoordinate k)
    (algebraMap (PowerSeries k) (LaurentSeries k) (PowerSeries.C c)) = _
  rw [IsFractionRing.ringEquivOfRingEquiv_algebraMap, negatePowerSeriesCoordinate_C]
  rfl

private theorem negateLaurentCoordinate_parameter (n : ℕ) :
    negateLaurentCoordinate (LaurentTower.Constants n) (LaurentTower.parameter n) =
      -LaurentTower.parameter n := by
  rw [LaurentTower.parameter, ← map_neg]
  apply (IsFractionRing.ringEquivOfRingEquiv_algebraMap
    (negatePowerSeriesCoordinate (LaurentTower.Constants n)) _).trans
  apply congrArg (algebraMap (PowerSeries (LaurentTower.Constants n)) (LaurentTower.Base n))
  change PowerSeries.rescale (-1 : LaurentTower.Constants n) PowerSeries.X = -PowerSeries.X
  exact PowerSeries.rescale_neg_one_X

private theorem negateLaurentCoordinate_quotient (n : ℕ) :
    negateLaurentCoordinate (LaurentTower.Constants n) (LaurentTower.quotient n) =
      -LaurentTower.quotient n := by
  have h := congrArg Inv.inv (LaurentTower.quotient_inverse n)
  rw [inv_inv] at h
  rw [h, map_inv₀, negateLaurentCoordinate_parameter, inv_neg]

/-- The chart variable (T) maps to minus the branch-zero orbit
coordinate, so the signed chart variable (v=-T) maps to that coordinate. -/
def signedChartCompletedBase {n : ℕ} (hn : 1 ≤ n) :
    LaurentTower.Base n ≃+* LaurentTower.Base n :=
  (negateLaurentCoordinate (LaurentTower.Constants n)).trans
    (originalOrbitBranchCompletedLaurentAlgEquiv hn).toRingEquiv

theorem signedChartCompletedBase_valuationIsEquiv {n : ℕ} (hn : 1 ≤ n) :
    (LaurentTower.baseValuation n).IsEquiv
      ((LaurentTower.baseValuation n).comap (signedChartCompletedBase hn).toRingHom) := by
  intro x y
  exact (negateLaurentCoordinate_isEquiv (LaurentTower.Constants n) x y).trans
    (originalOrbitBranchCompletedLaurentAlgEquiv_valuationIsEquiv hn _ _)

theorem signedChartCompletedBase_constant {n : ℕ} (hn : 1 ≤ n)
    (x : LaurentTower.Constants n) :
    signedChartCompletedBase hn (algebraMap (LaurentTower.Constants n) (LaurentTower.Base n) x) =
      algebraMap (LaurentTower.Constants n) (LaurentTower.Base n) x := by
  change originalOrbitBranchCompletedLaurentAlgEquiv hn
    (negateLaurentCoordinate (LaurentTower.Constants n) (algebraMap _ _ x)) = _
  rw [negateLaurentCoordinate_C]
  exact (originalOrbitBranchCompletedLaurentAlgEquiv hn).commutes x

theorem signedChartCompletedBase_quotient {n : ℕ} (hn : 1 ≤ n) :
    signedChartCompletedBase hn (LaurentTower.quotient n) = -originalBranchLaurentParameter hn := by
  change originalOrbitBranchCompletedLaurentAlgEquiv hn
    (negateLaurentCoordinate (LaurentTower.Constants n) (LaurentTower.quotient n)) = _
  rw [negateLaurentCoordinate_quotient]
  have hh : LaurentTower.quotient n =
      (HahnSeries.single (1 : ℤ) (1 : LaurentTower.Constants n))⁻¹ := by
    apply inv_injective
    rw [LaurentTower.quotient_inverse, inv_inv, LaurentTower.parameter]
    exact PowerSeries.coe_X
  rw [hh]
  exact originalOrbitBranchCompletedLaurentAlgEquiv_negativeInverse hn

/-- Transport the exact chart extension to the marked completion. The
normalized matching chooses the roots with positive corrections. -/
theorem signedChartCompletedTower_exists {n : ℕ} (hn : 1 ≤ n) :
    ∃ e : LaurentTower.Extension n ≃+* LaurentTower.Extension n,
      (∀ b, e (algebraMap (LaurentTower.Base n) (LaurentTower.Extension n) b) =
        algebraMap (LaurentTower.Base n) (LaurentTower.Extension n)
          (signedChartCompletedBase hn b)) ∧
      mapCoordinates e.toRingHom (LaurentTower.coordinates n) =
        (originalBranchNormalizedCompletedComparison hn).nearby := by
  let B := LaurentTower.Base n
  let D := LaurentTower.Extension n
  let r := originalBranchLaurentError hn
  let d := originalBranchNormalizedCompletedComparison hn
  let P := LaurentTower.PerturbedExtension n r
  let T := EquationTower.pole B n (LaurentTower.quotient n + r)
  let x := LaurentTower.coordinates n
  let y := LaurentTower.perturbedCoordinates n r
  let e := signedChartCompletedBase hn
  letI : Fintype (LaurentTower.FiniteConstants n) := Fintype.ofFinite _
  have hcard : Fintype.card (LaurentTower.FiniteConstants n) = q n := by
    rw [← Nat.card_eq_fintype_card]
    exact GaloisField.card 3 (2 * n + 1) (by omega)
  have he : e (LaurentTower.quotient n) = LaurentTower.quotient n + r :=
    (signedChartCompletedBase_quotient hn).trans (originalBranchLaurentError_parameter hn).symm
  have hT : T ^ (q n - 1) = algebraMap B P (e (LaurentTower.quotient n)) := by
    rw [he]
    exact EquationTower.pole_pow B n (LaurentTower.quotient n + r)
  obtain ⟨e₁, he₁⟩ := generating_towers_base_equiv_isomorphic B B e n
    (LaurentTower.quotient n) (LaurentTower.pole n) T x y (LaurentTower.equations n)
    (EquationTower.solution B n (LaurentTower.quotient n + r))
    (LaurentTower.quotient_equation n) hT (LaurentTower.generators n)
    (EquationTower.coordinates_generate B n (LaurentTower.quotient n + r))
    (LaurentTower.FiniteConstants n) (LaurentTower.finiteConstants n) hcard
  let e₀ : D ≃+* D := e₁.trans d.equiv.toRingEquiv
  have he₀ (b : B) : e₀ (algebraMap B D b) = algebraMap B D (e b) := by
    change d.equiv (e₁ (algebraMap B D b)) = _
    rw [he₁]
    exact d.equiv.commutes _
  have hq : (LaurentTower.pole n * d.unit) ^ (q n - 1) =
      (e₀ (LaurentTower.pole n)) ^ (q n - 1) := by
    rw [← map_pow, LaurentTower.quotient_equation, he₀, he]
    exact d.pole_eq
  obtain ⟨σ, hσ⟩ := LaurentTower.corrected_solution_automorphism_exists n r
    d.bounded_error d.unit d.unit_eq d.unit_near d.nearby d.solution d.close
    (e₀ (LaurentTower.pole n)) (mapCoordinates e₀.toRingHom x)
    (mapCoordinates_solution n (LaurentTower.pole n) x e₀.toRingHom (LaurentTower.equations n)) hq
  refine ⟨e₀.trans σ.symm.toRingEquiv, ?_, ?_⟩
  · intro b
    change σ.symm (e₀ (algebraMap B D b)) = _
    rw [he₀]
    exact σ.symm.commutes _
  · change mapCoordinates σ.symm.toRingEquiv.toRingHom (mapCoordinates e₀.toRingHom x) = d.nearby
    rw [← hσ]
    apply Coordinates.ext <;> exact σ.symm_apply_apply _

def signedChartCompletedTower {n : ℕ} (hn : 1 ≤ n) :
    LaurentTower.Extension n ≃+* LaurentTower.Extension n :=
  (signedChartCompletedTower_exists hn).choose

theorem signedChartCompletedTower_base {n : ℕ} (hn : 1 ≤ n) (b : LaurentTower.Base n) :
    signedChartCompletedTower hn (algebraMap (LaurentTower.Base n) (LaurentTower.Extension n) b) =
      algebraMap (LaurentTower.Base n) (LaurentTower.Extension n)
        (signedChartCompletedBase hn b) :=
  (signedChartCompletedTower_exists hn).choose_spec.1 b

theorem signedChartCompletedTower_coordinates {n : ℕ} (hn : 1 ≤ n) :
    mapCoordinates (signedChartCompletedTower hn).toRingHom (LaurentTower.coordinates n) =
      (originalBranchNormalizedCompletedComparison hn).nearby :=
  (signedChartCompletedTower_exists hn).choose_spec.2

/-- The chart tame coordinate lands at the exact normalized marked input. -/
theorem signedChartCompletedTower_input {n : ℕ} (hn : 1 ≤ n) :
    signedChartCompletedTower hn (LaurentTower.originalClusterS n) ^ (q n - 1) =
      algebraMap (LaurentTower.Base n) (LaurentTower.Extension n) (originalBranchLaurentParameter hn) := by
  have h : LaurentTower.originalClusterS n ^ (q n - 1) =
      -(algebraMap (LaurentTower.Base n) (LaurentTower.Extension n) (LaurentTower.quotient n)) := by
    rw [LaurentTower.originalClusterS, mul_pow, LaurentTower.originalClusterNativeDelta_spec,
      LaurentTower.quotient_equation, neg_one_mul]
  rw [← map_pow, h, map_neg, signedChartCompletedTower_base,
    signedChartCompletedBase_quotient, map_neg, neg_neg]

private theorem signedChartCompletedTower_constant {n : ℕ} (hn : 1 ≤ n)
    (a : LaurentTower.FiniteConstants n) :
    signedChartCompletedTower hn (LaurentTower.constantEmbedding n a) =
      LaurentTower.constantEmbedding n a := by
  have hc : signedChartCompletedBase hn (LaurentTower.finiteConstants n a) =
      LaurentTower.finiteConstants n a := by
    simpa only [LaurentSeries.algebraMap_apply, LaurentTower.finiteConstants, RingHom.comp_apply] using
      signedChartCompletedBase_constant hn
        (algebraMap (LaurentTower.FiniteConstants n) (LaurentTower.Constants n) a)
  change signedChartCompletedTower hn
    (algebraMap (LaurentTower.Base n) (LaurentTower.Extension n) (LaurentTower.finiteConstants n a)) = _
  rw [signedChartCompletedTower_base, hc]
  rfl

/-- Transport through the marked completion keeps every label of the
Borel quotient. -/
theorem signedChartCompletedTower_commutes {n : ℕ} (hn : 1 ≤ n)
    (g : LaurentTower.Extension n ≃ₐ[LaurentTower.Base n] LaurentTower.Extension n)
    (z : LaurentTower.Extension n) :
    signedChartCompletedTower hn (g z) = g (signedChartCompletedTower hn z) := by
  let B := LaurentTower.Base n
  let D := LaurentTower.Extension n
  let p := LaurentTower.automorphismParameters n g
  let e := signedChartCompletedTower hn
  let d := originalBranchNormalizedCompletedComparison hn
  let W := LaurentTower.wildAutomorphism n p.2.1 p.2.2.1 p.2.2.2
  let T := LaurentTower.tameAutomorphism n p.1
  let C := LaurentTower.constantEmbedding n
  let A := LaurentTower.coordinates n
  have hw : mapCoordinates W.toRingHom A = wild n (C p.2.1) (C p.2.2.1) (C p.2.2.2) A :=
    LaurentTower.wildAutomorphism_coordinates n _ _ _
  have ht : mapCoordinates T.toRingHom A = tame n (C p.1.val) A :=
    LaurentTower.tameAutomorphism_coordinates n _
  have hgc : mapCoordinates g.toRingHom A =
      wild n (C p.2.1) (C p.2.2.1) (C p.2.2.2) (tame n (C p.1.val) A) :=
    (LaurentTower.automorphismParameters_spec n g).symm
  have hTC (a : LaurentTower.FiniteConstants n) : T.toRingHom (C a) = C a :=
    LaurentTower.automorphism_constantEmbedding n T a
  have hdecomp : g = W.trans T := by
    apply LaurentTower.automorphism_eq_of_coordinates n
    change mapCoordinates g.toRingHom A = mapCoordinates T.toRingHom (mapCoordinates W.toRingHom A)
    rw [hgc, hw, mapCoordinates_wild, ht,
      hTC, hTC, hTC]
  have hwy : mapCoordinates W.toRingHom d.nearby =
      wild n (C p.2.1) (C p.2.2.1) (C p.2.2.2) d.nearby :=
    LaurentTower.corrected_wildAutomorphism n (originalBranchLaurentError hn) d.bounded_error
      d.unit d.unit_eq d.unit_near d.nearby d.solution d.close _ _ _
  have hty : mapCoordinates T.toRingHom d.nearby = tame n (C p.1.val) d.nearby :=
    LaurentTower.corrected_tameAutomorphism n (originalBranchLaurentError hn) d.bounded_error
      d.unit d.unit_eq d.unit_near d.nearby d.solution d.close _
  have hgy : mapCoordinates g.toRingHom d.nearby =
      wild n (C p.2.1) (C p.2.2.1) (C p.2.2.2) (tame n (C p.1.val) d.nearby) := by
    conv_lhs => rw [hdecomp]
    change mapCoordinates T.toRingHom (mapCoordinates W.toRingHom d.nearby) = _
    rw [hwy, mapCoordinates_wild, hty,
      hTC, hTC, hTC]
  have hC (a : LaurentTower.FiniteConstants n) : e.toRingHom (C a) = C a :=
    signedChartCompletedTower_constant hn a
  have hE : g.toRingEquiv.trans e = e.trans g.toRingEquiv := by
    apply base_equiv_coordinates_unique B B (signedChartCompletedBase hn) A (LaurentTower.generators n)
    · intro b
      change e (g (algebraMap B D b)) = _
      rw [g.commutes]
      exact signedChartCompletedTower_base hn b
    · intro b
      change g (e (algebraMap B D b)) = _
      rw [signedChartCompletedTower_base, g.commutes]
    · change mapCoordinates e.toRingHom (mapCoordinates g.toRingHom A) =
        mapCoordinates g.toRingHom (mapCoordinates e.toRingHom A)
      rw [hgc, mapCoordinates_wild, mapCoordinates_tame, hC, hC, hC, hC,
        show mapCoordinates e.toRingHom A = d.nearby from signedChartCompletedTower_coordinates hn, hgy]
  exact DFunLike.congr_fun hE z

/-- The chart embedding in the marked algebraic-closure point. -/
def signedChartTowerInLaurentClosure {n : ℕ} (hn : 1 ≤ n) :
    LaurentTower.Extension n →+* reeLaurentClosure n :=
  (algebraMap (LaurentTower.Extension n) (reeLaurentClosure n)).comp
    (signedChartCompletedTower hn).toRingHom

/-- The chart action and the original torsor use the same surjective
inertia quotient, including all wild and tame labels. -/
theorem signedChartTowerInLaurentClosure_inertia {n : ℕ} (hn : 1 ≤ n)
    (g : ReeLaurentAbsoluteGaloisGroup n) (x : LaurentTower.Extension n) :
    g (signedChartTowerInLaurentClosure hn x) =
      signedChartTowerInLaurentClosure hn
        (LaurentTower.borelGaloisEquiv n (reeLaurentInertiaQuotient n g) x) := by
  let E := LaurentTower.Extension n
  let K := reeLaurentClosure n
  let ρ := AlgEquiv.restrictNormalHom E g
  have hl : LaurentTower.borelGaloisEquiv n (reeLaurentInertiaQuotient n g) = ρ :=
    (LaurentTower.borelGaloisEquiv n).apply_symm_apply _
  change g (algebraMap E K (signedChartCompletedTower hn x)) =
    algebraMap E K (signedChartCompletedTower hn
      (LaurentTower.borelGaloisEquiv n (reeLaurentInertiaQuotient n g) x))
  rw [hl, signedChartCompletedTower_commutes]
  exact (AlgEquiv.restrictNormal_commutes g E _).symm

end Ree.RationalEquationField
