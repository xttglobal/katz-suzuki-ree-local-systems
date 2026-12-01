/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import ReeCriticalKernelScalars
import ReeSignedOriginCharacter

/-! Evaluate a chosen transition on the kernel of the marked Gross
inertia quotient. -/
noncomputable section
namespace Ree.LaurentTower
open Ree.RationalEquationField Ladic
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 550000

variable {n : ℕ} (hn : 1 ≤ n)
variable {L k : Type} [Field L] [CharP L 3] [IsAlgClosed L] [Field k] [CharP k 3]
    [Algebra (firstField n) L]
variable (ι : reeLaurentClosure n →+* L)
variable (v : Valuation L NNReal) [(firstCoordinateValuation n).HasExtension v]
variable (constants : k →+* L)
local notation "T" => ι.comp (signedChartTowerInLaurentClosure hn)
variable (ht : ∀ x : firstField n, ((ι.comp (signedChartTowerInLaurentClosure hn))) (x : Extension n) =
    algebraMap (firstField n) L x)
variable (g : ReeLaurentAbsoluteGaloisGroup n)
variable (σ : L ≃+* L) (he : ∀ x : reeLaurentClosure n, σ (ι x) = ι (g x))
variable (hker : reeLaurentInertiaQuotient n g = 1)
local notation "η" => signedChartTameMultiplier hn ι g
local notation "c" => embeddedCriticalCentre hn T
local notation "b" => geometryCriticalScales hn v constants T ht
local notation "z" => originalEmbeddedCriticalKummer hn v constants T ht
local notation "θ" => fun i => (T) (originalEmbeddedCriticalOrdinate hn T i)

include hker he in
/-- The kernel fixes each critical label, matches the two signs and
annuls each cubic increment of any chart transition packet. -/
theorem signedChartCriticalKernelScalar (i j : ReeCriticalLabel n) (transverse sheet : Bool)
    (d : ZMod 3)
    (hc : c i = (η : L) ^ a n * σ (c j))
    (hb : (b i : L) = (η : L) ^ a n * ((if transverse then (-1 : L) else 1) * σ (b j : L)))
    (hz : σ (z j) = if sheet then -((η ^ (a n * ((e n - 1) / 2)) : Lˣ).val * z i)
      else (η ^ (a n * ((e n - 1) / 2)) : Lˣ).val * z i)
    (hd : (θ) i - σ ((θ) j) = primeASConstant 3 (A := L) d) :
    i = j ∧ transverse = sheet ∧ d = 0 := by
  have hη : η = 1 := by
    unfold signedChartTameMultiplier
    rw [hker, inv_one]
    change Units.map _ (1 : (FiniteConstants n)ˣ) = 1
    exact map_one _
  have fixed (x : Extension n) : σ ((T) x) = (T) x := by
    simpa only [hker, map_one, AlgEquiv.one_apply] using
      signedChartTowerInCompleteField_inertia hn ι g σ he x
  apply originalCriticalKernelScalar hn v constants (T) ht σ fixed i j transverse sheet d _ _ _ hd
  · simpa only [hη, Units.val_one, one_pow, one_mul] using hc
  · simpa only [hη, Units.val_one, one_pow, one_mul] using hb
  · simpa only [hη, Units.val_one, one_pow, one_mul] using hz

end Ree.LaurentTower
