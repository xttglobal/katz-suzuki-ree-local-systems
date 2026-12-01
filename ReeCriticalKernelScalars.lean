/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import ReePureTransitionPacket

/-! The exact scalar certificates force a trivial projected critical
action for every automorphism over the original signed tower. -/
noncomputable section
namespace Ree.LaurentTower
open Ladic Polynomial
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 550000

private theorem signValue_injective {L : Type} [Field L] [CharP L 3] {x : L} (hx : x ≠ 0) :
    Function.Injective (fun sign : Bool => if sign then -x else x) := by
  letI : Fact (2 < 3) := ⟨by decide⟩
  have hN : -x ≠ x := by
    intro h
    apply (CharP.neg_one_ne_one (R := L) 3)
    apply mul_right_cancel₀ hx
    simpa only [neg_mul, one_mul] using h
  intro s t h
  cases s <;> cases t
  · rfl
  · exact (hN h.symm).elim
  · exact (hN h).elim
  · rfl

variable {n : ℕ} (hn : 1 ≤ n)
variable {L k : Type} [Field L] [CharP L 3] [IsAlgClosed L] [Field k] [CharP k 3]
    [Algebra (firstField n) L]
variable (v : Valuation L NNReal) [(firstCoordinateValuation n).HasExtension v]
variable (constants : k →+* L) (tower : Extension n →+* L)
variable (ht : ∀ x : firstField n, tower (x : Extension n) = algebraMap (firstField n) L x)
variable (σ : L ≃+* L)

local notation "s" => tower (originalClusterS n)
local notation "c" => embeddedCriticalCentre hn tower
local notation "b" => geometryCriticalScales hn v constants tower ht
local notation "z" => originalEmbeddedCriticalKummer hn v constants tower ht
local notation "θ" => fun i => tower (originalEmbeddedCriticalOrdinate hn tower i)

/-- For the chart scalar equations, an automorphism in the tower kernel
fixes each critical index, makes both signs the same, and has no cubic
increment. -/
theorem originalCriticalKernelScalar (hfix : ∀ x : Extension n, σ (tower x) = tower x) (i j : ReeCriticalLabel n) (transverse sheet : Bool)
    (d : ZMod 3)
    (hc : c i = σ (c j))
    (hb : (b i : L) = (if transverse then (-1 : L) else 1) * σ (b j : L))
    (hz : σ (z j) = if sheet then -(z i) else z i)
    (hd : (θ) i - σ ((θ) j) = primeASConstant 3 (A := L) d) :
    i = j ∧ transverse = sheet ∧ d = 0 := by
  have hab : i = j := embeddedCriticalCentre_injective hn tower (hc.trans (hfix _))
  subst j
  refine ⟨rfl, ?_, ?_⟩
  · have hcnz : c i ≠ 0 := by
      have hv : v (c i) = 1 := by
        change v (tower (originalExactCriticalCenter hn i.1 i.2 : Extension n)) = 1
        rw [ht]
        exact (Valuation.HasExtension.val_map_eq_one_iff (firstCoordinateValuation n) v _).mpr
          (originalExactCriticalCenter_value hn i.1 i.2)
      intro h
      rw [h, map_zero] at hv
      exact zero_ne_one hv
    have hznz : z i ≠ 0 := by
      have he := originalEmbeddedCriticalKummer_square hn v constants tower ht i
      intro h
      rw [h, zero_pow (by decide : 2 ≠ 0)] at he
      exact (mul_ne_zero (reeExactPoleUnit v tower ht).ne_zero hcnz) he.symm
    have hbs : (b i : L) =
        (if transverse then -(σ (b i : L)) else σ (b i : L)) := by
      cases transverse <;> simpa only [Bool.false_eq_true, ↓reduceIte, neg_mul, one_mul] using hb
    have kb := signValue_injective (x := (b i : L)) (b i).ne_zero
    have kz := signValue_injective (x := z i) hznz
    rcases originalEmbeddedCriticalKernelSignMatch hn v constants tower ht i σ hfix with ⟨hb₀, hz₀⟩ | ⟨hb₀, hz₀⟩
    · rw [hb₀] at hbs
      have ht₀ : transverse = false := kb hbs.symm
      have hs₀ : sheet = false := kz (hz₀.symm.trans hz).symm
      exact ht₀.trans hs₀.symm
    · rw [hb₀] at hbs
      have ht₀ : transverse = true := by
        apply kb
        cases transverse
        · exact hbs
        · rfl
      have hs₀ : sheet = true := kz (hz₀.symm.trans hz).symm
      exact ht₀.trans hs₀.symm
  · letI : Fact (Nat.Prime 3) := ⟨by decide⟩
    rw [hfix _, sub_self] at hd
    exact (primeASConstant 3 (A := L)).injective (hd.symm.trans (map_zero _).symm)

end Ree.LaurentTower
