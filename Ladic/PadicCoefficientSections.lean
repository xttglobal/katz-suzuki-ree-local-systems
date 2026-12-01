/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import Ladic.PadicCoefficientTopology
public import Mathlib.Topology.ContinuousMap.Algebra

@[expose] public section
namespace Ladic
variable {U : Type*} [TopologicalSpace U]

def continuousMapCoefficientHom {K L : Type*} [CommRing K] [CommRing L]
    [TopologicalSpace K] [TopologicalSpace L] [IsTopologicalRing K] [IsTopologicalRing L]
    (φ : K →+* L) (hφ : Continuous φ) : C(U, K) →+* C(U, L) where
  toFun f := ⟨fun x => φ (f x), hφ.comp f.continuous⟩
  map_one' := by ext x; exact map_one φ
  map_mul' f g := by ext x; exact map_mul φ (f x) (g x)
  map_zero' := by ext x; exact map_zero φ
  map_add' f g := by ext x; exact map_add φ (f x) (g x)

variable (p : ℕ) [Fact p.Prime]

noncomputable def padicReductionSections (n : ℕ) : C(U, ℤ_[p]) →+* C(U, ZMod (p ^ n)) :=
  continuousMapCoefficientHom (PadicInt.toZModPow n) (continuous_padicReduction p n)

noncomputable def padicTransitionSections (m n : ℕ) (h : m ≤ n) :
    C(U, ZMod (p ^ n)) →+* C(U, ZMod (p ^ m)) :=
  continuousMapCoefficientHom (ZMod.castHom (pow_dvd_pow p h) _) continuous_of_discreteTopology

variable {R : Type*} [Ring R]
  (f : ∀ n, R →+* C(U, ZMod (p ^ n)))
  (hf : ∀ m n (h : m ≤ n), (padicTransitionSections p m n h).comp (f n) = f m)

noncomputable def padicSectionPointLift (x : U) : R →+* ℤ_[p] :=
  PadicInt.lift (f := fun n =>
    { toFun := fun r => f n r x
      map_one' := by simp
      map_mul' := by intros; simp
      map_zero' := by simp
      map_add' := by intros; simp }) (by
        intro m n h
        ext r
        exact congrArg (fun g : R →+* C(U, ZMod (p ^ m)) => g r x) (hf m n h))

theorem padicSectionPointLift_mod (x : U) (r : R) (n : ℕ) :
    PadicInt.toZModPow n (padicSectionPointLift p f hf x r) = f n r x :=
  RingHom.congr_fun (PadicInt.lift_spec _ n) r

noncomputable def padicSectionLift : R →+* C(U, ℤ_[p]) where
  toFun r := ⟨fun x => padicSectionPointLift p f hf x r,
    (continuous_padic_iff_reductions p _).mpr (fun n => by
      simpa only [padicSectionPointLift_mod] using (f n r).continuous)⟩
  map_one' := by ext x; exact map_one (padicSectionPointLift p f hf x)
  map_mul' r s := by ext x; exact map_mul (padicSectionPointLift p f hf x) r s
  map_zero' := by ext x; exact map_zero (padicSectionPointLift p f hf x)
  map_add' r s := by ext x; exact map_add (padicSectionPointLift p f hf x) r s

theorem padicSectionLift_spec (n : ℕ) :
    (padicReductionSections p n).comp (padicSectionLift p f hf) = f n := by
  ext r x
  exact padicSectionPointLift_mod p f hf x r n

theorem padicSectionLift_unique (g : R →+* C(U, ℤ_[p]))
    (hg : ∀ n, (padicReductionSections p n).comp g = f n) :
    g = padicSectionLift p f hf := by
  ext r x
  apply PadicInt.ext_of_toZModPow.mp
  intro n
  change PadicInt.toZModPow n (g r x) =
    PadicInt.toZModPow n (padicSectionPointLift p f hf x r)
  rw [padicSectionPointLift_mod]
  exact congrArg (fun k : R →+* C(U, ZMod (p ^ n)) => k r x) (hg n)

end Ladic
