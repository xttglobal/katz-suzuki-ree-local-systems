/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import Ladic.EffectiveCartierDivisorData
public import Mathlib.RingTheory.Ideal.Operations

/-! Powers of Cartier ideals remain Cartier, with the powered local
equation. -/
@[expose] public noncomputable section
universe u
namespace Ladic
open CategoryTheory AlgebraicGeometry
set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true

theorem nativeIdealSheaf_power_principalChart {X : Scheme.{u}}
    (I : X.IdealSheafData) (U : X.affineOpens) (g : Γ(X, U.1))
    (hI : I.ideal U = Ideal.span {g}) (k : ℕ) :
    (I ^ k).ideal U = Ideal.span {g ^ k} := by
  simp only [Scheme.IdealSheafData.ideal_pow, Pi.pow_apply, hI,
    Ideal.span_singleton_pow]

theorem nativeCartierIdeal_power_regular {X : Scheme.{u}}
    (I : X.IdealSheafData) (hI : IsLocallyPrincipalRegularIdealSheaf I) (k : ℕ) :
    IsLocallyPrincipalRegularIdealSheaf (I ^ k) := by
  intro x
  obtain ⟨U, hx, g, hg, hspan⟩ := hI x
  exact ⟨U, hx, g ^ k, pow_mem hg k,
    nativeIdealSheaf_power_principalChart I U g hspan k⟩

def nativeEffectiveCartierPower {X : Scheme.{u}}
    (D : EffectiveCartierDivisorData X) (k : ℕ) : EffectiveCartierDivisorData X :=
  ⟨D.idealSheaf ^ k, nativeCartierIdeal_power_regular D.idealSheaf
    D.locally_principal_regular k⟩

end Ladic
