/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import Ladic.KummerSheafExact
public import Ree.ReeCurveGluing
public import Mathlib.Algebra.CharP.Basic

@[expose] public noncomputable section
open CategoryTheory AlgebraicGeometry AlgebraicGeometry.Scheme
universe u
namespace Ladic

/-- A prime power prime to three is invertible on every scheme over a
characteristic-three field. The unit is mapped from the base field
through the structure morphism on global sections. -/
theorem primePower_isUnit_globalSections_of_charThree
    {K : Type u} [Field K] [CharP K 3] {X : Scheme.{u}}
    (f : X ⟶ Spec (.of K)) (ℓ : ℕ) (hℓ : ℓ.Prime) (hℓ3 : ℓ ≠ 3) (r : ℕ) :
    IsUnit ((ℓ ^ r : ℕ) : Γ(X, ⊤)) := by
  let c : K →+* Γ(X, ⊤) := ((Scheme.ΓSpecIso (.of K)).inv ≫ f.appTop).hom
  have hℓK : (ℓ : K) ≠ 0 := CharP.cast_ne_zero_of_ne_of_prime K hℓ hℓ3.symm
  have hu : IsUnit ((ℓ ^ r : ℕ) : K) := by
    apply isUnit_iff_ne_zero.mpr
    rw [Nat.cast_pow]
    exact pow_ne_zero r hℓK
  simpa only [map_natCast] using hu.map c

end Ladic

namespace Ree.InfinityChart
open Ladic
set_option backward.isDefEq.respectTransparency true
set_option backward.isDefEq.respectTransparency.types true
attribute [local irreducible] proetaleKummerSequence
variable {K : Type} [Field K] [CharP K 3]

/-- The Kummer sequence on the glued auxiliary curve is short exact for
every ℓ-power exponent, with ℓ prime and ℓ ≠ 3. All invertibility conditions
come from the curve's constructed characteristic-three structure. -/
theorem properCubicKummerPrimePower_shortExact
    (n : ℕ) (s : K) (hs : s ≠ 0)
    (ℓ : ℕ) (hℓ : ℓ.Prime) (hℓ3 : ℓ ≠ 3) (r : ℕ) :
    (proetaleKummerSequence (gluedCurve n s hs) (ℓ ^ r)).ShortExact :=
  proetaleKummerSequence_shortExact (gluedCurve n s hs) (ℓ ^ r)
    (pow_pos hℓ.pos r)
    (primePower_isUnit_globalSections_of_charThree
      (gluedStructure n s hs) ℓ hℓ hℓ3 r)

/-- The same sequence on the affine cubic chart. -/
theorem affineCubicKummerPrimePower_shortExact
    (n : ℕ) (s : K) (ℓ : ℕ) (hℓ : ℓ.Prime) (hℓ3 : ℓ ≠ 3) (r : ℕ) :
    (proetaleKummerSequence (quadraticLocalCurve n s) (ℓ ^ r)).ShortExact :=
  proetaleKummerSequence_shortExact (quadraticLocalCurve n s) (ℓ ^ r)
    (pow_pos hℓ.pos r)
    (primePower_isUnit_globalSections_of_charThree
      (quadraticLocalCurveStructure n s) ℓ hℓ hℓ3 r)

end Ree.InfinityChart
