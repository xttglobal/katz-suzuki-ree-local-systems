/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import Ladic.KummerGlobalUnits
public import Ladic.KummerPrimePower
public import Ree.CurveGlobalFunctions

/-!
For the proper auxiliary curve over an algebraically closed field, the
Kummer inclusion embeds H¹(μ_{ℓ^r}) as the ℓ^r-torsion in H¹(Gm). The
global-unit term vanishes by the proved structural global-functions
calculation and existence of roots in the base field. These groups are
Mathlib's pro-etale `Sheaf.H`.

This is the classical Kummer long-exact-sequence argument (Stacks 03PK),
specialized to the constructed curve.
-/

@[expose] public noncomputable section
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry
namespace Ree.InfinityChart
open Ladic
set_option backward.isDefEq.respectTransparency true
set_option backward.isDefEq.respectTransparency.types true
attribute [local irreducible] largeProetaleMultiplicativeGroup
  largeProetaleMultiplicativePower largeProetaleRootsOfUnity
variable {K : Type} [Field K] [CharP K 3]

/-- The root-of-unity H¹ map is injective: the preceding Kummer boundary
vanishes because every structural global unit has an nth root. -/
theorem properCubicKummerPrimePowerHOne_injective [IsAlgClosed K]
    (n : ℕ) (s : K) (hs : s ≠ 0)
    (ℓ : ℕ) (hℓ : ℓ.Prime) (hℓ3 : ℓ ≠ 3) (r : ℕ) :
    Function.Injective (Sheaf.H.map.{1, 1}
      (kernel.ι (largeProetaleMultiplicativePower (gluedCurve n s hs) (ℓ ^ r))) 1) :=
  proetaleKummerHOne_injective_of_global_roots (gluedCurve n s hs) (ℓ ^ r)
    (pow_pos hℓ.pos r)
    (primePower_isUnit_globalSections_of_charThree
      (gluedStructure n s hs) ℓ hℓ hℓ3 r)
    (gluedCurve_globalUnits_exists_pow n s hs (ℓ ^ r) (pow_pos hℓ.pos r))

/-- Exact identification of the image as the prime-power torsion; this
part does not need algebraic closedness of the base field. -/
theorem properCubicKummerPrimePowerHOne_image_iff
    (n : ℕ) (s : K) (hs : s ≠ 0)
    (ℓ : ℕ) (hℓ : ℓ.Prime) (hℓ3 : ℓ ≠ 3) (r : ℕ)
    (x : Sheaf.H.{1, 1} (largeProetaleMultiplicativeGroup (gluedCurve n s hs)) 1) :
    (∃ y, Sheaf.H.map.{1, 1}
      (kernel.ι (largeProetaleMultiplicativePower (gluedCurve n s hs) (ℓ ^ r))) 1 y = x) ↔
        (ℓ ^ r) • x = 0 :=
  proetaleKummerHOne_mem_image_iff (gluedCurve n s hs) (ℓ ^ r)
    (pow_pos hℓ.pos r)
    (primePower_isUnit_globalSections_of_charThree
      (gluedStructure n s hs) ℓ hℓ hℓ3 r) x

/-- Every prime-power torsion class has a unique root-of-unity cohomology
preimage under the Kummer inclusion. -/
theorem properCubicKummerPrimePowerHOne_unique_preimage [IsAlgClosed K]
    (n : ℕ) (s : K) (hs : s ≠ 0)
    (ℓ : ℕ) (hℓ : ℓ.Prime) (hℓ3 : ℓ ≠ 3) (r : ℕ)
    (x : Sheaf.H.{1, 1} (largeProetaleMultiplicativeGroup (gluedCurve n s hs)) 1)
    (hx : (ℓ ^ r) • x = 0) :
    ∃! y, Sheaf.H.map.{1, 1}
      (kernel.ι (largeProetaleMultiplicativePower (gluedCurve n s hs) (ℓ ^ r))) 1 y = x := by
  obtain ⟨y, hy⟩ := (properCubicKummerPrimePowerHOne_image_iff n s hs ℓ hℓ hℓ3 r x).mpr hx
  refine ⟨y, hy, ?_⟩
  intro z hz
  exact properCubicKummerPrimePowerHOne_injective n s hs ℓ hℓ hℓ3 r (hz.trans hy.symm)

end Ree.InfinityChart
