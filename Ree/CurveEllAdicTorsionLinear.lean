/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import Ree.CurveEllAdicKummerInterface
public import Ladic.AdditiveTorsionTateLinear
public import Ladic.EllAdicFiniteReductionScalars

/-! The proper-curve Kummer and geometric Picard comparisons are linear over
the p-adic integers for constructed scalar actions. -/

@[expose] public noncomputable section
open CategoryTheory AlgebraicGeometry AlgebraicGeometry.Scheme
namespace Ree.InfinityChart
open Ladic
variable {K : Type} [Field K] [CharP K 3] [IsAlgClosed K]
set_option backward.isDefEq.respectTransparency true
set_option backward.isDefEq.respectTransparency.types true
attribute [local irreducible] largeProetaleMultiplicativeGroup

/-- Each Tate coordinate is the proved finite-level Kummer equivalence. -/
theorem properCubicEllAdicHOneTorsionEquiv_level
    (n : ℕ) (s : K) (hs : s ≠ 0) (ℓ : ℕ) [Fact ℓ.Prime] (hℓ3 : ℓ ≠ 3)
    (x : (properCubicScheme n s hs).EllAdicCohomology ℓ 1) (r : ℕ) :
    (properCubicEllAdicKummerTateEquiv n s hs ℓ hℓ3 x).val r =
      properCubicFiniteKummerTorsionEquiv n s hs ℓ hℓ3 r
        (ellAdicHOneReduction (properCubicScheme n s hs) ℓ r x) :=
  properCubicEllAdicKummerTateEquiv_level n s hs ℓ hℓ3 x r

/-- The additive Kummer comparison preserves the p-adic action. -/
def properCubicEllAdicHOneTorsionLinearEquiv
    (n : ℕ) (s : K) (hs : s ≠ 0) (ℓ : ℕ) [Fact ℓ.Prime] (hℓ3 : ℓ ≠ 3) :
    (properCubicScheme n s hs).EllAdicCohomology ℓ 1 ≃ₗ[ℤ_[ℓ]]
      additiveTorsionTate
        (Sheaf.H.{1, 1} (largeProetaleMultiplicativeGroup (properCubicScheme n s hs)) 1) ℓ where
  __ := properCubicEllAdicKummerTateEquiv n s hs ℓ hℓ3
  map_smul' a x := by
    apply Subtype.ext
    funext r
    let e := properCubicFiniteKummerTorsionEquiv n s hs ℓ hℓ3 r
    let d := ellAdicHOneReduction (properCubicScheme n s hs) ℓ r
    have hd : d (a • x) = (PadicInt.toZModPow r a) • d x :=
      ellAdicHOneReduction_smul (properCubicScheme n s hs) ℓ r a x
    exact (properCubicEllAdicHOneTorsionEquiv_level n s hs ℓ hℓ3 (a • x) r).trans
      ((congrArg e hd).trans
        ((ZMod.map_smul e (PadicInt.toZModPow r a) (d x)).trans
          ((congrArg (fun z => (PadicInt.toZModPow r a) • z)
            (properCubicEllAdicHOneTorsionEquiv_level n s hs ℓ hℓ3 x r).symm).trans
              (additiveTorsionTate_smul_coordinate _ ℓ a
                (properCubicEllAdicKummerTateEquiv n s hs ℓ hℓ3 x) r).symm)))

theorem properCubicEllAdicHOneTorsionLinearEquiv_toAddEquiv
    (n : ℕ) (s : K) (hs : s ≠ 0) (ℓ : ℕ) [Fact ℓ.Prime] (hℓ3 : ℓ ≠ 3) :
    (properCubicEllAdicHOneTorsionLinearEquiv n s hs ℓ hℓ3).toAddEquiv =
      properCubicEllAdicKummerTateEquiv n s hs ℓ hℓ3 := rfl

end Ree.InfinityChart
