/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import Ree.CurveFiniteKummerTowerInterface
public import Ladic.EllAdicHOneFiniteLimitInterface
public import Ladic.EllAdicKummerCoordinateData

/-! Composition of the separately proved H¹/limit comparison and curve
Kummer tower, with their exact coefficient coordinates. -/

public noncomputable section
open CategoryTheory AlgebraicGeometry AlgebraicGeometry.Scheme
namespace Ree.InfinityChart
open Ladic
variable {K : Type} [Field K] [CharP K 3] [IsAlgClosed K]
set_option backward.isDefEq.respectTransparency true
set_option backward.isDefEq.respectTransparency.types true
attribute [local irreducible] largeProetaleMultiplicativeGroup

private def properCubicKummerCoordinates
    (n : ℕ) (s : K) (hs : s ≠ 0) (ℓ : ℕ) [Fact ℓ.Prime] (hℓ3 : ℓ ≠ 3) :
    EllAdicKummerCoordinateData (properCubicScheme n s hs) ℓ where
  tateEquiv := (ellAdicHOneFiniteLimitEquiv (properCubicScheme n s hs) ℓ).trans
    (properCubicFiniteKummerTower n s hs ℓ hℓ3).tateEquiv
  finiteEquiv := (properCubicFiniteKummerTower n s hs ℓ hℓ3).finiteEquiv
  coordinate x r :=
    ((properCubicFiniteKummerTower n s hs ℓ hℓ3).coordinate
      (ellAdicHOneFiniteLimitEquiv (properCubicScheme n s hs) ℓ x) r).trans
      (congrArg ((properCubicFiniteKummerTower n s hs ℓ hℓ3).finiteEquiv r)
        (ellAdicHOneFiniteLimitEquiv_coordinate (properCubicScheme n s hs) ℓ x r))

/-- Exactly the previously proved cohomology comparison. -/
def properCubicEllAdicKummerTateEquiv
    (n : ℕ) (s : K) (hs : s ≠ 0) (ℓ : ℕ) [Fact ℓ.Prime] (hℓ3 : ℓ ≠ 3) :
    (properCubicScheme n s hs).EllAdicCohomology ℓ 1 ≃+
      additiveTorsionTate
        (Sheaf.H.{1,1} (largeProetaleMultiplicativeGroup (properCubicScheme n s hs)) 1) ℓ :=
  (properCubicKummerCoordinates n s hs ℓ hℓ3).tateEquiv

/-- The finite coefficient Kummer isomorphism, with the constant
coefficient diagram as its displayed source. -/
def properCubicFiniteKummerTorsionEquiv
    (n : ℕ) (s : K) (hs : s ≠ 0) (ℓ : ℕ) [Fact ℓ.Prime] (hℓ3 : ℓ ≠ 3) (r : ℕ) :
    ellAdicFiniteHOne (properCubicScheme n s hs) ℓ r ≃+
      additiveTorsionSubgroup
        (Sheaf.H.{1,1} (largeProetaleMultiplicativeGroup (properCubicScheme n s hs)) 1) (ℓ ^ r) :=
  (properCubicKummerCoordinates n s hs ℓ hℓ3).finiteEquiv r

/-- Its Tate coordinate is precisely finite Kummer applied to
coefficient reduction, not an independently chosen isomorphism. -/
private theorem properCubicEllAdicKummerTateEquiv_level_proof
    (n : ℕ) (s : K) (hs : s ≠ 0) (ℓ : ℕ) [Fact ℓ.Prime] (hℓ3 : ℓ ≠ 3)
    (x : (properCubicScheme n s hs).EllAdicCohomology ℓ 1) (r : ℕ) :
    (properCubicEllAdicKummerTateEquiv n s hs ℓ hℓ3 x).val r =
      properCubicFiniteKummerTorsionEquiv n s hs ℓ hℓ3 r
        (ellAdicHOneReduction (properCubicScheme n s hs) ℓ r x) :=
  (properCubicKummerCoordinates n s hs ℓ hℓ3).coordinate x r

theorem properCubicEllAdicKummerTateEquiv_level
    (n : ℕ) (s : K) (hs : s ≠ 0) (ℓ : ℕ) [Fact ℓ.Prime] (hℓ3 : ℓ ≠ 3)
    (x : (properCubicScheme n s hs).EllAdicCohomology ℓ 1) (r : ℕ) :
    (properCubicEllAdicKummerTateEquiv n s hs ℓ hℓ3 x).val r =
      properCubicFiniteKummerTorsionEquiv n s hs ℓ hℓ3 r
        (ellAdicHOneReduction (properCubicScheme n s hs) ℓ r x) :=
  properCubicEllAdicKummerTateEquiv_level_proof n s hs ℓ hℓ3 x r

end Ree.InfinityChart
