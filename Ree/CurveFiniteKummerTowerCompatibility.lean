/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import Ree.CurveFiniteKummerTowerInterface
public import Ree.CurveConstantKummerTower
import all Ree.CurveFiniteKummerTowerInterface
import all Ree.CurveCohomologySchemeInterface
import all Ladic.EllAdicFiniteTowerInterface

public section
open CategoryTheory AlgebraicGeometry AlgebraicGeometry.Scheme
namespace Ree.InfinityChart
open Ladic
variable {K : Type} [Field K] [CharP K 3] [IsAlgClosed K]

private theorem properCubicFiniteKummerTower_tateEquiv_heq_proof
    (n : ℕ) (s : K) (hs : s ≠ 0) (ℓ : ℕ) [Fact ℓ.Prime] (hℓ3 : ℓ ≠ 3) :
    HEq (properCubicFiniteKummerTower n s hs ℓ hℓ3).tateEquiv
      (properCubicConstantHOneLimitTorsionEquiv n s hs ℓ Fact.out hℓ3) := by rfl

theorem properCubicFiniteKummerTower_tateEquiv_heq
    (n : ℕ) (s : K) (hs : s ≠ 0) (ℓ : ℕ) [Fact ℓ.Prime] (hℓ3 : ℓ ≠ 3) :
    HEq (properCubicFiniteKummerTower n s hs ℓ hℓ3).tateEquiv
      (properCubicConstantHOneLimitTorsionEquiv n s hs ℓ Fact.out hℓ3) :=
  properCubicFiniteKummerTower_tateEquiv_heq_proof n s hs ℓ hℓ3

private theorem properCubicFiniteKummerTower_finiteEquiv_heq_proof
    (n : ℕ) (s : K) (hs : s ≠ 0) (ℓ : ℕ) [Fact ℓ.Prime] (hℓ3 : ℓ ≠ 3) (r : ℕ) :
    HEq ((properCubicFiniteKummerTower n s hs ℓ hℓ3).finiteEquiv r)
      (properCubicConstantKummerHOneTorsionEquiv n s hs ℓ Fact.out hℓ3 r) := by rfl

theorem properCubicFiniteKummerTower_finiteEquiv_heq
    (n : ℕ) (s : K) (hs : s ≠ 0) (ℓ : ℕ) [Fact ℓ.Prime] (hℓ3 : ℓ ≠ 3) (r : ℕ) :
    HEq ((properCubicFiniteKummerTower n s hs ℓ hℓ3).finiteEquiv r)
      (properCubicConstantKummerHOneTorsionEquiv n s hs ℓ Fact.out hℓ3 r) :=
  properCubicFiniteKummerTower_finiteEquiv_heq_proof n s hs ℓ hℓ3 r

end Ree.InfinityChart
