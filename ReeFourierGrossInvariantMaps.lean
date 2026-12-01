/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import ReeFourierGrossIntegrationInvariance
import ReeFourierGrossTotalCoordinates

/-! The coordinate maps from the original relative torsors are invariant
under the semilinear action on the common overlap. -/

noncomputable section
namespace Ree.FourierGrossStalk
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry Ladic Polynomial
open Ree.InfinityChart
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 350000

variable {F K : Type} [Field F] [CharP F 3] [Field K] [CharP K 3] [Algebra F K]
variable (n : ℕ) (s η : Kˣ) (σ : K ≃+* K)
variable (hs : σ (s : K) = ((η * s : Kˣ) : K)) (hη : η ^ (q n - 1) = 1)

private abbrev A := LaurentPolynomial (LaurentPolynomial F)
private abbrev L := LaurentPolynomial K
private abbrev O := OverlapAlgebra n (s : K)
private abbrev ι := originalFourierProperOverlapQuotientRingHom n s
private abbrev α := overlapInertiaRingMap n s η σ hs hη

abbrev originalOverlapQuadraticTotalRingMap :=
  (overlapQuadraticRingMap n s).comp (localQuadraticTotalRingMap (F := F) n s)

abbrev originalOverlapCubicTotalRingMap :=
  (overlapCubicRingMap n s).comp (localCubicTotalRingMap (F := F) n s)

private theorem fixedAdjoinRoot {A B : Type} [CommRing A] [CommRing B]
    (p : A[X]) (f : AdjoinRoot p →+* B) (σ : B →+* B) (φ : A →+* B) (root : B)
    (hC : ∀ z, f (AdjoinRoot.of p z) = φ z) (hX : f (AdjoinRoot.root p) = root)
    (hf : σ.comp φ = φ) (hr : σ root = root) : σ.comp f = f := by
  apply AdjoinRoot.ringHom_ext
  · apply RingHom.ext
    intro z
    change σ (f (AdjoinRoot.of p z)) = f (AdjoinRoot.of p z)
    rw [hC]
    exact RingHom.congr_fun hf z
  · change σ (f (AdjoinRoot.root p)) = f (AdjoinRoot.root p)
    rw [hX, hr]

theorem originalOverlapQuadraticTotalRingMap_fixed
    (fixedF : ∀ x : F, σ (algebraMap F K x) = algebraMap F K x) :
    (α n s η σ hs hη).comp (originalOverlapQuadraticTotalRingMap (F := F) n s) =
      originalOverlapQuadraticTotalRingMap (F := F) n s := by
  let a := quadraticParameter (F := F) n
  let Q := QuadraticKummerAlgebra (a : A (F := F))
  let g := localQuadraticTotalRingMap (F := F) n s
  let f := overlapQuadraticRingMap n s
  let w := (ι n s) (LaurentPolynomial.T 1)
  let x := affineToOverlapAlg n (s : K) (quadraticLocalCurveX n (s : K))
  let m := (e n - 1) / 2
  have hbase (z : A (F := F)) :
      f (g (algebraMap (A (F := F)) Q z)) = (ι n s) (localIntegrationMap (F := F) n s z) :=
    (congrArg f (localQuadraticTotalRingMap_base (F := F) n s z)).trans
      (overlapQuadraticRingMap_base n s _)
  have hroot : f (g (quadraticKummerGenerator (a : A (F := F)))) = x * w ^ m := by
    have hx : f (quadraticKummerGenerator (↑(localQ s) : L (K := K))) = x :=
      overlapQuadraticRingMap_root n s
    have hw : f (algebraMap (L (K := K)) (OriginalLocalFourierQuadraticLaurentAlgebra s)
        (↑(localR (K := K) n) : L (K := K))) = w ^ m := by
      rw [show f = overlapQuadraticRingMap n s from rfl, overlapQuadraticRingMap_base]
      change (ι n s) ((LaurentPolynomial.T 1) ^ m) = _
      exact map_pow (ι n s) _ _
    calc
      _ = f (algebraMap (L (K := K)) (OriginalLocalFourierQuadraticLaurentAlgebra s)
          (↑(localR (K := K) n) : L (K := K))) *
          f (quadraticKummerGenerator (localQ s : L (K := K))) :=
        (congrArg f (localQuadraticTotalRingMap_root (F := F) n s)).trans (map_mul f _ _)
      _ = _ := by rw [hw, hx, mul_comm]
  exact fixedAdjoinRoot (quadraticKummerPolynomial (a : A (F := F))) (f.comp g)
    (α n s η σ hs hη) ((ι n s).comp (localIntegrationMap (F := F) n s)) (x * w ^ m)
    hbase hroot (invariantIntegration n s η σ hs hη fixedF)
    (overlapInertia_originalGenerators n s η σ hs hη).2.1

theorem originalOverlapCubicTotalRingMap_fixed
    (fixedF : ∀ x : F, σ (algebraMap F K x) = algebraMap F K x) :
    (α n s η σ hs hη).comp (originalOverlapCubicTotalRingMap (F := F) n s) =
      originalOverlapCubicTotalRingMap (F := F) n s := by
  let a := cubicParameter (F := F) n
  let Y := PrimeASAlgebra 3 a
  let g := localCubicTotalRingMap (F := F) n s
  let f := overlapCubicRingMap n s
  let y := affineToOverlapAlg n (s : K) (quadraticLocalCurveY n (s : K))
  have hbase (z : A (F := F)) :
      f (g (algebraMap (A (F := F)) Y z)) = (ι n s) (localIntegrationMap (F := F) n s z) :=
    (congrArg f (localCubicTotalRingMap_base (F := F) n s z)).trans
      (overlapCubicRingMap_base n s _)
  have hroot : f (g (primeASGenerator 3 a)) = y :=
    (congrArg f (localCubicTotalRingMap_root (F := F) n s)).trans (overlapCubicRingMap_root n s)
  exact fixedAdjoinRoot (primeASPolynomial 3 a) (f.comp g)
    (α n s η σ hs hη) ((ι n s).comp (localIntegrationMap (F := F) n s)) y
    hbase hroot (invariantIntegration n s η σ hs hη fixedF)
    (overlapInertia_originalGenerators n s η σ hs hη).2.2

end Ree.FourierGrossStalk
