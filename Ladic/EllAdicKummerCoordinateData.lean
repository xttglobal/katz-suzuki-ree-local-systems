/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import Ladic.KummerSheafExact
public import Ladic.EllAdicFiniteReductionInterface
public import Ladic.AdditiveTorsionTower

/-! The Kummer equivalences and their finite-coordinate identity, packaged
together so equality of the underlying scheme transports them coherently. -/

@[expose] public noncomputable section
universe u
namespace Ladic
open CategoryTheory AlgebraicGeometry AlgebraicGeometry.Scheme

structure EllAdicKummerCoordinateData (X : Scheme.{u}) (p : ℕ) [Fact p.Prime] where
  tateEquiv : X.EllAdicCohomology p 1 ≃+
    additiveTorsionTate (Sheaf.H.{u+1,u+1} (largeProetaleMultiplicativeGroup X) 1) p
  finiteEquiv : ∀ r, ellAdicFiniteHOne X p r ≃+
    additiveTorsionSubgroup (Sheaf.H.{u+1,u+1} (largeProetaleMultiplicativeGroup X) 1) (p ^ r)
  coordinate : ∀ x r, (tateEquiv x).val r = finiteEquiv r (ellAdicHOneReduction X p r x)

def EllAdicKummerCoordinateData.transport {X Y : Scheme.{u}} (h : X = Y)
    (p : ℕ) [Fact p.Prime] (d : EllAdicKummerCoordinateData X p) :
    EllAdicKummerCoordinateData Y p := h ▸ d

end Ladic
