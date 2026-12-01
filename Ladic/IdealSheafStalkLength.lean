/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import Ladic.IdealSheafStalk
public import Ladic.MonogenicSchemeStalkAnnihilator

/-! Quotient lengths of the stalk ideals of a quasi-coherent ideal sheaf. -/
@[expose] public noncomputable section
namespace Ladic
open CategoryTheory AlgebraicGeometry
universe u

def idealSheafStalkQuotientLength {X : Scheme.{u}} (D : X.IdealSheafData) (z : X) : ℕ∞ :=
  Module.length (X.presheaf.stalk z) (X.presheaf.stalk z ⧸ idealSheafStalk D z)

theorem idealSheafStalkQuotientLength_eq_kaehler {X Y : Scheme.{u}}
    (D : X.IdealSheafData) (f : X ⟶ Y) (z : X)
    (h : idealSheafStalk D z = schemeStalkKaehlerAnnihilator f z) :
    idealSheafStalkQuotientLength D z = schemeStalkKaehlerAnnihilatorLength f z := by
  unfold idealSheafStalkQuotientLength schemeStalkKaehlerAnnihilatorLength
  rw [h]

end Ladic
