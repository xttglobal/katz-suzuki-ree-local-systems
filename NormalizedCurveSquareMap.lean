/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Mathlib.AlgebraicGeometry.Normalization
import Mathlib.AlgebraicGeometry.Pullbacks

/-! Functoriality of relative normalization for a commutative square
with an arbitrary map between the two base schemes. -/
noncomputable section
namespace Katz.NormalizedCurve
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
set_option backward.isDefEq.respectTransparency false
variable {X X' Y Y' : Scheme} (f : X ⟶ Y) (g : X' ⟶ Y')
    [QuasiCompact f] [QuasiSeparated f] [QuasiCompact g] [QuasiSeparated g]
    (a : X ⟶ X') (b : Y ⟶ Y') (h : a ≫ g = f ≫ b)

private abbrev intermediate := pullback b g.fromNormalization
private def squareLift : X ⟶ intermediate g b :=
  pullback.lift f (a ≫ g.toNormalization) (by rw [Category.assoc, g.toNormalization_fromNormalization, h])

def mapSquare : f.normalization ⟶ g.normalization :=
  f.normalizationDesc (squareLift f g a b h) (pullback.fst b g.fromNormalization)
    (pullback.lift_fst ..).symm ≫ pullback.snd b g.fromNormalization

@[reassoc] theorem mapSquare_generic : f.toNormalization ≫ mapSquare f g a b h = a ≫ g.toNormalization := by
  unfold mapSquare
  rw [← Category.assoc, f.toNormalization_normalizationDesc, squareLift, pullback.lift_snd]

@[reassoc] theorem mapSquare_base : mapSquare f g a b h ≫ g.fromNormalization = f.fromNormalization ≫ b := by
  unfold mapSquare
  rw [Category.assoc, ← pullback.condition, ← Category.assoc, f.normalizationDesc_comp]

end Katz.NormalizedCurve
