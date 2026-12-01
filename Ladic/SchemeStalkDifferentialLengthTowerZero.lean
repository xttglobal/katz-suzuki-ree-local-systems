/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import Ladic.SchemeStalkDifferentialLength
public import Ladic.KaehlerUnramifiedBase

/-! A zero middle differential module identifies the full and upper
relative differential lengths of the composable ring or scheme maps. -/
@[expose] public noncomputable section
namespace Ladic
open CategoryTheory AlgebraicGeometry
universe u

set_option backward.isDefEq.respectTransparency false in
theorem arrowKaehler_length_comp_of_middle_zero {A B C : CommRingCat.{u}}
    (f : A ⟶ B) (g : B ⟶ C)
    (h : Module.length B (CommRingCat.KaehlerDifferential f) = 0) :
    Module.length C (CommRingCat.KaehlerDifferential (f ≫ g)) =
      Module.length C (CommRingCat.KaehlerDifferential g) := by
  letI := f.hom.toAlgebra
  letI := g.hom.toAlgebra
  letI := (f ≫ g).hom.toAlgebra
  letI : IsScalarTower A B C := IsScalarTower.of_algebraMap_eq' rfl
  letI : Algebra.FormallyUnramified A B := ⟨Module.length_eq_zero_iff.mp h⟩
  exact (kaehlerUnramifiedBaseEquiv A B C).length_eq

set_option backward.isDefEq.respectTransparency false in
theorem schemeStalkDifferentialLength_comp_of_middle_zero {X Y Z : Scheme.{u}}
    (f : X ⟶ Y) (g : Y ⟶ Z) (x : X)
    (h : schemeStalkDifferentialLength g (f x) = 0) :
    schemeStalkDifferentialLength (f ≫ g) x = schemeStalkDifferentialLength f x := by
  unfold schemeStalkDifferentialLength at h ⊢
  rw [Scheme.Hom.stalkMap_comp]
  exact arrowKaehler_length_comp_of_middle_zero (g.stalkMap (f x)) (f.stalkMap x) h

end Ladic
