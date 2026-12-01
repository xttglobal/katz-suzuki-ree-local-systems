/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import Ladic.LocalMapRamificationLength
public import Mathlib.AlgebraicGeometry.AffineScheme
public import Mathlib.AlgebraicGeometry.OpenImmersion

/-! Intrinsic ramification indices of scheme stalk maps, invariance
under open charts, and the affine prime formula. -/

@[expose] public noncomputable section
namespace Ladic
open CategoryTheory AlgebraicGeometry
universe u
variable {X Y U V : Scheme.{u}}

def schemeStalkRamificationIndex (f : X ⟶ Y) (x : X) : ℕ :=
  (ringMapFiberLength (f.stalkMap x).hom).toNat

theorem schemeStalkRamificationIndex_precomp_open (i : U ⟶ X) [IsOpenImmersion i]
    (f : X ⟶ Y) (x : U) :
    schemeStalkRamificationIndex f (i x) = schemeStalkRamificationIndex (i ≫ f) x := by
  haveI : IsIso (i.stalkMap x) :=
    (IsOpenImmersion.iff_isIso_stalkMap.mp ‹IsOpenImmersion i›).2 x
  exact congrArg ENat.toNat (arrowFiberLength_eq
    (Arrow.isoMk' (f.stalkMap (i x)) ((i ≫ f).stalkMap x)
      (Iso.refl _) (asIso (i.stalkMap x)) (by simp [Scheme.Hom.stalkMap_comp])))

set_option backward.isDefEq.respectTransparency false in
theorem schemeStalkRamificationIndex_postcomp_open (f : U ⟶ V)
    (j : V ⟶ Y) [IsOpenImmersion j] (x : U) :
    schemeStalkRamificationIndex (f ≫ j) x = schemeStalkRamificationIndex f x := by
  haveI : IsIso (j.stalkMap (f x)) :=
    (IsOpenImmersion.iff_isIso_stalkMap.mp ‹IsOpenImmersion j›).2 (f x)
  exact congrArg ENat.toNat (arrowFiberLength_eq
    (Arrow.isoMk' ((f ≫ j).stalkMap x) (f.stalkMap x)
      (asIso (j.stalkMap (f x))) (Iso.refl _) (by simp [Scheme.Hom.stalkMap_comp])))

theorem schemeStalkRamificationIndex_chart (f : X ⟶ Y) (g : U ⟶ V)
    (i : U ⟶ X) (j : V ⟶ Y) [IsOpenImmersion i] [IsOpenImmersion j]
    (h : i ≫ f = g ≫ j) (x : U) :
    schemeStalkRamificationIndex f (i x) = schemeStalkRamificationIndex g x := by
  rw [schemeStalkRamificationIndex_precomp_open i f x, h,
    schemeStalkRamificationIndex_postcomp_open g j x]

theorem schemeStalkRamificationIndex_Spec {A B : CommRingCat.{u}}
    (f : A ⟶ B) (p : PrimeSpectrum B) :
    schemeStalkRamificationIndex (Spec.map f) p =
      letI := f.hom.toAlgebra
      p.asIdeal.ramificationIdx A := by
  letI := f.hom.toAlgebra
  exact (congrArg ENat.toNat (arrowFiberLength_eq (Scheme.arrowStalkMapSpecIso f p))).trans
    (localMapFiberLength_ramification p.asIdeal)

end Ladic
