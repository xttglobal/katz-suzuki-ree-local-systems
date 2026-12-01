/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Ladic.NativeProetaleOpenTerminalRestrictionSquare
import Ladic.NativeProetaleOpenInverseImageInjectives
import Ladic.NativeProetaleHomLiftCohomology
import Ladic.DerivedSectionsExactFunctorRestrictionSquare

/-! Higher section restriction square for the open scheme inverse image
and the original pro-etale chart object. -/
noncomputable section
namespace Ladic
open CategoryTheory Limits Opposite AlgebraicGeometry AlgebraicGeometry.Scheme
universe u
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true
variable {X Y : Scheme.{u}} (j : Y ⟶ X) [IsOpenImmersion j]

instance nativeLiteralOpenRestriction_additive :
    (nativeProetaleAbelianRestrictionFunctor (ProEt.mk j)).Additive where
  map_add := by intros; rfl

instance nativeLiteralOpenRestriction_preservesHomology :
    (nativeProetaleAbelianRestrictionFunctor (ProEt.mk j)).PreservesHomology := by
  exact nativeProetaleAbelianRestriction_preservesHomology (ProEt.mk j)

instance nativeLiteralOpenRestriction_preservesInjectiveObjects :
    (nativeProetaleAbelianRestrictionFunctor (ProEt.mk j)).PreservesInjectiveObjects where
  injective_obj {F} hF := by
    letI := hF
    exact Injective.of_iso ((nativeProetaleRestrictionInverseImageIso j).app F)
      (inferInstance : Injective ((proetaleAbInverseImage j).obj F))

 theorem nativeOpenTerminalSections_restriction_square :
    inverseImageTerminalSectionsMap (proetaleBaseChange j)
        (proetaleAbInverseImageAdjunction j) ≫
      Functor.whiskerRight (nativeProetaleRestrictionInverseImageIso j).hom
        ((sheafSections (ProEt.topology Y) Ab.{u+1}).obj
          (op ((proetaleBaseChange j).obj (ProEt.mk (𝟙 X))))) ≫
      (nativeOpenRestrictionBaseChangeChartSectionsIso j).hom =
    (sheafSections (ProEt.topology X) Ab.{u+1}).map
      (nativeProetaleObjectTerminalHom (ProEt.mk j)).op := by
  rw [← Category.assoc, nativeOpenInverseImageTerminalSections_restriction,
    nativeOpenRestrictionTerminalSections_square]

 def nativeOpenDerivedTerminalSections_restriction_square
    (n : ℕ) (F : Sheaf (ProEt.topology X) Ab.{u+1}) := by
  letI := nativeLiteralOpenRestriction_additive j
  letI := nativeLiteralOpenRestriction_preservesHomology j
  letI := nativeLiteralOpenRestriction_preservesInjectiveObjects j
  exact derivedSectionsExactFunctor_restriction_square
    (proetaleAbInverseImage j) (nativeProetaleAbelianRestrictionFunctor (ProEt.mk j))
    ((sheafSections (ProEt.topology X) Ab.{u+1}).obj (op (ProEt.mk (𝟙 X))))
    ((sheafSections (ProEt.topology Y) Ab.{u+1}).obj
      (op ((proetaleBaseChange j).obj (ProEt.mk (𝟙 X)))))
    ((sheafSections (ProEt.topology X) Ab.{u+1}).obj (op (ProEt.mk j)))
    (inverseImageTerminalSectionsMap (proetaleBaseChange j) (proetaleAbInverseImageAdjunction j))
    (nativeProetaleRestrictionInverseImageIso j).hom
    (nativeOpenRestrictionBaseChangeChartSectionsIso j)
    ((sheafSections (ProEt.topology X) Ab.{u+1}).map
      (nativeProetaleObjectTerminalHom (ProEt.mk j)).op)
    (nativeOpenTerminalSections_restriction_square j) n F

end Ladic
