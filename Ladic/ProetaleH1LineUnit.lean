/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import Ladic.ProetaleH1LineTensor

@[expose] public noncomputable section
universe u v
namespace Ladic
open CategoryTheory AlgebraicGeometry
set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true

/-- The structural unit module is locally a rank-one free module. -/
def moduleUnitLineTrivializations
    {C : Type (max u v)} [Category.{v} C] {J : GrothendieckTopology C}
    (R : Sheaf J CommRingCat.{max u v}) :
    ModuleLineTrivializationData R (SheafOfModules.unit (frameCoefficientRing R)) where
  I := C
  X U := U
  coversTop U := by
    apply J.superset_covering _ (J.top_mem U)
    intro V f _
    exact ⟨V, ⟨𝟙 V⟩⟩
  trivialization _ := Iso.refl _

/-- The structural line attached to zero is the structural unit. The
proof uses tensor compatibility and classification, without imposing
additivity on the chosen injective representatives. -/
theorem proetaleH1AssociatedLineZero_nonempty (X : Scheme.{u}) :
    Nonempty (proetaleH1AssociatedLine X 0 ≅
      SheafOfModules.unit (frameCoefficientRing (largeProetaleStructureRing X))) := by
  let R : Sheaf (Scheme.ProEt.topology X) CommRingCat.{u + 1} := largeProetaleStructureRing X
  let M : SheafOfModules.{u + 1} (frameCoefficientRing R) := SheafOfModules.unit _
  obtain ⟨x, ⟨e⟩⟩ := proetaleH1AssociatedLine_exists_class X M
    (moduleUnitLineTrivializations.{u + 1, u} R)
  have hxx : x + x = x := proetaleH1AssociatedLine_class_eq_of_iso X (x + x) x
    ((proetaleH1AssociatedLineAddIso X x x).trans
      ((moduleTensorIso (R := R.obj)
        (M := proetaleH1AssociatedLine X x) (M' := M)
        (N := proetaleH1AssociatedLine X x) (N' := M) e e).trans
        ((moduleTensorLeftUnit (R := R.obj) M).trans e.symm)))
  have hx : x = 0 := add_left_cancel (hxx.trans (add_zero x).symm)
  subst x
  exact ⟨e⟩

/-- A structural associated line is trivial exactly for the zero H1 class. -/
theorem proetaleH1AssociatedLine_trivial_iff (X : Scheme.{u})
    (x : Sheaf.H.{u + 1, u + 1} (largeProetaleMultiplicativeGroup X) 1) :
    Nonempty (proetaleH1AssociatedLine X x ≅
      SheafOfModules.unit (frameCoefficientRing (largeProetaleStructureRing X))) ↔ x = 0 := by
  obtain ⟨e0⟩ := proetaleH1AssociatedLineZero_nonempty X
  constructor
  · rintro ⟨e⟩
    exact proetaleH1AssociatedLine_class_eq_of_iso X x 0 (e.trans e0.symm)
  · rintro rfl
    exact ⟨e0⟩

end Ladic
