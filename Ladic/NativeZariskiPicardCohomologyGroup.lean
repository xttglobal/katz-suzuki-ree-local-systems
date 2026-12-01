/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Ladic.NativeZariskiPicardCohomologyClassification
import Ladic.NativeGeometricPicard
import Ladic.TorsorPairingTensorIso
import Ladic.SheafH1TorsorAddition

/-! The Zariski classification preserves the already defined line tensor
product. Thus the Picard group and Ext H1 are additively equivalent, and
zero detects unit lines. -/
noncomputable section
namespace Ladic
open CategoryTheory AlgebraicGeometry TopologicalSpace
set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true
universe u
attribute [local instance] nativeLineOverWeakSheafify nativeLineOverLocallyBijective

local instance (X : Scheme.{u}) :
    HasExt.{u} (Sheaf (Opens.grothendieckTopology X) AddCommGrpCat.{u}) :=
  IsGrothendieckAbelian.hasExt _

variable (X : Scheme.{u})

def nativeZariskiHOneAssociatedLineAddIso
    (x y : Sheaf.H.{u,u} (ringUnitsSheaf X.sheaf) 1) :
    nativeZariskiHOneAssociatedLine X (x + y) ≅
      moduleTensor (R := X.sheaf.obj)
        (nativeZariskiHOneAssociatedLine X x) (nativeZariskiHOneAssociatedLine X y) :=
  torsorPairingTensorIso X.sheaf (sheafH1TorsorAddPairing (ringUnitsSheaf X.sheaf) x y)

theorem nativeZariskiHOneGeometricPicardClass_add
    (x y : Sheaf.H.{u,u} (ringUnitsSheaf X.sheaf) 1) :
    nativeZariskiHOneGeometricPicardClass X (x + y) =
      nativeZariskiHOneGeometricPicardClass X x + nativeZariskiHOneGeometricPicardClass X y :=
  Quotient.sound ⟨nativeZariskiHOneAssociatedLineAddIso X x y⟩

def nativeZariskiHOneGeometricPicardAddEquiv :
    Sheaf.H.{u,u} (ringUnitsSheaf X.sheaf) 1 ≃+ NativeGeometricPicard X :=
  { nativeZariskiHOneGeometricPicardEquiv X with
    map_add' := nativeZariskiHOneGeometricPicardClass_add X }

theorem nativeZariskiHOneGeometricPicardClass_zero :
    nativeZariskiHOneGeometricPicardClass X 0 = 0 :=
  (nativeZariskiHOneGeometricPicardAddEquiv X).map_zero

theorem nativeZariskiHOneAssociatedLine_trivial_iff
    (x : Sheaf.H.{u,u} (ringUnitsSheaf X.sheaf) 1) :
    Nonempty (nativeZariskiHOneAssociatedLine X x ≅ SheafOfModules.unit X.ringCatSheaf) ↔
      x = 0 := by
  change Nonempty ((nativeZariskiGeometricLineOfHOne X x).val ≅
    (nativeGeometricLineUnit X).val) ↔ _
  rw [← nativeGeometricPicardMk_eq_iff]
  change nativeZariskiHOneGeometricPicardClass X x = 0 ↔ _
  rw [← nativeZariskiHOneGeometricPicardClass_zero X]
  exact (nativeZariskiHOneGeometricPicardClass_injective X).eq_iff

end Ladic
