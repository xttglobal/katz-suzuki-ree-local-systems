/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Ladic.NativeGeometricPicardCore
import Ladic.ModuleFrameTorsorRecovery
import Ladic.ModuleLineFrameIsoMap
import Ladic.TorsorAssociatedLineMap
import Ladic.TorsorAssociatedLineFrames
import Ladic.SheafH1TorsorUniqueClass
import Mathlib.Topology.Sheaves.Abelian
import Mathlib.CategoryTheory.Abelian.GrothendieckCategory.HasExt

/-! Zariski H1 of the original structure-ring units classifies the
already defined geometric line isomorphism quotient. Both directions use
associated module sheaves and frame torsors. -/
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

def nativeZariskiHOneAssociatedLine
    (x : Sheaf.H.{u,u} (ringUnitsSheaf X.sheaf) 1) : X.Modules :=
  torsorAssociatedLine X.sheaf (sheafH1FiberTorsor (ringUnitsSheaf X.sheaf) x)

def nativeZariskiGeometricLineOfHOne
    (x : Sheaf.H.{u,u} (ringUnitsSheaf X.sheaf) 1) : NativeGeometricLine X :=
  ⟨nativeZariskiHOneAssociatedLine X x,
    nativeLine_exists_rankOneLocalGenerators X _
      (torsorAssociatedLineTrivializationData X.sheaf
        (sheafH1FiberTorsor (ringUnitsSheaf X.sheaf) x))⟩

def nativeZariskiTorsorHomOfAssociatedLineIso
    (P Q : AbelianSheafTorsor (ringUnitsSheaf X.sheaf))
    (e : torsorAssociatedLine X.sheaf P ≅ torsorAssociatedLine X.sheaf Q) :
    AbelianSheafTorsor.Hom P Q :=
  ((torsorAssociatedLineFrameHom X.sheaf P).comp
    (moduleLineFrameIsoTorsorHom X.sheaf e
      (torsorAssociatedLineTrivializationData X.sheaf P)
      (torsorAssociatedLineTrivializationData X.sheaf Q))).comp
        (torsorAssociatedLineFrameHom X.sheaf Q).inv

theorem nativeZariskiHOneAssociatedLine_class_eq_of_iso
    (x y : Sheaf.H.{u,u} (ringUnitsSheaf X.sheaf) 1)
    (e : nativeZariskiHOneAssociatedLine X x ≅ nativeZariskiHOneAssociatedLine X y) :
    x = y :=
  sheafH1FiberTorsor_class_eq_of_hom (ringUnitsSheaf X.sheaf) x y
    (nativeZariskiTorsorHomOfAssociatedLineIso X _ _ e)

theorem nativeZariskiHOneAssociatedLine_exists_class
    (M : NativeGeometricLine X) :
    ∃ x : Sheaf.H.{u,u} (ringUnitsSheaf X.sheaf) 1,
      Nonempty (nativeZariskiHOneAssociatedLine X x ≅ M.val) := by
  obtain ⟨q, hq, hI⟩ := M.property
  letI := hq
  let t := nativeRankOneModuleTrivializations X M.val q hI
  let T := moduleFrameTorsor X.sheaf M.val t
  obtain ⟨x, ⟨h⟩⟩ := sheafH1FiberTorsor_exists_class (ringUnitsSheaf X.sheaf) T
  exact ⟨x, ⟨torsorAssociatedLineIsoOfHom X.sheaf h ≪≫
    moduleFrameTorsorAssociatedLineIso X.sheaf M.val t⟩⟩

theorem nativeZariskiHOneAssociatedLine_existsUnique_class
    (M : NativeGeometricLine X) :
    ∃! x : Sheaf.H.{u,u} (ringUnitsSheaf X.sheaf) 1,
      Nonempty (nativeZariskiHOneAssociatedLine X x ≅ M.val) := by
  obtain ⟨x, ⟨e⟩⟩ := nativeZariskiHOneAssociatedLine_exists_class X M
  refine ⟨x, ⟨e⟩, ?_⟩
  rintro y ⟨ey⟩
  exact nativeZariskiHOneAssociatedLine_class_eq_of_iso X y x (ey ≪≫ e.symm)

def nativeZariskiHOneGeometricPicardClass
    (x : Sheaf.H.{u,u} (ringUnitsSheaf X.sheaf) 1) : NativeGeometricPicard X :=
  nativeGeometricPicardMk X (nativeZariskiGeometricLineOfHOne X x)

theorem nativeZariskiHOneGeometricPicardClass_injective :
    Function.Injective (nativeZariskiHOneGeometricPicardClass X) := by
  intro x y h
  obtain ⟨e⟩ := Quotient.exact h
  exact nativeZariskiHOneAssociatedLine_class_eq_of_iso X x y e

theorem nativeZariskiHOneGeometricPicardClass_surjective :
    Function.Surjective (nativeZariskiHOneGeometricPicardClass X) := by
  intro a
  refine Quotient.inductionOn a (fun M => ?_)
  obtain ⟨x, ⟨e⟩⟩ := nativeZariskiHOneAssociatedLine_exists_class X M
  exact ⟨x, Quotient.sound ⟨e⟩⟩

def nativeZariskiHOneGeometricPicardEquiv :
    Sheaf.H.{u,u} (ringUnitsSheaf X.sheaf) 1 ≃ NativeGeometricPicard X :=
  Equiv.ofBijective (nativeZariskiHOneGeometricPicardClass X)
    ⟨nativeZariskiHOneGeometricPicardClass_injective X,
      nativeZariskiHOneGeometricPicardClass_surjective X⟩

end Ladic
