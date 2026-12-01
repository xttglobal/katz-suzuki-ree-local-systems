/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Ladic.NativeZariskiPicardCohomologyGroup
import Ladic.NativeSheafHOneTorsorClass

/-! The frames of an original geometric line recover precisely its
original Picard class under the Zariski classification. -/
noncomputable section
namespace Ladic
open CategoryTheory AlgebraicGeometry TopologicalSpace
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true
universe u
attribute [local instance] nativeLineOverWeakSheafify nativeLineOverLocallyBijective
local instance (X : Scheme.{u}) :
    HasExt.{u} (Sheaf (Opens.grothendieckTopology X) Ab.{u}) :=
  IsGrothendieckAbelian.hasExt _
variable (X : Scheme.{u}) (M : NativeGeometricLine X)

def nativeGeometricLineFrameTorsor : AbelianSheafTorsor (ringUnitsSheaf X.sheaf) := by
  let q := M.property.choose
  let hq := M.property.choose_spec.1
  let hI := M.property.choose_spec.2
  letI := hq
  exact moduleFrameTorsor X.sheaf M.val (nativeRankOneModuleTrivializations X M.val q hI)

theorem nativeGeometricLineFrameTorsor_picardClass :
    nativeZariskiHOneGeometricPicardAddEquiv X
      (nativeSheafHOneTorsorClass (ringUnitsSheaf X.sheaf)
        (nativeGeometricLineFrameTorsor X M)) = nativeGeometricPicardMk X M := by
  let q := M.property.choose
  let hq := M.property.choose_spec.1
  let hI := M.property.choose_spec.2
  letI := hq
  let t := nativeRankOneModuleTrivializations X M.val q hI
  let P := moduleFrameTorsor X.sheaf M.val t
  apply (nativeGeometricPicardMk_eq_iff X _ M).mpr
  exact ⟨torsorAssociatedLineIsoOfHom X.sheaf
    (nativeSheafHOneTorsorClassHom (ringUnitsSheaf X.sheaf) P) ≪≫
      moduleFrameTorsorAssociatedLineIso X.sheaf M.val t⟩

theorem nativeGeometricLineFrameTorsor_cohomologyClass :
    nativeSheafHOneTorsorClass (ringUnitsSheaf X.sheaf)
      (nativeGeometricLineFrameTorsor X M) =
        (nativeZariskiHOneGeometricPicardAddEquiv X).symm
          (nativeGeometricPicardMk X M) := by
  apply (nativeZariskiHOneGeometricPicardAddEquiv X).injective
  exact (nativeGeometricLineFrameTorsor_picardClass X M).trans
    ((nativeZariskiHOneGeometricPicardAddEquiv X).apply_symm_apply _).symm

end Ladic
