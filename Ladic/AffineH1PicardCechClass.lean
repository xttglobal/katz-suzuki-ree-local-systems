/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import Ladic.AffineH1PicardClass
public import Ladic.CechUnitPicardBaseChange
public import Ladic.GmTorsorGeometricRecovery

/-! Any trivializing ind-etale affine cover computes the already
constructed Picard class of an H1 torsor. -/

@[expose] public noncomputable section
universe u
namespace Ladic
open CategoryTheory AlgebraicGeometry AlgebraicGeometry.Scheme
set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true

variable (R S : Type u) [CommRing R] [CommRing S] [Algebra R S]
  [Module.FaithfullyFlat R S] (hS : IsIndEtale R S)
  (x : Sheaf.H.{u+1,u+1} (largeProetaleMultiplicativeGroup (Spec (.of R))) 1)
  (p : (affineGmTorsorSections R
    (proetaleH1FiberTorsor (Spec (.of R)) (largeProetaleMultiplicativeGroup (Spec (.of R))) x)).obj
      (IndEtaleCech.single R S hS))

theorem affineH1PicardClass_eq_cech :
    affineH1PicardClass R x = cechUnitPicardClass R S
      ((affineGmTorsorCechCocycle R S hS
        (proetaleH1FiberTorsor (Spec (.of R)) (largeProetaleMultiplicativeGroup (Spec (.of R))) x)
        p).inverse R S) := by
  let P := proetaleH1FiberTorsor (Spec (.of R)) (largeProetaleMultiplicativeGroup (Spec (.of R))) x
  let g := (affineGmTorsorCechCocycle R S hS P p).inverse R S
  letI := cechUnitDescendedModule_invertible R S g
  change CommRing.Pic.mk R (affineH1AlgebraicModule R x) =
    CommRing.Pic.mk R (cechUnitDescendedModule R S g)
  exact CommRing.Pic.mk_eq_mk_iff.mpr
    ⟨geometricProetaleModuleIsoToLinearEquiv R
      ((affineH1AlgebraicModuleAssociatedIso R x).symm ≪≫
        affineGmTorsorGeometricAssociatedIso R P S hS p)⟩

end Ladic
