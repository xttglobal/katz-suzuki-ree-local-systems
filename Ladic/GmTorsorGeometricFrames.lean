/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import Ladic.GmTorsorGeometricRecovery
public import Ladic.ModuleLineFrameTransport

/-! Recovery of the original structural-unit torsor by frames of the
geometric line obtained from effective affine descent. -/

@[expose] public noncomputable section
universe u
namespace Ladic
open CategoryTheory Opposite AlgebraicGeometry AlgebraicGeometry.Scheme
set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true
set_option quotPrecheck false

variable (R : Type u) [CommRing R]
  (P : AbelianSheafTorsor (largeProetaleMultiplicativeGroup (Spec (.of R))))
  (S : Type u) [CommRing S] [Algebra R S] (hS : IsIndEtale R S)
  [Module.FaithfullyFlat R S]
  (p : (affineGmTorsorSections R P).obj (IndEtaleCech.single R S hS))

local notation "g" => (affineGmTorsorCechCocycle R S hS P p).inverse R S
local notation "D" => cechUnitDescendedModule R S g
local notation "O" => largeProetaleStructureRing (Spec (.of R))
local notation "Q" => P.restrictIso (largeProetaleStructureUnitsIso (Spec (.of R)))

local instance : Module.Invertible R D := cechUnitDescendedModule_invertible R S g

/-- Local bases of the geometric section sheaf, obtained by sending the
original torsor's canonical associated-line frames through recovery. -/
def affineGmTorsorGeometricTrivializations :
    ModuleLineTrivializationData O (geometricProetaleModule R D) :=
  moduleLineTrivializationData_transport O
    (affineGmTorsorGeometricAssociatedIso R P S hS p)
    (torsorAssociatedLineTrivializationData.{u + 1, u} O Q)

/-- The original torsor maps equivariantly to the frame torsor of the
descended geometric line. The structural-unit identification is explicit. -/
def affineGmTorsorGeometricFrameHom :
    AbelianSheafTorsor.Hom Q
      (moduleFrameTorsor O (geometricProetaleModule R D)
        (affineGmTorsorGeometricTrivializations R P S hS p)) := by
  let a := torsorAssociatedLineFrameHom.{u + 1, u} O Q
  let b := moduleLineFrameTransportHom O
    (affineGmTorsorGeometricAssociatedIso R P S hS p)
    (torsorAssociatedLineTrivializationData.{u + 1, u} O Q)
  exact
    { hom := a.hom ≫ b.hom
      equivariant := fun {U} r x =>
        (congrArg (b.hom.hom.app U) (a.equivariant r x)).trans
          (b.equivariant r (a.hom.hom.app U x)) }

/-- Natural recovery on the entire pro-etale site: the original torsor
sheaf is the sheaf of frames of the descended geometric line. -/
def affineGmTorsorGeometricFrameIso :
    P.carrier ≅ moduleLineFrameSheaf O (geometricProetaleModule R D) :=
  (affineGmTorsorGeometricFrameHom R P S hS p).toIso

end Ladic
