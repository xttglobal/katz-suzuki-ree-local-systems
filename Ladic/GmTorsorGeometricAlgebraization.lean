/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import Ladic.GmTorsorGeometricFrames
public import Ladic.AffineGmTorsorTrivializingAlgebraExists

/-! Every structural Gm torsor on the pro-etale site of an affine scheme
comes from an invertible algebraic module. The module, geometric section
comparison and equivariant frame recovery are all constructed. -/

@[expose] public noncomputable section
universe u
namespace Ladic
open CategoryTheory Opposite AlgebraicGeometry AlgebraicGeometry.Scheme
set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true

/-- Constructed algebraization data, including the geometric section sheaf
and the equivariant recovery of the original torsor. -/
structure AffineGmTorsorGeometricAlgebraization (R : Type u) [CommRing R]
    (P : AbelianSheafTorsor (largeProetaleMultiplicativeGroup (Spec (.of R)))) where
  algebraicModule : ModuleCat.{u} R
  [invertible : Module.Invertible R algebraicModule]
  associatedIso : proetaleTorsorAssociatedLine (Spec (.of R)) P ≅
    geometricProetaleModule R algebraicModule
  trivializations : ModuleLineTrivializationData
    (largeProetaleStructureRing (Spec (.of R))) (geometricProetaleModule R algebraicModule)
  frameHom : AbelianSheafTorsor.Hom (proetaleStructureUnitsTorsor (Spec (.of R)) P)
    (moduleFrameTorsor (largeProetaleStructureRing (Spec (.of R)))
      (geometricProetaleModule R algebraicModule) trivializations)

attribute [instance] AffineGmTorsorGeometricAlgebraization.invertible

/-- They are obtained from the torsor's proved local nonemptiness and
effective faithfully flat descent, then identified on the entire geometric
site. -/
def affineGmTorsorGeometricAlgebraization (R : Type u) [CommRing R]
    (P : AbelianSheafTorsor (largeProetaleMultiplicativeGroup (Spec (.of R)))) :
    AffineGmTorsorGeometricAlgebraization R P := by
  let A := Classical.choice (affineGmTorsorTrivializingAlgebra_nonempty R P)
  let g := (affineGmTorsorCechCocycle R A.carrier A.isIndEtale P A.sectionPoint).inverse R A.carrier
  exact
    { algebraicModule := cechUnitDescendedModule R A.carrier g
      invertible := cechUnitDescendedModule_invertible R A.carrier g
      associatedIso := affineGmTorsorGeometricAssociatedIso R P A.carrier A.isIndEtale A.sectionPoint
      trivializations := affineGmTorsorGeometricTrivializations R P A.carrier A.isIndEtale A.sectionPoint
      frameHom := affineGmTorsorGeometricFrameHom R P A.carrier A.isIndEtale A.sectionPoint }

namespace AffineGmTorsorGeometricAlgebraization
variable {R : Type u} [CommRing R]
  {P : AbelianSheafTorsor (largeProetaleMultiplicativeGroup (Spec (.of R)))}
  (A : AffineGmTorsorGeometricAlgebraization R P)

/-- Frames acted on by the original geometric Gm sheaf, using the proved
identification with units of the lifted structural ring. -/
def gmFrameTorsor : AbelianSheafTorsor (largeProetaleMultiplicativeGroup (Spec (.of R))) :=
  (moduleFrameTorsor (largeProetaleStructureRing (Spec (.of R)))
    (geometricProetaleModule R A.algebraicModule) A.trivializations).restrictIso
      (largeProetaleStructureUnitsIso (Spec (.of R))).symm

/-- Recovery is equivariant for the original structural Gm, as well as
natural in all pro-etale objects. -/
def gmFrameHom : AbelianSheafTorsor.Hom P A.gmFrameTorsor where
  hom := A.frameHom.hom
  equivariant {U} a p := by
    let e := largeProetaleStructureUnitsIso (Spec (.of R))
    let b : (ringUnitsSheaf (largeProetaleStructureRing (Spec (.of R)))).obj.obj U :=
      e.inv.hom.app U a
    have hab : e.hom.hom.app U b = a :=
      congrArg (fun k => k.hom.app U a) e.inv_hom_id
    exact (congrArg (fun c => A.frameHom.hom.hom.app U (P.act c p)) hab.symm).trans
      (A.frameHom.equivariant b p)

/-- The original torsor is isomorphic to the geometric frame sheaf. -/
def frameIso : P.carrier ≅ moduleLineFrameSheaf
    (largeProetaleStructureRing (Spec (.of R))) (geometricProetaleModule R A.algebraicModule) :=
  A.gmFrameHom.toIso

end AffineGmTorsorGeometricAlgebraization
end Ladic
