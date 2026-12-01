/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import Ladic.AlgebraTensorPresheafFrames
public import Ladic.GmTorsorGeometricAlgebraization

/-! A trivialization of the scalar extension of the algebraized module
supplies a point of the original torsor, on the entire slice. -/

@[expose] public noncomputable section
universe u
namespace Ladic
open CategoryTheory Opposite AlgebraicGeometry AlgebraicGeometry.Scheme TensorProduct
set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true

variable (R : Type u) [CommRing R]
  (P : AbelianSheafTorsor (largeProetaleMultiplicativeGroup (Spec (.of R))))
  (A : AffineGmTorsorGeometricAlgebraization R P)

/-- A tensor basis yields a frame: its basis property persists on every
pro-etale refinement by the coefficient restriction maps. -/
def affineGmTorsorTensorFrame (U : (Spec (.of R)).ProEt)
    (e : (affineProetaleAlgebraPresheaf R).obj (op U) ⊗[R] A.algebraicModule
      ≃ₗ[(affineProetaleAlgebraPresheaf R).obj (op U)]
        (affineProetaleAlgebraPresheaf R).obj (op U)) :
    (moduleLineFrameSheaf (largeProetaleStructureRing (Spec (.of R)))
      (affineProetaleModule R A.algebraicModule)).obj.obj (op U) :=
  ⟨e.symm 1, fun {_} f => algebraTensorPresheaf_frame_restrict
    (affineProetaleAlgebraPresheaf R) A.algebraicModule e f⟩

/-- The original torsor point obtained from this frame via the proved
all-object affine geometric recovery. -/
def affineGmTorsorPointOfTensorTrivialization (U : (Spec (.of R)).ProEt)
    (e : (affineProetaleAlgebraPresheaf R).obj (op U) ⊗[R] A.algebraicModule
      ≃ₗ[(affineProetaleAlgebraPresheaf R).obj (op U)]
        (affineProetaleAlgebraPresheaf R).obj (op U)) :
    P.carrier.obj.obj (op U) :=
  A.frameIso.inv.hom.app (op U)
    ((moduleLineFrameIsoMap (largeProetaleStructureRing (Spec (.of R)))
      (affineProetaleModuleGeometricIso R A.algebraicModule)).hom.app (op U)
        (affineGmTorsorTensorFrame R P A U e))

end Ladic
