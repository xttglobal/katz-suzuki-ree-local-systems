/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import Ladic.GeometricProetaleModuleULift
public import Ladic.TildePullbackSectionsBaseNaturalityOver

/-! Lifted geometric naturality before specializing to the pro-etale site.
Keeping this statement independent of sheaf carriers avoids expanding their
structural module instances inside the geometric comparison proof. -/

@[expose] public noncomputable section
universe u
namespace Ladic
open CategoryTheory Opposite AlgebraicGeometry AlgebraicGeometry.Scheme TensorProduct
set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true

variable {X Y : Scheme.{u}} {R : CommRingCat.{u}}

/-- The lifted canonical comparison respects geometric restriction for
every morphism over the affine base. -/
theorem tildePullbackLiftedTensorSectionsEquiv_naturalityOver
    (h : Y ⟶ X) (f : X ⟶ Spec R) (g : Y ⟶ Spec R) (w : h ≫ f = g)
    (M : ModuleCat.{u} R) [Module.Finite R M] [Module.Projective R M]
    (x : ULift.{u+1} (affineMapSectionAlgebra f) ⊗[R] M) :
    tildePullbackLiftedTensorSectionsEquiv g M
      (TensorProduct.map
        (uliftCoefficientAlgHom.{u,u+1}
          (affineMapSectionAlgebraMapOver h f g w)).toLinearMap LinearMap.id x) =
      ULift.up (geometricPullbackSectionsRestrictionOver h f g w M
        (tildePullbackLiftedTensorSectionsEquiv f M x).down) := by
  apply ULift.ext
  exact (tildePullbackLiftedTensorSectionsEquiv_down g M _).trans
    ((congrArg (fun z => (tildePullbackTensorSectionsIso g M).hom z)
      (uliftAlgebraTensorEquiv_naturality.{u,u+1}
        (affineMapSectionAlgebraMapOver h f g w) (LinearMap.id : M →ₗ[R] M) x)).trans
      ((tildePullbackTensorSectionsIso_baseNaturalityOver h f g w M
        (uliftAlgebraTensorEquiv.{u,u+1} R (affineMapSectionAlgebra f) M x).down).symm.trans
          (congrArg (fun z => geometricPullbackSectionsRestrictionOver h f g w M z)
            (tildePullbackLiftedTensorSectionsEquiv_down f M x).symm)))

end Ladic
