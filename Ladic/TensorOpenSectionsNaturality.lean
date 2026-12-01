/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import Ladic.GeometricOpenSectionsNaturality

/-! Tensor coordinates on opens commute with the coefficient map. The
statement concerns small tensors and original tilde sections only. -/

@[expose] public noncomputable section
universe u
namespace Ladic
open CategoryTheory Opposite AlgebraicGeometry AlgebraicGeometry.Scheme TensorProduct

/-- The open comparison is natural for any coefficient homomorphism whose
underlying function is the restriction of regular functions. -/
theorem geometricOpenTildeSections_tensor_naturality_of_map
    {R : CommRingCat.{u}} (M : ModuleCat.{u} R)
    [Module.Finite R M] [Module.Projective R M]
    {U V : (Spec R).Opens} (f : U ⟶ V)
    (a : affineMapSectionAlgebra V.ι →ₐ[R] affineMapSectionAlgebra U.ι)
    (ha : ∀ r, a r = ((Spec R).homOfLE f.le).appTop r)
    (t : (affineMapSectionAlgebra V.ι) ⊗[R] M) :
    (geometricOpenSectionsIso (X := Spec R) (tilde (R := R) M) U).hom
      ((tildePullbackTensorSectionsIso (R := R) U.ι M).hom
        (TensorProduct.map a.toLinearMap LinearMap.id t)) =
    (tilde (R := R) M).presheaf.map f.op
      ((geometricOpenSectionsIso (X := Spec R) (tilde (R := R) M) V).hom
        ((tildePullbackTensorSectionsIso (R := R) V.ι M).hom t)) := by
  have he : a = affineMapSectionAlgebraMapOver
      (R := R) ((Spec R).homOfLE f.le) V.ι U.ι ((Spec R).homOfLE_ι f.le) := by
    ext r
    exact (ha r).trans (affineMapSectionAlgebraMapOver_apply
      (R := R) ((Spec R).homOfLE f.le) V.ι U.ι ((Spec R).homOfLE_ι f.le) r).symm
  exact (congrArg (fun b : affineMapSectionAlgebra V.ι →ₐ[R] affineMapSectionAlgebra U.ι =>
    (geometricOpenSectionsIso (X := Spec R) (tilde (R := R) M) U).hom
      ((tildePullbackTensorSectionsIso (R := R) U.ι M).hom
        (TensorProduct.map b.toLinearMap (LinearMap.id : M →ₗ[R] M) t))) he).trans
      ((geometricOpenTildeSections_tensor_naturality (R := R) M f.le t).trans
        (congrArg (fun b : U ⟶ V => (tilde (R := R) M).presheaf.map b.op
          ((geometricOpenSectionsIso (X := Spec R) (tilde (R := R) M) V).hom
            ((tildePullbackTensorSectionsIso (R := R) V.ι M).hom t)))
          (show (homOfLE f.le : U ⟶ V) = f from Subsingleton.elim _ _)))

end Ladic
