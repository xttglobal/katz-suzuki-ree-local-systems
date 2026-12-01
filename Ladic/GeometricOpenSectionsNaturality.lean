/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import Ladic.GeometricOpenSections
public import Ladic.TildePullbackSectionsBaseNaturalityOver

/-! The open-section comparison respects the geometric restriction maps on
finite projective tilde sheaves. Its proof uses the canonical tensor
comparison and the adjunction-unit normalization, not a replacement choice
of restriction maps. -/

@[expose] public noncomputable section
universe u
namespace Ladic
open CategoryTheory Opposite AlgebraicGeometry AlgebraicGeometry.Scheme TensorProduct
set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true

/-- The canonical open-ring identifications respect inclusion of opens. -/
theorem geometricOpenRingIso_naturality {X : Scheme.{u}} {U V : X.Opens}
    (h : U ≤ V) (a : Γ(V, ⊤)) :
    U.topIso.hom ((X.homOfLE h).appTop a) =
      X.presheaf.map (homOfLE h).op (V.topIso.hom a) :=
  ConcreteCategory.congr_hom
    ((Scheme.restrictFunctorΓ (X := X)).hom.naturality (homOfLE h).op) a

/-- The inverse structural-ring comparison also respects restriction. -/
theorem geometricOpenRingIso_inv_naturality {X : Scheme.{u}} {U V : X.Opens}
    (h : U ≤ V) (r : Γ(X, V)) :
    (X.homOfLE h).appTop (V.topIso.inv r) =
      U.topIso.inv (X.presheaf.map (homOfLE h).op r) := by
  apply (ConcreteCategory.bijective_of_isIso U.topIso.hom).injective
  exact (geometricOpenRingIso_naturality h (V.topIso.inv r)).trans
    ((congrArg (fun z => X.presheaf.map (homOfLE h).op z)
      (ConcreteCategory.congr_hom V.topIso.inv_hom_id r)).trans
        (ConcreteCategory.congr_hom U.topIso.inv_hom_id _).symm)

/-- The identical scalar compatibility in the universe used by the large
pro-etale structural sheaf. -/
theorem geometricOpenRingIso_inv_ulift_naturality {X : Scheme.{u}} {U V : X.Opens}
    (h : U ≤ V) (r : Γ(X, V)) :
    (ULift.up ((X.homOfLE h).appTop (V.topIso.inv r)) : ULift.{u+1} Γ(U, ⊤)) =
      ULift.up (U.topIso.inv (X.presheaf.map (homOfLE h).op r)) :=
  congrArg ULift.up (geometricOpenRingIso_inv_naturality h r)

variable {R : CommRingCat.{u}} (M : ModuleCat.{u} R)
  [Module.Finite R M] [Module.Projective R M]

/-- On a canonical tensor generator, the open-section comparison is precisely
scalar multiplication by the original tilde section restricted to the open. -/
theorem geometricOpenTildeSections_tmul (U : (Spec R).Opens)
    (a : affineMapSectionAlgebra U.ι) (m : M) :
    (geometricOpenSectionsIso (tilde M) U).hom
        ((tildePullbackTensorSectionsIso U.ι M).hom (a ⊗ₜ[R] m)) =
      U.topIso.hom a • (tilde M).presheaf.map U.leTop.op
        ((tilde.adjunction (R := R)).unit.app M m) := by
  let e := geometricOpenSectionsIso (tilde M) U
  let y : ((Scheme.Modules.pullback U.ι).obj (tilde M)).val.obj (op ⊤) :=
    (tildePullbackSectionsAdjunction U.ι).unit.app M m
  let s : Γ(tilde M, ⊤) := (tilde.adjunction (R := R)).unit.app M m
  have hy : e.hom y = (tilde M).presheaf.map U.leTop.op s :=
    (congrArg (fun z => e.hom z)
      (tildePullbackSectionsAdjunction_unit_apply U.ι M m)).trans
        (ConcreteCategory.congr_hom (geometricOpenSectionsAddIso_unit (tilde M) U) s)
  exact (congrArg (fun z => e.hom z)
    (tildePullbackTensorSectionsComparison_tmul U.ι M a m)).trans
      ((e.hom.hom.map_smul a y).trans
        (congrArg (fun z : Γ(tilde M, U) => U.topIso.hom a • z) hy))

/-- Inclusion of opens commutes with the canonical tensor/open-section
comparison, before using its surjectivity. -/
theorem geometricOpenTildeSections_tensor_naturality
    {U V : (Spec R).Opens} (h : U ≤ V)
    (t : (affineMapSectionAlgebra V.ι) ⊗[R] M) :
    (geometricOpenSectionsIso (tilde M) U).hom
        ((tildePullbackTensorSectionsIso U.ι M).hom
          (TensorProduct.map
            (affineMapSectionAlgebraMapOver (Scheme.homOfLE (Spec R) h)
              V.ι U.ι ((Spec R).homOfLE_ι h)).toLinearMap LinearMap.id t)) =
      (tilde M).presheaf.map (homOfLE h).op
        ((geometricOpenSectionsIso (tilde M) V).hom
          ((tildePullbackTensorSectionsIso V.ι M).hom t)) := by
  induction t using TensorProduct.induction_on with
  | zero => simp only [map_zero]
  | add x y hx hy => simp only [map_add, hx, hy]
  | tmul a m =>
    let b : affineMapSectionAlgebra U.ι :=
      affineMapSectionAlgebraMapOver (Scheme.homOfLE (Spec R) h)
        V.ι U.ι ((Spec R).homOfLE_ι h) a
    let s : Γ(tilde M, ⊤) := (tilde.adjunction (R := R)).unit.app M m
    have hb : U.topIso.hom b = (Spec R).presheaf.map (homOfLE h).op (V.topIso.hom a) :=
      (congrArg (fun z => U.topIso.hom z)
        (affineMapSectionAlgebraMapOver_apply (Scheme.homOfLE (Spec R) h)
          V.ι U.ι ((Spec R).homOfLE_ι h) a)).trans
        (geometricOpenRingIso_naturality h a)
    have hs : (tilde M).presheaf.map (homOfLE h).op
        ((tilde M).presheaf.map V.leTop.op s) =
        (tilde M).presheaf.map U.leTop.op s := by
      rw [← ConcreteCategory.comp_apply, ← (tilde M).presheaf.map_comp]
      rfl
    change (geometricOpenSectionsIso (tilde M) U).hom
        ((tildePullbackTensorSectionsIso U.ι M).hom (b ⊗ₜ[R] m)) = _
    exact (geometricOpenTildeSections_tmul M U b m).trans
      ((congrArg₂ (fun (r : Γ(Spec R, U)) (x : Γ(tilde M, U)) => r • x)
        hb hs.symm).trans
        (((Scheme.Modules.map_smul (tilde M) (homOfLE h)
          (V.topIso.hom a) ((tilde M).presheaf.map V.leTop.op s))).symm.trans
          (congrArg (fun z => (tilde M).presheaf.map (homOfLE h).op z)
            (geometricOpenTildeSections_tmul M V a m).symm)))

/-- The geometric pullback restriction identifies with the restriction of
the original tilde sheaf on every inclusion of opens. -/
theorem geometricOpenTildeSections_naturality
    {U V : (Spec R).Opens} (h : U ≤ V)
    (x : ((Scheme.Modules.pullback V.ι).obj (tilde M)).val.obj (op ⊤)) :
    (geometricOpenSectionsIso (tilde M) U).hom
        (geometricPullbackSectionsRestrictionOver (Scheme.homOfLE (Spec R) h)
          V.ι U.ι ((Spec R).homOfLE_ι h) M x) =
      (tilde M).presheaf.map (homOfLE h).op
        ((geometricOpenSectionsIso (tilde M) V).hom x) := by
  obtain ⟨t, rfl⟩ := (tildePullbackTensorSectionsIso V.ι M).toLinearEquiv.surjective x
  exact (congrArg (fun z => (geometricOpenSectionsIso (tilde M) U).hom z)
    (tildePullbackTensorSectionsIso_baseNaturalityOver (Scheme.homOfLE (Spec R) h)
      V.ι U.ι ((Spec R).homOfLE_ι h) M t)).trans
        (geometricOpenTildeSections_tensor_naturality M h t)

end Ladic
