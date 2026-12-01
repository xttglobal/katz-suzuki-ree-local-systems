/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import SuzukiGrossPlaneBranchTransportSource

/-! A surjective field quotient of the affine algebra of a finite
scheme produces exactly that field in the canonical geometric-point
factor construction. -/
noncomputable section
namespace Suzuki.GrossPlane
open AlgebraicGeometry AlgebraicGeometry.Scheme CategoryTheory Ladic GrossMonodromy
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 700000
variable {F Ω M A : Type} [Field F] [Field Ω] [Field M] [CommRing A]
    [Algebra F Ω] [Algebra F M] [Algebra F A] {X : Scheme}
    (f : X ⟶ Spec (.of F)) [IsFinite f]
    (d : X ≅ Spec (.of A))
    (structureMap : d.inv ≫ f = Spec.map (CommRingCat.ofHom (algebraMap F A)))
    (q : A →ₐ[F] M) (i : M →ₐ[F] Ω)

def quotientSchemePoint : FiniteFieldSchemePoints (Ω := Ω) f :=
  ⟨Spec.map (CommRingCat.ofHom i.toRingHom) ≫ Spec.map (CommRingCat.ofHom q.toRingHom) ≫ d.inv,by
    rw [Category.assoc,Category.assoc,structureMap,←Spec.map_comp,←Spec.map_comp]
    apply congrArg Spec.map
    exact CommRingCat.hom_ext (by ext x; exact (congrArg i (q.commutes x)).trans (i.commutes x))⟩

theorem canonicalFactor_equiv (onto : Function.Surjective q) :
    Nonempty (M ≃ₐ[F] (finiteFieldFactor f (quotientSchemePoint f d structureMap q i)).L) := by
  letI : IsAffine X := isAffine_of_isAffineHom f
  let R := Γ(X,⊤)
  letI : Algebra F R := finiteFieldSchemeAlgebra f
  let p := quotientSchemePoint f d structureMap q i
  let g : R →ₐ[F] Ω := finiteAlgebraSchemePointEquiv (finiteFieldSchemeAffinePointEquiv f p)
  let e := d.symm ≪≫ X.isoSpec
  let s : R →+* A := (Spec.preimage e.hom).hom
  have surj : Function.Surjective s := by
    intro a
    refine ⟨(Spec.preimage e.inv) a,?_⟩
    have hh := congrArg Spec.preimage e.hom_inv_id
    rw [Spec.preimage_comp,Spec.preimage_id] at hh
    exact congrArg (fun b : CommRingCat.of A ⟶ CommRingCat.of A => b a) hh
  have h (r : R) : g r = i (q (s r)) := by
    change (Spec.preimage ((Spec.map (CommRingCat.ofHom i.toRingHom) ≫
      Spec.map (CommRingCat.ofHom q.toRingHom) ≫ d.inv) ≫ X.isoSpec.hom)) r = _
    rw [Category.assoc,Category.assoc,Spec.preimage_comp,Spec.preimage_comp,Spec.preimage_map,Spec.preimage_map]
    rfl
  have eqrange : i.range = g.range := by
    ext x
    constructor
    · rintro ⟨y,rfl⟩
      obtain ⟨a,rfl⟩ := onto y
      obtain ⟨r,rfl⟩ := surj a
      exact ⟨r,h r⟩
    · rintro ⟨r,rfl⟩
      exact ⟨q (s r),(h r).symm⟩
  exact ⟨(AlgEquiv.ofInjective i i.injective).trans (Subalgebra.equivOfEq _ _ eqrange)⟩

end Suzuki.GrossPlane
