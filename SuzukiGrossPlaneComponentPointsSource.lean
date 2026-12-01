/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import SuzukiGrossPlaneSchemeFactorSource

/-! Geometric points over one component of a finite affine fiber are
exactly the embeddings of its field quotient. Equality of their
underlying scheme points is equality of the two evaluation kernels. -/
noncomputable section
namespace Suzuki.GrossPlane
open CategoryTheory AlgebraicGeometry AlgebraicGeometry.Scheme Ladic GrossMonodromy
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
variable {F Ω M A : Type} [Field F] [Field Ω] [Field M] [CommRing A]
    [Algebra F Ω] [Algebra F M] [Algebra F A] {X : Scheme} (f : X ⟶ Spec (.of F))
    (d : X ≅ Spec (.of A)) (hd : d.inv ≫ f = Spec.map (CommRingCat.ofHom (algebraMap F A)))

private def affinePointTransport :
    FiniteAlgebraSchemePoints (K := F) (Ω := Ω) (A := A) ≃ FiniteFieldSchemePoints (Ω := Ω) f where
  toFun p := ⟨p.val ≫ d.inv,by rw [Category.assoc,hd]; exact p.property⟩
  invFun p := ⟨p.val ≫ d.hom,by rw [Category.assoc,←hd,d.hom_inv_id_assoc]; exact p.property⟩
  left_inv p := Subtype.ext (by simp)
  right_inv p := Subtype.ext (by simp)

def affineFiberPointsEquiv : (A →ₐ[F] Ω) ≃ FiniteFieldSchemePoints (Ω := Ω) f :=
  finiteAlgebraSchemePointEquiv.symm.trans (affinePointTransport f d hd)

theorem affineFiberPoints_range (r s : A →ₐ[F] Ω) :
    Set.range (affineFiberPointsEquiv f d hd r).val = Set.range (affineFiberPointsEquiv f d hd s).val ↔
    RingHom.ker r.toRingHom = RingHom.ker s.toRingHom := by
  rw [Set.range_unique,Set.range_unique,Set.singleton_eq_singleton_iff]
  change d.inv (Spec.map (CommRingCat.ofHom r.toRingHom) default) =
    d.inv (Spec.map (CommRingCat.ofHom s.toRingHom) default) ↔ _
  have hinj : Function.Injective d.inv := fun x y h => by
    have hh := congrArg (fun z => d.hom z) h
    rw [←Scheme.Hom.comp_apply,←Scheme.Hom.comp_apply,d.inv_hom_id] at hh
    exact hh
  rw [hinj.eq_iff,PrimeSpectrum.ext_iff]
  rfl

theorem affineFiberPoints_factor (q : A →ₐ[F] M) (i : M →ₐ[F] Ω) :
    affineFiberPointsEquiv f d hd (i.comp q) = quotientSchemePoint f d hd q i := by
  apply Subtype.ext
  change Spec.map (CommRingCat.ofHom (i.comp q).toRingHom) ≫ d.inv =
    Spec.map (CommRingCat.ofHom i.toRingHom) ≫ Spec.map (CommRingCat.ofHom q.toRingHom) ≫ d.inv
  rw [←Category.assoc,←Spec.map_comp]
  rfl

variable (q : A →ₐ[F] M) (onto : Function.Surjective q) (i : M →ₐ[F] Ω)
def componentEmbeddings : (M →ₐ[F] Ω) ≃
    {p : FiniteFieldSchemePoints (Ω := Ω) f //
      Set.range (quotientSchemePoint f d hd q i).val = Set.range p.val} := by
  let E := affineFiberPointsEquiv (Ω := Ω) f d hd
  have ker (j : M →ₐ[F] Ω) : RingHom.ker (j.comp q).toRingHom = RingHom.ker q.toRingHom :=
    RingHom.ker_comp_of_injective _ j.injective
  have origin : E (i.comp q) = quotientSchemePoint f d hd q i := affineFiberPoints_factor f d hd q i
  let φ (j : M →ₐ[F] Ω) : {p : FiniteFieldSchemePoints (Ω := Ω) f //
      Set.range (quotientSchemePoint f d hd q i).val = Set.range p.val} :=
    ⟨E (j.comp q),by rw [←origin]; exact (affineFiberPoints_range f d hd _ _).mpr ((ker i).trans (ker j).symm)⟩
  apply Equiv.ofBijective φ
  constructor
  · intro j l h
    have hjl := E.injective (congrArg Subtype.val h)
    ext y
    obtain ⟨x,rfl⟩ := onto y
    exact DFunLike.congr_fun hjl x
  · intro p
    let r := E.symm p.val
    have hr : E r = p.val := E.apply_symm_apply _
    let ranges (z : FiniteFieldSchemePoints (Ω := Ω) f) := Set.range z.val
    have h := ((congrArg ranges origin).trans p.property).trans (congrArg ranges hr.symm)
    have hker := (ker i).symm.trans ((affineFiberPoints_range f d hd _ _).mp h)
    refine ⟨q.liftOfSurjective onto r hker.le,Subtype.ext ?_⟩
    change E ((q.liftOfSurjective onto r hker.le).comp q) = p.val
    rw [AlgHom.liftOfSurjective_comp,hr]

theorem componentEmbeddings_val (j : M →ₐ[F] Ω) :
    (componentEmbeddings f d hd q onto i j).val = quotientSchemePoint f d hd q j :=
  affineFiberPoints_factor f d hd q j

/-- Transport the component along a geometric-fiber point equivalence. -/
def componentOverPoint {B : Type} (E : B ≃ FiniteFieldSchemePoints (Ω := Ω) f) :
    (M →ₐ[F] Ω) ≃ {y : B // Set.range (E (E.symm (quotientSchemePoint f d hd q i))).val =
      Set.range (E y).val} := by
  let c := componentEmbeddings f d hd q onto i
  refine c.trans (Equiv.subtypeEquiv E.symm (fun p => ?_))
  simp only [E.apply_symm_apply]

theorem componentOverPoint_val {B : Type} (E : B ≃ FiniteFieldSchemePoints (Ω := Ω) f)
    (j : M →ₐ[F] Ω) : (componentOverPoint f d hd q onto i E j).val = E.symm (quotientSchemePoint f d hd q j) :=
  congrArg E.symm (componentEmbeddings_val f d hd q onto i j)

end Suzuki.GrossPlane
