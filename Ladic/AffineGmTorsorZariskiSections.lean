/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import Ladic.AffineGmTorsorTensorFrames
public import Mathlib.RingTheory.PicardGroup
public import Mathlib.RingTheory.Localization.BaseChange
public import Mathlib.AlgebraicGeometry.OpenImmersion
public import Mathlib.AlgebraicGeometry.Restrict

/-! Every structural multiplicative torsor over Spec R has sections on a
finite principal Zariski cover. The sections come from its constructed
invertible module and the proved recovery on the entire pro-etale site. -/

@[expose] public noncomputable section
universe u
namespace Ladic
open CategoryTheory Opposite AlgebraicGeometry AlgebraicGeometry.Scheme TensorProduct
set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true

variable (R : Type u) [CommRing R]
  (S : Type u) [CommRing S] [Algebra R S]
  [WeaklyEtale (Spec.map (CommRingCat.ofHom (algebraMap R S)))]

/-- The affine coordinate inclusion into the lifted structural
coefficient ring, retaining its specified R-algebra action. -/
def affineSpecCoefficientAlgHom : S →ₐ[R]
    (affineProetaleAlgebraPresheaf R).obj
      (op (ProEt.mk (Spec.map (CommRingCat.ofHom (algebraMap R S))))) where
  __ := (ULift.ringEquiv.symm.toRingHom).comp (ΓSpecIso (.of S)).inv.hom
  commutes' r := by
    apply ULift.ext
    change (ΓSpecIso (.of S)).inv (algebraMap R S r) =
      (Spec.map (CommRingCat.ofHom (algebraMap R S))).appTop
        ((ΓSpecIso (.of R)).inv r)
    exact congrArg (fun k : CommRingCat.of R ⟶ _ => k r)
      (ΓSpecIso_inv_naturality (CommRingCat.ofHom (algebraMap R S)))

variable (P : AbelianSheafTorsor (largeProetaleMultiplicativeGroup (Spec (.of R))))
  (A : AffineGmTorsorGeometricAlgebraization R P)

/-- A free-line trivialization over an affine pro-etale object gives a
section of the original torsor over that object. -/
def affineGmTorsorPointOfScalarTrivialization
    (e : S ⊗[R] A.algebraicModule ≃ₗ[S] S) :
    P.carrier.obj.obj
      (op (ProEt.mk (Spec.map (CommRingCat.ofHom (algebraMap R S))))) := by
  let U := ProEt.mk (Spec.map (CommRingCat.ofHom (algebraMap R S)))
  let B := (affineProetaleAlgebraPresheaf R).obj (op U)
  let φ : S →ₐ[R] B := affineSpecCoefficientAlgHom R S
  letI : Algebra S B := φ.toRingHom.toAlgebra
  letI : IsScalarTower R S B := IsScalarTower.of_algHom φ
  exact affineGmTorsorPointOfTensorTrivialization R P A U
    (scalarExtensionLineTrivialization R S B A.algebraicModule e)

variable {S}

/-- The point is on the basic open D(f), not only on a separately chosen
affine object isomorphic to that open. -/
def affineGmTorsorBasicOpenPoint (f : R)
    [Module.Free (Localization.Away f) (LocalizedModule.Away f A.algebraicModule)] :
    P.carrier.obj.obj
      (op (ProEt.mk (Scheme.Opens.ι (X := Spec (.of R)) (PrimeSpectrum.basicOpen f)))) := by
  let T := Localization.Away f
  let e : T ⊗[R] A.algebraicModule ≃ₗ[T] T :=
    (LocalizedModule.equivTensorProduct (Submonoid.powers f) A.algebraicModule).symm.trans
      (Module.Invertible.free_iff_linearEquiv.mp
        (inferInstance : Module.Free T (LocalizedModule.Away f A.algebraicModule))).some
  let p := affineGmTorsorPointOfScalarTrivialization R T P A e
  let h : ProEt.mk (Scheme.Opens.ι (X := Spec (.of R)) (PrimeSpectrum.basicOpen f)) ⟶
      ProEt.mk (Spec.map (CommRingCat.ofHom (algebraMap R T))) :=
    MorphismProperty.Over.homMk (basicOpenIsoSpecAway (R := .of R) f).hom
      (basicOpenIsoSpecAway_hom_SpecMap (R := .of R) f)
  exact P.carrier.obj.map h.op p

/-- Finite principal Zariski local nonemptiness of every structural Gm
torsor on an affine scheme. No algebraization or trivialization is an
input to this theorem. -/
theorem affineGmTorsor_exists_principal_sections :
    ∃ s : Finset R, Ideal.span (s : Set R) = ⊤ ∧
      ∀ f ∈ s, Nonempty (P.carrier.obj.obj
        (op (ProEt.mk (Scheme.Opens.ι (X := Spec (.of R)) (PrimeSpectrum.basicOpen f))))) := by
  classical
  let A := affineGmTorsorGeometricAlgebraization R P
  obtain ⟨s, hs, hfree⟩ :=
    Module.Invertible.exists_finset_free_localization R A.algebraicModule
  refine ⟨s, hs, ?_⟩
  intro f hf
  letI := hfree f hf
  exact ⟨affineGmTorsorBasicOpenPoint R P A f⟩

end Ladic
