/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import Ladic.TensorSpectrumImage
public import Mathlib.AlgebraicGeometry.AffineTransitionLimit
public import Mathlib.AlgebraicGeometry.Morphisms.Etale
public import Mathlib.AlgebraicGeometry.Morphisms.UniversallyOpen
public import Mathlib.RingTheory.Flat.FaithfullyFlat.Algebra

@[expose] public section
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry AlgebraicGeometry.Scheme
open scoped TensorProduct
universe u
namespace Ladic
set_option backward.isDefEq.respectTransparency false

/-- If an étale model becomes faithfully flat at a filtered ring
colimit, its base change is faithfully flat at a later stage. -/
theorem etale_exists_faithfullyFlat_stage
    {J : Type u} [SmallCategory J] [IsFiltered J]
    (F : J ⥤ CommRingCat.{u}) (c : Cocone F) (hc : IsColimit c)
    (i : J) (A : Type u) [CommRing A] [Algebra (F.obj i) A]
    [Algebra.Etale (F.obj i) A]
    (h : letI : Algebra (F.obj i) c.pt := (c.ι.app i).hom.toAlgebra
      Module.FaithfullyFlat c.pt (c.pt ⊗[F.obj i] A)) :
    ∃ (j : J) (f : i ⟶ j),
      letI : Algebra (F.obj i) (F.obj j) := (F.map f).hom.toAlgebra
      Module.FaithfullyFlat (F.obj j) ((F.obj j) ⊗[F.obj i] A) := by
  letI : Algebra (F.obj i) c.pt := (c.ι.app i).hom.toAlgebra
  haveI := h
  let D := F.op ⋙ Scheme.Spec
  let d := Scheme.Spec.mapCone c.op
  have hd : IsLimit d := isLimitOfPreserves Scheme.Spec hc.op
  haveI (j : Jᵒᵖ) : IsAffine (D.obj j) :=
    inferInstanceAs (IsAffine (Spec (F.obj j.unop)))
  haveI {j k : Jᵒᵖ} (f : j ⟶ k) : IsAffineHom (D.map f) := inferInstance
  let p := Spec.map (CommRingCat.ofHom (algebraMap (F.obj i) A))
  haveI : Etale p := (HasRingHomProperty.Spec_iff (P := @Etale)).mpr
    (RingHom.etale_algebraMap.mpr inferInstance)
  let U : (D.obj (.op i)).Opens := ⟨Set.range p, p.isOpenMap.isOpen_range⟩
  have hu : d.π.app (.op i) ⁻¹ᵁ U = ⊤ := by
    apply SetLike.coe_injective
    change PrimeSpectrum.comap (algebraMap (F.obj i) c.pt) ⁻¹'
      Set.range (PrimeSpectrum.comap (algebraMap (F.obj i) A)) = Set.univ
    rw [← tensor_comap_range (F.obj i) c.pt A]
    exact Set.range_eq_univ.mpr (PrimeSpectrum.comap_surjective_of_faithfullyFlat
      (A := c.pt) (B := c.pt ⊗[F.obj i] A))
  obtain ⟨j, f, hj⟩ := AlgebraicGeometry.exists_map_eq_top D d hd U hu
  refine ⟨j.unop, f.unop, ?_⟩
  letI : Algebra (F.obj i) (F.obj j.unop) := (F.map f.unop).hom.toAlgebra
  apply Module.FaithfullyFlat.of_comap_surjective
  apply Set.range_eq_univ.mp
  rw [tensor_comap_range]
  exact congrArg (fun V : (D.obj j).Opens => (V : Set (D.obj j))) hj

end Ladic
