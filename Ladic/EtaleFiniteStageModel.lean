/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import Mathlib.RingTheory.Smooth.NoetherianDescent
public import Mathlib.Algebra.Category.Ring.FinitePresentation
public import Mathlib.RingTheory.Noetherian.Basic
public import Mathlib.RingTheory.TensorProduct.Maps

@[expose] public section
open CategoryTheory CategoryTheory.Limits
open scoped TensorProduct
universe u
namespace Ladic
set_option backward.isDefEq.respectTransparency false

/-- An étale algebra over a filtered ring colimit is the base change of
an étale algebra at a finite stage. A noetherian model over the integers
supplies finitely presented coefficient data. -/
theorem etale_exists_stage_model {J : Type u} [SmallCategory J] [IsFiltered J]
    (F : J ⥤ CommRingCat.{u}) (c : Cocone F) (hc : IsColimit c)
    (A : Type u) [CommRing A] [Algebra c.pt A] [Algebra.Etale c.pt A] :
    ∃ (i : J) (A₀ : Type u) (_ : CommRing A₀) (_ : Algebra (F.obj i) A₀),
      Algebra.Etale (F.obj i) A₀ ∧
      letI : Algebra (F.obj i) c.pt := (c.ι.app i).hom.toAlgebra
      Nonempty (A ≃ₐ[c.pt] c.pt ⊗[F.obj i] A₀) := by
  let Z := ULift.{u} ℤ
  letI : Algebra Z c.pt := ULift.algebra' ℤ c.pt
  haveI : IsNoetherianRing Z := isNoetherianRing_of_ringEquiv ℤ ULift.ringEquiv.symm
  have hZ (T : CommRingCat.{u}) (f g : CommRingCat.of Z ⟶ T) : f = g := by
    apply CommRingCat.hom_ext
    apply RingHom.ext
    rintro ⟨n⟩
    change f.hom (n : Z) = g.hom (n : Z)
    exact (map_intCast f.hom n).trans (map_intCast g.hom n).symm
  obtain ⟨B₀, A₀, hA₀, hBA, hfg, he, ⟨e⟩⟩ :=
    Algebra.Etale.exists_subalgebra_fg Z c.pt A
  letI := hA₀
  letI := hBA
  haveI := he
  haveI : Algebra.FiniteType Z B₀ := (Subalgebra.fg_iff_finiteType B₀).mp hfg
  haveI : Algebra.FinitePresentation Z B₀ :=
    Algebra.FinitePresentation.of_finiteType.mp inferInstance
  let α : (Functor.const J).obj (CommRingCat.of Z) ⟶ F :=
    { app i := CommRingCat.ofHom ((Int.castRingHom (F.obj i)).comp ULift.ringEquiv.toRingHom)
      naturality _ _ _ := hZ _ _ _ }
  let f₀ : CommRingCat.of Z ⟶ CommRingCat.of B₀ :=
    CommRingCat.ofHom (algebraMap Z B₀)
  let g₀ : CommRingCat.of B₀ ⟶ c.pt := CommRingCat.ofHom B₀.val.toRingHom
  obtain ⟨i, g, hgZ, hg⟩ :=
    RingHom.EssFiniteType.exists_eq_comp_ι_app_of_isColimit
      (CommRingCat.of Z) F α f₀ c hc
      (RingHom.finitePresentation_algebraMap.mpr inferInstance) g₀ (fun _ => hZ _ _ _)
  letI : Algebra B₀ (F.obj i) := g.hom.toAlgebra
  letI : Algebra (F.obj i) c.pt := (c.ι.app i).hom.toAlgebra
  haveI : IsScalarTower B₀ (F.obj i) c.pt := .of_algebraMap_eq (fun b =>
    congrArg (fun k : CommRingCat.of B₀ ⟶ c.pt => k.hom b) hg)
  refine ⟨i, (F.obj i) ⊗[B₀] A₀, inferInstance, inferInstance, inferInstance, ?_⟩
  exact ⟨e.trans (Algebra.TensorProduct.cancelBaseChange B₀ (F.obj i) c.pt c.pt A₀).symm⟩

end Ladic
