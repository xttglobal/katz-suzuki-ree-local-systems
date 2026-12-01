/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import Ladic.EllAdicFiniteConstantSystem
public import Ladic.ContinuousCoefficientSurjectivity
public import Ladic.KummerGlobalUnits

/-! The finite constant coefficient tower has surjective transitions on
every site object's sections, including global sections. -/

@[expose] public noncomputable section
open CategoryTheory Limits Opposite AlgebraicGeometry AlgebraicGeometry.Scheme
universe u
namespace Ladic
set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true
variable (X : Scheme.{u}) (p : ℕ) [Fact p.Prime]

def ellAdicFiniteCoefficientSystemIso :
    ellAdicFiniteConstantSystem X p ≅ padicLiftedCoefficientSystem X p ⋙
      sheafCompose (ProEt.topology X) (forget₂ RingCat Ab.{u + 1}) :=
  (ellAdicConstantSystemForgetIso X p).symm ≪≫
    Functor.isoWhiskerRight (padicConstantSystemIso X p)
      (sheafCompose (ProEt.topology X) (forget₂ RingCat Ab.{u + 1}))

theorem padicLiftedCoefficientSystem_sections_surjective
    {n m : ℕᵒᵖ} (f : n ⟶ m) (U : X.ProEtᵒᵖ) :
    Function.Surjective (((padicLiftedCoefficientSystem X p).map f).hom.app U) := by
  apply continuousMapCoefficientHom_surjective _ continuous_of_discreteTopology
  intro a
  obtain ⟨b, hb⟩ := ZMod.castHom_surjective (pow_dvd_pow p (leOfHom f.unop)) a.down
  exact ⟨ULift.up b, congrArg ULift.up hb⟩

theorem ellAdicFiniteConstantSystem_sections_surjective
    {n m : ℕᵒᵖ} (f : n ⟶ m) (U : X.ProEtᵒᵖ) :
    Function.Surjective (((ellAdicFiniteConstantSystem X p).map f).hom.app U) := by
  let E := sheafToPresheaf (ProEt.topology X) Ab.{u + 1} ⋙
    (CategoryTheory.evaluation X.ProEtᵒᵖ Ab.{u + 1}).obj U
  let e := Functor.isoWhiskerRight (ellAdicFiniteCoefficientSystemIso X p) E
  letI : Epi (((padicLiftedCoefficientSystem X p ⋙
      sheafCompose (ProEt.topology X) (forget₂ RingCat Ab.{u + 1})) ⋙ E).map f) :=
    (AddCommGrpCat.epi_iff_surjective _).mpr
      (padicLiftedCoefficientSystem_sections_surjective X p f U)
  have he : Epi (E.map ((ellAdicFiniteConstantSystem X p).map f)) :=
    epi_map_of_natIso e f
  exact (AddCommGrpCat.epi_iff_surjective _).mp he

theorem ellAdicFiniteConstantSystem_hZero_surjective
    {n m : ℕᵒᵖ} (f : n ⟶ m) :
    Function.Surjective (Sheaf.H.map.{u + 1, u + 1}
      ((ellAdicFiniteConstantSystem X p).map f) 0) :=
  sheafHZero_map_surjective_of_terminal (proetaleIdentityIsTerminal X) _
    (ellAdicFiniteConstantSystem_sections_surjective X p f _)

end Ladic
