/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import Mathlib.CategoryTheory.Sites.ConstantSheaf
public import Mathlib.CategoryTheory.Sites.LocallyBijective
public import Mathlib.Algebra.Category.Ring.Basic

/-! Constant diagrams and additive forgetting. Sheafification compatibility
is proved from local bijectivity, avoiding the general filtered-colimit and
multicospan instance search at a concrete large site. -/

@[expose] public noncomputable section
open CategoryTheory Limits
universe v u w
namespace Ladic
set_option backward.isDefEq.respectTransparency false

/-- Forgetting multiplication preserves sheafification because it changes
neither sections, local equality, nor local lifts. -/
def ringForgetAbPreservesSheafification
    {C : Type u} [Category.{v} C] (J : GrothendieckTopology C)
    [J.WEqualsLocallyBijective RingCat.{w}]
    [J.WEqualsLocallyBijective Ab.{w}] :
    J.PreservesSheafification (forget₂ RingCat Ab.{w}) where
  le P Q f hf := by
    change J.W (Functor.whiskerRight f (forget₂ RingCat Ab.{w}))
    obtain ⟨hi, hs⟩ := (J.W_iff_isLocallyBijective f).mp hf
    letI := hi
    letI := hs
    letI : Presheaf.IsLocallyInjective J
        (Functor.whiskerRight f (forget₂ RingCat Ab.{w})) := {
      equalizerSieve_mem x y h := Presheaf.equalizerSieve_mem J f x y h }
    letI : Presheaf.IsLocallySurjective J
        (Functor.whiskerRight f (forget₂ RingCat Ab.{w})) := {
      imageSieve_mem s := Presheaf.imageSieve_mem J f s }
    exact J.W_of_isLocallyBijective _

/-- Transport a constant diagram through a functor preserving
sheafification, with all site-dependent instances supplied explicitly. -/
def constantDiagramComposeIso
    {C : Type u} [Category.{v} C] (J : GrothendieckTopology C)
    {D B I : Type*} [Category D] [Category B] [Category I]
    (U : D ⥤ B) (F : I ⥤ D)
    [HasWeakSheafify J D] [HasWeakSheafify J B]
    [J.HasSheafCompose U] [J.PreservesSheafification U] :
    (F ⋙ constantSheaf J D) ⋙ sheafCompose J U ≅
      (F ⋙ U) ⋙ constantSheaf J B :=
  Functor.associator F (constantSheaf J D) (sheafCompose J U) ≪≫
    Functor.isoWhiskerLeft F (constantCommuteCompose J U) ≪≫
    (Functor.associator F U (constantSheaf J B)).symm

end Ladic
