/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import Ladic.ProetaleCover
public import Mathlib.CategoryTheory.Sites.LocallyBijective
public import Mathlib.CategoryTheory.Sites.LeftExact
public import Mathlib.CategoryTheory.Sites.ConstantSheaf

@[expose] public section
open CategoryTheory AlgebraicGeometry AlgebraicGeometry.Scheme
universe u
namespace Ladic
set_option backward.isDefEq.respectTransparency false
variable (X : Scheme.{u}) (A : Type (u + 1)) [TopologicalSpace A]

/-- Continuous set-valued sections on the small pro-étale site. -/
noncomputable def proetaleContinuousSet : Sheaf (ProEt.topology X) (Type (u + 1)) :=
  ((ProEt.forget X ⋙ Over.forget _).sheafPushforwardContinuous _ _
    proetaleTopology).obj
    ⟨continuousMapPresheaf A, .of_le proetaleTopology_le_fpqcTopology
      (isSheaf_fpqcTopology_continuousMapPresheaf A)⟩

/-- The specified constant-section map into continuous sections. -/
noncomputable def proetaleConstantSetMap :
    (Functor.const X.ProEtᵒᵖ).obj A ⟶ (proetaleContinuousSet X A).obj where
  app U := ↾fun a => ContinuousMap.const U.unop.left a
  naturality := by intros; rfl

variable [DiscreteTopology A]

/-- Fibers of a discrete section are open and cover the site object. -/
theorem proetaleConstantSetMap_locallySurjective :
    Presheaf.IsLocallySurjective (ProEt.topology X) (proetaleConstantSetMap X A) where
  imageSieve_mem {U} s := by
    change C(U.left, A) at s
    let V (a : A) : U.left.Opens :=
      ⟨s ⁻¹' {a}, s.continuous.isOpen_preimage _ (isOpen_discrete _)⟩
    let W (a : A) : X.ProEt := ProEt.mk ((V a).ι ≫ U.hom)
    let f (a : A) : W a ⟶ U := MorphismProperty.Over.homMk (V a).ι rfl
    haveI (a : A) : Etale (f a).left := inferInstanceAs (Etale (V a).ι)
    have hc := proetale_etale_family_cover f (fun x => ⟨s x, ⟨⟨x, rfl⟩, rfl⟩⟩)
    apply (ProEt.topology X).superset_covering _ hc
    apply (Sieve.generate_le_iff _ _).mpr
    rintro T g ⟨a⟩
    refine ⟨a, ?_⟩
    apply ContinuousMap.ext
    intro x
    exact x.property.symm

omit [DiscreteTopology A] in
theorem proetaleConstantSetMap_locallyInjective :
    Presheaf.IsLocallyInjective (ProEt.topology X) (proetaleConstantSetMap X A) where
  equalizerSieve_mem {U} a b h := by
    classical
    by_cases hU : Nonempty U.unop.left
    · have hab : a = b := congrArg
        (fun f : C(U.unop.left, A) => f (Classical.choice hU)) h
      subst b
      simpa only [Presheaf.equalizerSieve_self_eq_top] using (ProEt.topology X).top_mem U.unop
    · letI : IsEmpty U.unop.left := not_nonempty_iff.mp hU
      exact (ProEt.topology X).superset_covering bot_le (ProEt.bot_mem_topology U.unop)

/-- For a discrete set, continuous sections are the constant sheaf. -/
noncomputable def proetaleDiscreteSetConstantIso :
    (constantSheaf (ProEt.topology X) (Type (u + 1))).obj A ≅
      proetaleContinuousSet X A := by
  haveI := proetaleConstantSetMap_locallySurjective X A
  haveI := proetaleConstantSetMap_locallyInjective X A
  haveI : IsIso ((presheafToSheaf (ProEt.topology X) (Type (u + 1))).map
      (proetaleConstantSetMap X A)) :=
    ((ProEt.topology X).W_iff _).mp ((ProEt.topology X).W_of_isLocallyBijective _)
  exact asIso ((presheafToSheaf (ProEt.topology X) (Type (u + 1))).map
    (proetaleConstantSetMap X A)) ≪≫ (sheafificationIso (proetaleContinuousSet X A)).symm

end Ladic
