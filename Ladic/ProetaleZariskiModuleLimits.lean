/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import Ladic.ProetaleZariskiModuleSite
public import Mathlib.CategoryTheory.Limits.Constructions.LimitsOfProductsAndEqualizers
public import Mathlib.CategoryTheory.Limits.Final
public import Mathlib.CategoryTheory.Sites.CoversTop.Basic

/-! The Zariski-to-pro-etale functor preserves finite limits and sends open
covers to pro-etale covering families. These facts permit the module
inverse-image slice and counit theorems to be applied. -/

@[expose] public noncomputable section
universe u
namespace Ladic
open CategoryTheory CategoryTheory.Limits Opposite AlgebraicGeometry AlgebraicGeometry.Scheme
  TopologicalSpace
set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true

variable (X : Scheme.{u})

/-- The full open subscheme is terminal in the pro-etale site. -/
def opensToProetale_top_isTerminal :
    IsTerminal ((opensToProetale X).obj (⊤ : X.Opens)) :=
  IsTerminal.ofUniqueHom
    (fun U => MorphismProperty.Over.homMk (U.hom ≫ X.topIso.inv) (by
      change (U.hom ≫ X.topIso.inv) ≫ X.topIso.hom = U.hom
      simp only [Category.assoc, Iso.inv_hom_id, Category.comp_id]))
    (by
      intro U f
      apply MorphismProperty.Over.Hom.ext
      apply (cancel_mono (⊤ : X.Opens).ι).mp
      exact f.w.trans (by simp))

instance opensToProetale_preservesTerminal :
    PreservesLimit (Functor.empty.{0} X.Opens) (opensToProetale X) := by
  let ht : IsTerminal (⊤ : X.Opens) :=
    IsTerminal.ofUniqueHom (fun _ => homOfLE le_top) (by intros; apply Subsingleton.elim)
  exact preservesLimit_of_preserves_limit_cone ht
    ((isLimitMapConeEmptyConeEquiv (opensToProetale X) (⊤ : X.Opens)).symm
      (opensToProetale_top_isTerminal X))

/-- Intersections and the full open give all finite-limit comparisons. -/
instance opensToProetale_preservesFiniteLimits :
    PreservesFiniteLimits (opensToProetale X) := by
  letI := preservesLimitsOfShape_pempty_of_preservesTerminal (opensToProetale X)
  exact preservesFiniteLimits_of_preservesTerminal_and_pullbacks (opensToProetale X)

/-- A Zariski open cover covers every object of the pro-etale site. -/
theorem opensToProetale_coversTop {I : Type u} (U : I → X.Opens)
    (hU : IsOpenCover U) :
    (ProEt.topology X).CoversTop (fun i => ProEt.mk (U i).ι) := by
  have hZ : (Opens.grothendieckTopology X).CoversTop U :=
    (Opens.coversTop_iff (X : Type u) U).mpr hU
  apply ((ProEt.topology X).coversTop_iff_of_isTerminal
    ((opensToProetale X).obj (⊤ : X.Opens)) (opensToProetale_top_isTerminal X) _).mpr
  exact (ProEt.topology X).superset_covering
    (Sieve.functorPushforward_ofObjects_le (opensToProetale X) U (⊤ : X.Opens))
    ((opensToProetale_coverPreserving X).cover_preserve (hZ ⊤))

end Ladic
