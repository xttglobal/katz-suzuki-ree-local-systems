/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import Mathlib.Algebra.Category.ModuleCat.Sheaf.Colimits
public import Mathlib.Algebra.Category.ModuleCat.Sheaf.Abelian
public import Mathlib.Algebra.Category.ModuleCat.Presheaf.Colimits
public import Mathlib.CategoryTheory.Abelian.Exact
public import Mathlib.CategoryTheory.Sites.Abelian
public import Mathlib.Algebra.Category.Grp.Abelian
public import Mathlib.Algebra.Homology.QuasiIso
public import Mathlib.Algebra.Homology.ShortComplex.ShortExact

@[expose] public section

/-! # Exactness of the module-sheaf forgetful functor

Module sheafification commutes with forgetting to abelian sheaves. Its
invertible counit transports colimit preservation from presheaves to
sheaves. Combined with Mathlib's finite-limit preservation, this proves
exactness and detects exact sequences and quasi-isomorphisms. This is
published Stacks Lemmas 18.14.1 and 18.14.2. No geometric inverse image
or closed pushforward exactness is assumed.
-/

open CategoryTheory Limits

noncomputable section

universe u v r w a b

set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true

namespace Ladic

variable {C : Type u} [Category.{v} C] {J : GrothendieckTopology C}
    (R : Sheaf J RingCat.{r}) [HasSheafify J Ab.{w}]
    [J.WEqualsLocallyBijective Ab.{w}]

/-- Colimits of module sheaves commute with forgetting the module structure. -/
instance moduleToSheaf_preservesColimitsOfShape (K : Type a) [Category.{b} K]
    [HasColimitsOfShape K Ab.{w}] :
    PreservesColimitsOfShape K (SheafOfModules.toSheaf.{w} R) where
  preservesColimit {F} := by
    let L := PresheafOfModules.sheafification.{w} (𝟙 R.obj)
    let adj := PresheafOfModules.sheafificationAdjunction.{w} (𝟙 R.obj)
    let P := F ⋙ SheafOfModules.forget R ⋙ PresheafOfModules.restrictScalars (𝟙 R.obj)
    haveI : PreservesColimitsOfShape K (L ⋙ SheafOfModules.toSheaf.{w} R) :=
      preservesColimitsOfShape_of_natIso
        (PresheafOfModules.sheafificationCompToSheaf.{w} (𝟙 R.obj)).symm
    haveI : PreservesColimit (P ⋙ L) (SheafOfModules.toSheaf.{w} R) :=
      preservesColimit_of_preserves_colimit_cocone
        (isColimitOfPreserves L (colimit.isColimit P))
        (isColimitOfPreserves (L ⋙ SheafOfModules.toSheaf.{w} R) (colimit.isColimit P))
    let e : P ⋙ L ≅ F := Functor.isoWhiskerLeft F (asIso adj.counit)
    exact preservesColimit_of_iso_diagram (SheafOfModules.toSheaf.{w} R) e

instance moduleToSheaf_preservesFiniteColimits :
    PreservesFiniteColimits (SheafOfModules.toSheaf.{w} R) where
  preservesFiniteColimits _ := inferInstance

instance moduleToSheaf_preservesHomology :
    (SheafOfModules.toSheaf.{w} R).PreservesHomology :=
  Functor.preservesHomology_of_preservesEpis_and_kernels _

/-- Exactness can be checked on the underlying abelian sheaves. -/
theorem moduleToSheaf_exact_iff (S : ShortComplex (SheafOfModules.{w} R)) :
    (S.map (SheafOfModules.toSheaf.{w} R)).Exact ↔ S.Exact :=
  ⟨fun h => Functor.reflects_exact_of_faithful (SheafOfModules.toSheaf R) S h, fun h => h.map _⟩

/-- A module-sheaf epimorphism is an epimorphism of underlying abelian sheaves. -/
theorem moduleToSheaf_epi_iff {M N : SheafOfModules.{w} R} (f : M ⟶ N) :
    Epi ((SheafOfModules.toSheaf.{w} R).map f) ↔ Epi f :=
  (SheafOfModules.toSheaf.{w} R).epi_map_iff_epi f

theorem moduleToSheaf_shortExact_iff (S : ShortComplex (SheafOfModules.{w} R)) :
    (S.map (SheafOfModules.toSheaf.{w} R)).ShortExact ↔ S.ShortExact := by
  constructor
  · intro h
    exact { exact := (moduleToSheaf_exact_iff R S).mp h.exact
            mono_f := (SheafOfModules.toSheaf R).mono_of_mono_map h.mono_f
            epi_g := (SheafOfModules.toSheaf R).epi_of_epi_map h.epi_g }
  · intro h
    exact h.map_of_exact _

/-- Quasi-isomorphisms can be checked after forgetting the module structure. -/
theorem moduleToSheaf_quasiIso_iff {ι : Type*} {c : ComplexShape ι}
    {M N : HomologicalComplex (SheafOfModules.{w} R) c} (f : M ⟶ N) :
    QuasiIso (((SheafOfModules.toSheaf.{w} R).mapHomologicalComplex c).map f) ↔
      QuasiIso f :=
  HomologicalComplex.quasiIso_map_iff_of_preservesHomology f _

end Ladic
