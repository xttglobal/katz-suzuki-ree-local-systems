/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import Ladic.CoefficientSchemeIsoGlobalCohomology
public import Ladic.ContinuousCoefficientSurjectivity

/-! Exact coefficient direct image survives domain-isomorphism transport
and an equality of scheme morphisms. -/

@[expose] public noncomputable section
namespace Ladic
open CategoryTheory Limits AlgebraicGeometry
universe u
set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true
variable (L : Type u) [CommRing L] [TopologicalSpace L] [IsTopologicalRing L]
  {X Y Z : Scheme.{u}}

theorem coherentLargeCoefficientSchemeIsoDomainPushforward_preservesHomology
    (e : X ≅ Y) (q : Y ⟶ Z)
    [(largeCoefficientPushforward L q).PreservesHomology] :
    (largeCoefficientPushforward L (e.hom ≫ q)).PreservesHomology := by
  letI : (largeCoefficientPushforward L q).PreservesEpimorphisms :=
    Functor.preservesEpimorphisms_of_map_exact _ (fun _ h => h.map _)
  letI : (largeCoefficientPushforward L (e.hom ≫ q)).PreservesEpimorphisms :=
    { preserves := fun φ hφ => by
        letI := hφ
        haveI : Epi ((largeCoefficientPushforward L e.hom ⋙
            largeCoefficientPushforward L q).map φ) := inferInstance
        exact epi_map_of_natIso (largeCoefficientPushforwardCompIso L e.hom q).symm φ }
  exact Functor.preservesHomology_of_preservesEpis_and_kernels _

theorem coherentLargeCoefficientPushforward_preservesHomology_of_morphismEq
    (f g : X ⟶ Y) (h : f = g)
    [(largeCoefficientPushforward L f).PreservesHomology] :
    (largeCoefficientPushforward L g).PreservesHomology := by
  cases h
  infer_instance

end Ladic
