/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import Ladic.OpenExtensionNeighborhood
public import Ladic.CoefficientOpenExtension

@[expose] public section
open CategoryTheory Limits Opposite AlgebraicGeometry AlgebraicGeometry.Scheme
universe u
namespace Ladic
set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true

/-- The continuous-coefficient extension by zero has zero sections on an
affine object all of whose points specialize into the closed complement. -/
theorem largeCoefficientOpenExtension_sections_isZero_on_specializing
    {X Y : Scheme.{u}} (K : Type u) [CommRing K] [TopologicalSpace K] [IsTopologicalRing K]
    (j : Y ⟶ X) [IsOpenImmersion j]
    (M : SheafOfModules.{u + 1} (largeCoefficientRing Y K))
    (V : X.ProEt) [IsAffine V.left] (Z : Set V.left) (hZ : IsClosed Z)
    (hdis : Disjoint (Set.range j) (V.hom '' Z))
    (hsp : ∀ p : V.left, ∃ q ∈ Z, p ⤳ q) :
    IsZero (((largeCoefficientOpenExtension K j).obj M).val.obj (op V)) := by
  let e := (largeCoefficientOpenExtensionCompForgetIso K j).app M
  let eV := ((sheafToPresheaf (ProEt.topology X) Ab.{u + 1}).mapIso e).app (op V)
  have hz := proetaleOpenExtension_isZero_on_specializing j
    ((SheafOfModules.toSheaf (largeCoefficientRing Y K)).obj M) V Z hZ hdis hsp
  have hzero := hz.of_iso eV
  apply ModuleCat.isZero_iff_subsingleton.mpr
  exact AddCommGrpCat.subsingleton_of_isZero hzero

end Ladic
