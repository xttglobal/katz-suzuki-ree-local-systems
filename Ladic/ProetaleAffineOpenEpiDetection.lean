/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import Ladic.SheafSliceEpiDetection
public import Ladic.ProetaleOpenExtension
public import Ladic.ProetaleEtaleFamily

@[expose] public noncomputable section
open CategoryTheory Limits AlgebraicGeometry AlgebraicGeometry.Scheme
universe u
namespace Ladic
set_option backward.isDefEq.respectTransparency false

theorem proetaleOpenRestriction_preservesEpimorphisms
    {X Y : Scheme.{u}} (j : Y ⟶ X) [IsOpenImmersion j] :
    (proetaleOpenRestriction j).PreservesEpimorphisms := by
  letI := abSheaf_over_preservesEpimorphisms (ProEt.topology X) (ProEt.mk j)
  unfold proetaleOpenRestriction
  infer_instance

theorem proetaleOpenRestriction_preservesProducts
    {X Y : Scheme.{u}} (j : Y ⟶ X) [IsOpenImmersion j] (I : Type) :
    PreservesLimitsOfShape (Discrete I) (proetaleOpenRestriction j) := by
  letI := (proetaleOpenExtensionAdjunction j).isRightAdjoint
  infer_instance

theorem proetaleAffineCover_coversTop (X : Scheme.{u}) :
    (ProEt.topology X).CoversTop (fun i => ProEt.mk (X.affineCover.f i)) := by
  letI (i : X.affineCover.I₀) : Etale (ProEt.mk (X.affineCover.f i)).hom :=
    inferInstanceAs (Etale (X.affineCover.f i))
  apply proetale_etale_family_coversTop
  intro x
  exact ⟨X.affineCover.idx x, X.affineCover.covers x⟩

/-- Epimorphisms are detected by restrictions to the affine charts of the
scheme; the argument uses covering sieves. -/
theorem proetaleAb_epi_of_affineOpenRestrictions (X : Scheme.{u})
    {F G : Sheaf (ProEt.topology X) Ab.{u + 1}} (φ : F ⟶ G)
    (hφ : ∀ i, Epi ((proetaleOpenRestriction (X.affineCover.f i)).map φ)) : Epi φ := by
  apply abSheaf_epi_of_coversTop (ProEt.topology X) (proetaleAffineCover_coversTop X) φ
  intro i
  let E := (proetaleSliceSheafEquivalence (ProEt.mk (X.affineCover.f i)) Ab.{u + 1}).functor
  let ψ := ((ProEt.topology X).overPullback Ab.{u + 1}
    (ProEt.mk (X.affineCover.f i))).map φ
  letI : Epi (E.map ψ) := hφ i
  exact E.epi_of_epi_map inferInstance

end Ladic
