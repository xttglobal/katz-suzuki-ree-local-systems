/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Ladic.CoefficientCartesianOpenBaseChange
import Ladic.CoefficientOpenComposition

/-! Extension by zero with its map to the ambient sheaf commutes with
restriction to an open Cartesian square. The identification is recovered
from the extension/restriction counit, which fixes its normalization. -/
noncomputable section
namespace Katz.FiniteCompact
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry Ladic
set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true
set_option quotPrecheck false
set_option maxHeartbeats 1400000
variable (E : Type) [Field E] [TopologicalSpace E] [IsTopologicalRing E]
variable {X Y V W : Scheme} (g : W ⟶ V) (j' : W ⟶ X) (j : V ⟶ Y) (f : X ⟶ Y)
  [IsOpenImmersion j'] [IsOpenImmersion j] (h : IsPullback g j' j f)
local notation "MSh" => SheafOfModules.{1} (largeCoefficientRing Y E)
local notation "F" => largeCoefficientPullback E f
local notation "L" => largeCoefficientOpenExtension E j'
local notation "R" => largeCoefficientOpenRestriction E j'
local notation "adj" => largeCoefficientOpenExtensionAdjunction E j'
local notation "ext₀" => largeCoefficientOpenExtension E j
local notation "res₀" => largeCoefficientOpenRestriction E j
local notation "adj₀" => largeCoefficientOpenExtensionAdjunction E j
local notation "seq₀" => largeCoefficientOpenBoundarySequence E j
local notation "seq" => largeCoefficientOpenBoundarySequence E j'

include h in
private theorem restrictedCounit_iso (M : MSh) :
    IsIso ((R).map ((F).map ((seq₀ M).f))) := by
  let Q := largeCoefficientPullback E g
  let cmp : F ⋙ R ≅ res₀ ⋙ Q :=
    Functor.isoWhiskerLeft F (largeCoefficientOpenRestrictionIsoPullback E j') ≪≫
    largeCoefficientPullbackCompIso E j' f ≪≫
    eqToIso (congrArg (largeCoefficientPullback E) h.w.symm) ≪≫
    (largeCoefficientPullbackCompIso E g j).symm ≪≫
    Functor.isoWhiskerRight (largeCoefficientOpenRestrictionIsoPullback E j).symm Q
  apply (NatIso.isIso_map_iff cmp (seq₀ M).f).mpr
  exact Q.map_isIso ((res₀).map ((adj₀).counit.app M))

include h in
def boundaryRestrictionIso (M : MSh) :
    (F).obj (seq₀ M).X₁ ≅ (seq ((F).obj M)).X₁ := by
  let N := (F).obj (seq₀ M).X₁
  let u : N ⟶ (F).obj M := (F).map (seq₀ M).f
  let e := (largeCoefficientOpenExtensionBaseChangeIso E g j' j f h).app ((res₀).obj M)
  haveI : IsIso ((adj).counit.app N) := (adj).isIso_counit_app_of_iso e
  haveI : IsIso ((R).map u) := restrictedCounit_iso E g j' j f h M
  exact (asIso ((adj).counit.app N)).symm ≪≫ (L).mapIso (asIso ((R).map u))

theorem boundaryRestriction_counit (M : MSh) :
    (boundaryRestrictionIso E g j' j f h M).hom ≫ (seq ((F).obj M)).f = (F).map (seq₀ M).f := by
  let N := (F).obj (seq₀ M).X₁
  let u : N ⟶ (F).obj M := (F).map (seq₀ M).f
  let e := (largeCoefficientOpenExtensionBaseChangeIso E g j' j f h).app ((res₀).obj M)
  haveI : IsIso ((adj).counit.app N) := (adj).isIso_counit_app_of_iso e
  change (inv ((adj).counit.app N) ≫ (L).map ((R).map u)) ≫ (adj).counit.app ((F).obj M) = u
  rw [Category.assoc,show (L).map ((R).map u) ≫ (adj).counit.app ((F).obj M) = (adj).counit.app N ≫ u from (adj).counit.naturality u,IsIso.inv_hom_id_assoc]

end Katz.FiniteCompact
