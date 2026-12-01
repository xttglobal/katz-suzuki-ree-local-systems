/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import Ladic.ProetaleH1ZariskiLineInjective
public import Ladic.ProetaleH1LineClassification
public import Ladic.SchemeModuleProetaleLine
public import Ladic.ProetaleNativeLineUnit
public import Ladic.ModuleSheafULiftIsoDown

/-! Every rank-one geometric module is represented by one and only one
class in Mathlib's Ext-defined pro-etale H1(Gm). The converse is built
from its frame torsor and inverse-image unit. -/

@[expose] public noncomputable section
universe u
namespace Ladic
open CategoryTheory Opposite AlgebraicGeometry AlgebraicGeometry.Scheme
attribute [local instance] schemeOpenOverWeakSheafify schemeOpenOverLocallyBijective

variable (X : Scheme.{u}) (M : X.Modules)
  (q : M.LocalGeneratorsData.{u}) (hq : q.IsLocallyFreeData)
  (hI : ∀ i, (q.generators i).I = PUnit.{u+1})

include q hq hI

/-- The frame torsor of the realized geometric line has a cohomology class;
restricting its associated-line isomorphism and the proved unit recovers the
original scheme module. -/
theorem proetaleH1ZariskiLine_exists_class :
    ∃ x : Sheaf.H.{u+1,u+1} (largeProetaleMultiplicativeGroup X) 1,
      Nonempty (proetaleH1ZariskiLine X x ≅ M) := by
  obtain ⟨x, ⟨e⟩⟩ := proetaleH1AssociatedLine_exists_class X
    ((schemeModuleProetaleRealization X).obj M)
    (schemeModuleProetaleLineTrivializations X M q hq hI)
  let elift : moduleSheafULift.{u,u,u+1} (proetaleH1ZariskiLine X x) ≅
      moduleSheafULift.{u,u,u+1} M :=
    gmTorsorZariskiLiftIso X
      (proetaleH1FiberTorsor X (largeProetaleMultiplicativeGroup X) x) ≪≫
      (proetaleZariskiNativeModuleRestriction X).mapIso e ≪≫
      (proetaleNativeLineUnitIso X M q hq hI).symm
  exact ⟨x, ⟨moduleSheafULiftIsoDown.{u,u,u+1} elift⟩⟩

/-- A geometric line determines a unique class in the H1(Gm), without a
supplied torsor, algebraization or comparison hypothesis. -/
theorem proetaleH1ZariskiLine_existsUnique_class :
    ∃! x : Sheaf.H.{u+1,u+1} (largeProetaleMultiplicativeGroup X) 1,
      Nonempty (proetaleH1ZariskiLine X x ≅ M) := by
  obtain ⟨x, ⟨ex⟩⟩ := proetaleH1ZariskiLine_exists_class X M q hq hI
  refine ⟨x, ⟨ex⟩, ?_⟩
  rintro y ⟨ey⟩
  exact proetaleH1ZariskiLine_class_eq_of_iso X y x (ey ≪≫ ex.symm)

/-- Every geometric line lies in the image on scheme-module isomorphism
classes. -/
theorem proetaleH1ZariskiLineIsoClass_range :
    Quotient.mk (isIsomorphicSetoid X.Modules) M ∈
      Set.range (proetaleH1ZariskiLineIsoClass X) := by
  obtain ⟨x, ⟨e⟩⟩ := proetaleH1ZariskiLine_exists_class X M q hq hI
  exact ⟨x, Quotient.sound ⟨e⟩⟩

end Ladic
