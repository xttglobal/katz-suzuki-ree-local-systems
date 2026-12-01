/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import Ladic.ProetaleNativeLineSource
public import Ladic.SchemeModuleProetaleRealization
public import Ladic.ProetaleZariskiModuleCounit
public import Ladic.PullbackLocalLineAdjunct

/-! The ringed-site realization of a rank-one scheme module has local
structural-unit trivializations and hence a structural Gm frame torsor. -/

@[expose] public noncomputable section
universe u
namespace Ladic
open CategoryTheory Opposite AlgebraicGeometry AlgebraicGeometry.Scheme TopologicalSpace
set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true
attribute [local instance] nativeLineOverWeakSheafify nativeLineOverLocallyBijective

variable (X : Scheme.{u}) (M : X.Modules) (q : M.LocalGeneratorsData.{u})
  (hq : q.IsLocallyFreeData) (hI : ∀ i, (q.generators i).I = PUnit.{u+1})

/-- The given local basis becomes a structural-unit trivialization
through the slice inverse-image comparison. -/
def schemeModuleProetaleLocalLineIso (i : q.I) :
    ((schemeModuleProetaleRealization X).obj M).over
        ((opensToProetale X).obj (q.X i)) ≅
      SheafOfModules.unit ((frameCoefficientRing (largeProetaleStructureRing X)).over
        ((opensToProetale X).obj (q.X i))) :=
  pullbackLocalLineIso (proetaleZariskiRingMap X) (q.X i)
    ((proetaleZariskiCoefficientEquivalence X).functor.obj
      (moduleSheafULift.{u,u,u+1} M))
    (proetaleNativeLineSourceIso X M q hq hI i)

/-- Local line data on the pro-etale site. The same Zariski opens cover;
ULift changes only the indexing universe required by that site. -/
def schemeModuleProetaleLineTrivializations :
    ModuleLineTrivializationData (largeProetaleStructureRing X)
      ((schemeModuleProetaleRealization X).obj M) where
  I := ULift.{u+1} q.I
  X i := (opensToProetale X).obj (q.X i.down)
  coversTop V := by
    have hqX : IsOpenCover q.X :=
      (Opens.coversTop_iff (X : Type u) q.X).mp q.coversTop
    apply (ProEt.topology X).superset_covering _
      ((opensToProetale_coversTop X q.X hqX) V)
    rintro W f ⟨i, ⟨g⟩⟩
    exact ⟨ULift.up i, ⟨g⟩⟩
  trivialization i := (schemeModuleProetaleLocalLineIso X M q hq hI i.down).symm

/-- The frame torsor of the realized line, acted on by the large geometric
multiplicative-group sheaf. Local nonemptiness is proved by the preceding
Zariski trivializations. -/
def schemeModuleProetaleFrameTorsor :
    AbelianSheafTorsor (largeProetaleMultiplicativeGroup X) :=
  (moduleFrameTorsor (largeProetaleStructureRing X)
    ((schemeModuleProetaleRealization X).obj M)
    (schemeModuleProetaleLineTrivializations X M q hq hI)).restrictIso
      (largeProetaleStructureUnitsIso X).symm

end Ladic
