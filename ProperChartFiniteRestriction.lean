/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import ChartCohomologyCoefficientMaps
import ChartProperRestrictionMaps
import FiniteChartImageRecovery

/-! Restrict proper cohomology to all of a family's analytic charts. The
finite test groups are concrete sheaf Ext groups; the two proper curves
in the comparison use exactly the same target at each torsion level and
after passage to rational coefficients. -/
noncomputable section
namespace Katz.AnalyticSite
open CategoryTheory CategoryTheory.Limits Opposite AlgebraicGeometry Ladic Katz.Affinoid
open Katz.FiniteCoefficients
set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true
set_option quotPrecheck false
set_option maxHeartbeats 600000
set_option Elab.async false
set_option synthInstance.maxHeartbeats 120000
set_option maxRecDepth 6000
variable {I : Type} (V : I → TatePair.{0}) (ℓ : ℕ) [Fact ℓ.Prime]
local notation "J(" i ")" => TatePair.etaleTopology (V i)
local notation "Cyc(" r ")" => AddCommGrpCat.of (ULift.{1} (ZMod (ℓ^r)))
abbrev chartLevel (r : ℕ) := ∀ i, Sheaf.H.{1,1} ((constantSheaf J(i) Ab.{1}).obj Cyc(r)) 1
instance chartLevel_module (r : ℕ) : Module (ZMod (ℓ^r)) (chartLevel V ℓ r) := by
  letI (i : I) : Module (ZMod (ℓ^r)) (Sheaf.H.{1,1} ((constantSheaf J(i) Ab.{1}).obj Cyc(r)) 1) :=
    additiveFunctorScalarModule (constantSheaf J(i) Ab.{1} ⋙ Sheaf.functorH.{1,1} J(i) 1)
      _ (liftedFiniteCyclicMultiplication.{1} (ℓ^r))
  exact Pi.module _ _ _

variable (P : Scheme.{0}) (G : ∀ i, (TatePair.Neighborhood (V i))ᵒᵖ ⥤ Over P)
local notation "K" => Scheme.etaleTopology.over P
local instance bigSiteGrothendieck : IsGrothendieckAbelian.{1} (Sheaf K Ab.{1}) := by
  have : EssentiallySmall.{1} (Over P) := inferInstance
  exact Sheaf.isGrothendieckAbelian_of_essentiallySmall _ _
def nativeChartLevel (G : ∀ i, (TatePair.Neighborhood (V i))ᵒᵖ ⥤ Over P) (h : ∀ i, (G i).IsCocontinuous (TatePair.etaleTopology (V i)) (Scheme.etaleTopology.over P)) (r : ℕ) : ellAdicFiniteHOne P ℓ r →+ chartLevel V ℓ r :=
  AddMonoidHom.pi fun i => letI := h i; ((geometricCohomologyNat (G i) J(i) K 1).app Cyc(r)).hom.comp
    (nativeFiniteBigEtaleHOne P ℓ r).toAddMonoidHom

def chartLevelMap {r s : ℕ} (a : Cyc(r) ⟶ Cyc(s)) :
    chartLevel V ℓ r →+ chartLevel V ℓ s := AddMonoidHom.pi fun i =>
  (Sheaf.H.map ((constantSheaf J(i) Ab.{1}).map a) 1).comp (Pi.evalAddMonoidHom _ i)

variable (lift : ∀ i, (G i).IsCocontinuous (TatePair.etaleTopology (V i)) (Scheme.etaleTopology.over P))
attribute [local irreducible] geometricCohomologyNat nativeFiniteBigEtaleHOne

def nativeFiniteCoefficientMap {r s : ℕ} (a : Cyc(r) ⟶ Cyc(s)) :
    ellAdicFiniteHOne P ℓ r →+ ellAdicFiniteHOne P ℓ s :=
  Sheaf.H.map ((constantSheaf (Scheme.ProEt.topology P) Ab.{1}).map a) 1

set_option linter.unusedSectionVars false
private theorem abNat_apply {F H : Ab.{1} ⥤ Ab.{1}} (u : F ⟶ H) {A B : Ab.{1}}
    (a : A ⟶ B) (x : F.obj A) : H.map a (u.app A x) = u.app B (F.map a x) :=
  (ConcreteCategory.congr_hom (u.naturality a) x).symm

private theorem chartComponent_naturality
    (i : I) {r s : ℕ} (a : Cyc(r) ⟶ Cyc(s))
    (H : constantSheaf K Ab.{1} ⋙ Sheaf.functorH.{1,1} K 1 ⟶
         constantSheaf J(i) Ab.{1} ⋙ Sheaf.functorH.{1,1} J(i) 1)
    (x : ellAdicFiniteHOne P ℓ r) :
    Sheaf.H.map ((constantSheaf J(i) Ab.{1}).map a) 1
      ((H.app Cyc(r)) (nativeFiniteBigEtaleHOne P ℓ r x)) =
      (H.app Cyc(s)) (nativeFiniteBigEtaleHOne P ℓ s (nativeFiniteCoefficientMap ℓ P (r:=r) (s:=s) a x)) :=
  by
    let big := constantSheaf K Ab.{1} ⋙ Sheaf.functorH.{1,1} K 1
    let chart := constantSheaf J(i) Ab.{1} ⋙ Sheaf.functorH.{1,1} J(i) 1
    change chart.map a (H.app Cyc(r) (nativeFiniteBigEtaleHOne P ℓ r x)) =
      H.app Cyc(s) (nativeFiniteBigEtaleHOne P ℓ s (nativeFiniteCoefficientMap ℓ P (r:=r) (s:=s) a x))
    rw [abNat_apply (F := big) (H := chart) H a]
    apply congrArg (fun z : big.obj Cyc(s) => H.app Cyc(s) z)
    exact (nativeFiniteBigEtaleHOne_naturality P ℓ r s a x).symm

include lift in
theorem nativeChartLevel_coefficients {r s : ℕ} (a : Cyc(r) ⟶ Cyc(s)) (x : ellAdicFiniteHOne P ℓ r) :
    chartLevelMap V ℓ (r := r) (s := s) a (nativeChartLevel V ℓ P G lift r x) =
      nativeChartLevel V ℓ P G lift s (nativeFiniteCoefficientMap ℓ P (r := r) (s := s) a x) :=
  funext fun i => by
    letI := lift i
    exact chartComponent_naturality V ℓ P i (r:=r) (s:=s) a (geometricCohomologyNat (G i) J(i) K 1) x

include lift in
def nativeChartRational := ordinaryChartRational ℓ (chartLevel V ℓ) (nativeChartLevel V ℓ P G lift)

end Katz.AnalyticSite
