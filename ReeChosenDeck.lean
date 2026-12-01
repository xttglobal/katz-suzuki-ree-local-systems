/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import ReeChosenChartModels
import ReeOriginConstantTransition
import ReeCriticalConstantTransition
import ReeGeometrySelectedInterface
import ReeAssembleChartTransitions
import ReeOriginDeckSquares
import ReeCriticalDeckSquares
import ReeGeometryDeckMaps

/-! The two deck moves on the same chosen chart data and bounded models. -/
noncomputable section
namespace Ree.LaurentTower
open Ladic Polynomial AlgebraicGeometry Katz.GaussChartSpecialization
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1400000
set_option synthInstance.maxHeartbeats 180000

variable {n : ℕ} (hn : 1 ≤ n)
variable {L k : Type} [Field L] [CharP L 3] [IsAlgClosed L] [Field k] [CharP k 3]
    [Algebra (firstField n) L]
variable (v : Valuation L NNReal) [(firstCoordinateValuation n).HasExtension v]
variable (constants : k →+* L) (tower : Extension n →+* L)
variable (ht : ∀ x : firstField n, tower (x : Extension n) = algebraMap (firstField n) L x)
variable (units : ∀ x : k, x ≠ 0 → v (constants x) = 1)
variable (red : GaussSectionReduction v constants units)

local notation "s" => tower (originalClusterS n)
local notation "sv" => originalChartPoleUnit v tower ht
local notation "A" => OriginalLocalFourierProductAlgebra n s
local notation "cs" => geometryCentres hn tower
local notation "rs" => geometryScales hn v constants tower ht
local notation "e" => originalReeChosenModels hn v constants tower ht
local notation "M" => fun i => canonicalChartModel v constants (cs i) (rs i) A
  (ReeChartResidue n k i) units red (e i)
local notation "σ" => RingEquiv.refl L
local notation "hv" => (fun _ : L => rfl)
local notation "fix" => (fun _ : k => rfl)

def originalReeDeckAmbient (quadratic : Bool) (d : ZMod 3) : A ≃+* A :=
  if quadratic then originalProductQuadraticDeckEquiv n s (sv).ne_zero
  else originalProductCubicDeckEquiv n s d

def originalReeDeckPair (quadratic : Bool) (d : ZMod 3) :
    CompactPairAut (originalGeometryFibreOpen n s (sv).ne_zero) :=
  if quadratic then originalGeometryFibreQuadraticDeck n s _
  else originalGeometryFibreCubicDeck n s _ d

theorem originalReeDeckPair_affine (quadratic : Bool) (d : ZMod 3) :
    (originalReeDeckPair v tower ht quadratic d).affine.hom =
      Spec.map (CommRingCat.ofHom (originalReeDeckAmbient v tower ht quadratic d).toRingHom) := by
  cases quadratic
  · unfold originalReeDeckPair originalReeDeckAmbient
    simp only [Bool.false_eq_true, ↓reduceIte, originalProductCubicDeckEquiv_hom]
    exact originalGeometryFibreCubicDeck_affine n s _ d
  · unfold originalReeDeckPair originalReeDeckAmbient
    simp only [↓reduceIte, originalProductQuadraticDeckEquiv_hom]
    exact originalGeometryFibreQuadraticDeck_affine n s _

private theorem deckSquare_of_restriction
    {R G S : Type} [CommRing R] [CommRing G] [CommRing S]
    (g : S →+* S) (c : G →+* S) (r : R →+* G) (u : R →+* R)
    (f : R →+* S) (hf : c.comp r = f)
    (hs : g.comp f = f.comp u) :
    g.comp (c.comp r) = c.comp (r.comp u) :=
  (congrArg (fun f => g.comp f) hf).trans
    (hs.trans ((congrArg (fun f => f.comp u) hf).symm.trans (RingHom.comp_assoc u r c)))

/-- A model transition for either literal deck map on the original
affine algebra, with its residual action. -/
theorem originalReeDeckChartTransition (quadratic : Bool) (d : ZMod 3) :
    ∃ t : ChartModelTransition (M),
      t.ambient = originalReeDeckAmbient v tower ht quadratic d ∧
      t.residual = (originalReeDeckResidue n quadratic d).residualAction k := by
  classical
  let data := originalReeDeckResidue n quadratic d
  let ambient := originalReeDeckAmbient v tower ht quadratic d
  let d' := if quadratic then 0 else d
  have ho :
      let X := originalOriginPureRestrict v n sv (geometryChart_pole_value v tower ht)
      (reeOriginPureAction v σ hv quadratic d').toRingHom.comp X =
        X.comp ambient.toRingHom := by
    cases quadratic
    · exact originalOriginCubicDeckSquare v n sv (geometryChart_pole_value v tower ht) d
    · exact originalOriginQuadraticDeckSquare v n sv (geometryChart_pole_value v tower ht)
  have hc (i : ReeCriticalLabel n) :
      let X := reeCriticalGaussianRestrict v n s (originalExactCriticalGaussian hn v constants tower ht i)
      (reeCriticalPureAction v σ hv false quadratic d').toRingHom.comp X =
        X.comp ambient.toRingHom := by
    cases quadratic
    · exact originalCriticalCubicDeckSquare v n s _ d
    · exact originalCriticalQuadraticDeckSquare v n s _ (sv).ne_zero
  have allSquares (i : ChartLabels n) :
      (reeCanonicalConstantAction v constants units σ hv fix (data.sign i)
        (data.residueAction k i) (data.residueAction_base k i)).toRingHom.comp
        ((e (data.chartPerm i)).toRingHom.comp ((M) (data.chartPerm i)).restrict) =
        (e i).toRingHom.comp (((M) i).restrict.comp ambient.toRingHom) := by
    cases i with
    | none =>
      let Gc := reeOriginConstantModel v constants
      let X := originalOriginPureRestrict v n sv (geometryChart_pole_value v tower ht)
      have model := reeOriginConstantModel_natural v constants units σ hv fix quadratic d'
      have nat := transportReePureSquare Gc.toRingEquiv
        X X (reeOriginPureAction v σ hv quadratic d') _ ambient model ho
      exact deckSquare_of_restriction _ (e none).toRingHom
        (originalReeChartRestriction hn v constants tower ht none) ambient.toRingHom _
        (originalReeChosenOriginRestriction hn v constants tower ht) nat
    | some i =>
      let Gc := reeCriticalConstantModel v constants
      let X := reeCriticalGaussianRestrict v n s (originalExactCriticalGaussian hn v constants tower ht i)
      have model := reeCriticalConstantModel_natural v constants units σ hv fix false quadratic d'
      have nat := transportReePureSquare Gc.toRingEquiv
        X X (reeCriticalPureAction v σ hv false quadratic d') _ ambient model (hc i)
      exact deckSquare_of_restriction _ (e (some i)).toRingHom
        (originalReeChartRestriction hn v constants tower ht (some i)) ambient.toRingHom _
        (originalReeChosenCriticalRestriction hn v constants tower ht i) nat
  exact ⟨assembleReeChartTransition v constants units red A (ReeChartResidue n k) cs rs e
    data.chartPerm ambient σ hv fix data.sign (data.residueAction k) (data.residueAction_base k) allSquares,
    rfl, rfl⟩

end Ree.LaurentTower
