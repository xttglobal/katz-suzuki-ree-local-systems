/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Full.ComponentModel.ReeAssemblyBuild

/-! # Ree assembly: component geometry of the origin and of a critical sheet, from chart pieces

Over an abstract completion `C` (constants `k₀ = Constants n`) and any chart model family
`mm` with residue rings `ReeChartResidue n k₀`:

* `geometry_of_finalPieces`: chart pieces whose reductions are the final
  `res_i ≫ c ≫ ν ≫ incl` give `ComponentGeometry mm j₀ j₁ c`;
* `originGeometry_of_pieces`: the origin affine piece plus cusp pieces on all critical charts give
  the origin component geometry;
* `sheetGeometry_of_pieces`: cusp pieces on all charts `i ≠ some p` plus the split piece on
  `some p` give the component geometry of the sheet `(p, β)`.
-/
noncomputable section
namespace Ree.ComponentModel.Assembly
open Polynomial Ladic CategoryTheory CategoryTheory.Limits AlgebraicGeometry Katz.ComponentModel
  Ree.ComponentModel.Nu Katz Ree.LaurentTower Katz.FiniteCoefficients Katz.GaussChartSpecialization
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1600000

local instance reeAssemblyComponentsFactThree : Fact (Nat.Prime 3) := ⟨by decide⟩

variable (n : ℕ)
local notation "k₀" => Ree.LaurentTower.Constants n
local notation "j₀" => reeResidueOpen n k₀

variable {A : Type} [Field A] [Algebra (LaurentSeries (Ree.LaurentTower.Constants n)) A]
  {w : Valuation (LaurentSeries (Ree.LaurentTower.Constants n)) NNReal}
  (C : LaurentAlgebraicCompletion (A := A) w)
  (m' M : ℕ) (hM : m' + 1 = M) (F : C.v.valuationSubring[X]) (hF : F.natDegree ≤ 3 * M)
  (hred : F.map (IsLocalRing.residue C.v.valuationSubring) = X ^ 2)
  (h₂ : (X ^ 2 : (Ree.LaurentTower.Constants n)[X]).natDegree ≤ 3 * M)
  {Ty : Type} [CommRing Ty] {T B : ChartLabels n → Type}
  [(i : ChartLabels n) → CommRing (T i)] [(i : ChartLabels n) → CommRing (B i)]
  (mm : ∀ i, ChartModelAlgebras Ty (T i) (B i) (ReeChartResidue n (Ree.LaurentTower.Constants n) i))
  {Q : Scheme.{0}} (j₁ : Spec (CommRingCat.of Ty) ⟶ Q)
  (generic : Q ⟶ asModel C.v.valuationSubring 3 M F hF)

local notation "incl" => Ree.ChartImage.closedFibreInclusion (asStructure C.v.valuationSubring 3 M F hF)
local notation "νC" => nuC C m' M hM F hF hred h₂

theorem geometry_of_finalPieces (c : ReeGaussianLabels n)
    (pieces : ∀ i, Nonempty (ChartPiece mm j₁ generic i
      (algebraicResidueInclusion j₀ i ≫ reeComponentContraction n c ≫ νC ≫ incl))) :
    Nonempty (Ree.ChartImage.ComponentGeometry mm j₀ j₁ (reeComponentContraction n c)) :=
  ⟨componentGeometry_of_charts n C m' M hM F hF hred h₂ mm j₁ c generic
    (fun i => (pieces i).some.chart) (fun i => (pieces i).some.chart_generic)
    (fun i => (pieces i).some.reduce)⟩

/-- Retarget a chart piece along an equality of targets. -/
def ChartPiece.retarget {I Ty' : Type} [CommRing Ty'] {T' B' D' : I → Type}
    [(i : I) → CommRing (T' i)] [(i : I) → CommRing (B' i)] [(i : I) → CommRing (D' i)]
    {mm' : ∀ i, ChartModelAlgebras Ty' (T' i) (B' i) (D' i)} {Q' : Scheme.{0}}
    {j₁' : Spec (CommRingCat.of Ty') ⟶ Q'} {𝒞 : Scheme.{0}} {generic' : Q' ⟶ 𝒞} {i : I}
    {t t' : Spec (CommRingCat.of (D' i)) ⟶ 𝒞} (P : ChartPiece mm' j₁' generic' i t) (h : t = t') :
    ChartPiece mm' j₁' generic' i t' :=
  ⟨P.chart, P.chart_generic, P.reduce.trans h⟩

include hM h₂ in
/-- **The origin component geometry** from the origin affine piece and the critical cusp pieces. -/
theorem originGeometry_of_pieces
    (affine : Nonempty (ChartPiece mm j₁ generic none (originAffineTarget n C M F hF hred)))
    (cusps : ∀ p, Nonempty (ChartPiece mm j₁ generic (some p) (cuspTarget n C M F hF hred (some p)))) :
    Nonempty (Ree.ChartImage.ComponentGeometry mm j₀ j₁ (reeComponentContraction n none)) := by
  apply geometry_of_finalPieces n C m' M hM F hF hred h₂ mm j₁ generic none
  intro i
  cases i with
  | none =>
    obtain ⟨P⟩ := affine
    exact ⟨P.retarget (originSelf_target n C m' M hM F hF hred h₂).symm⟩
  | some p =>
    obtain ⟨P⟩ := cusps p
    exact ⟨P.retarget (cusp_target n C m' M hM F hF hred h₂ (some p) none
      (criticalResidue_contraction_ne n p (by simp) (by simp))).symm⟩

include hM h₂ in
/-- **The component geometry of the critical sheet `(p, β)`** from cusp pieces on the charts
`i ≠ some p` and the split piece on `some p`. -/
theorem sheetGeometry_of_pieces (p : (FiniteConstants n)ˣ × FiniteConstants n) (β : Bool)
    (cusps : ∀ i, i ≠ some p → Nonempty (ChartPiece mm j₁ generic i (cuspTarget n C M F hF hred i)))
    (split : Nonempty (SplitPiece mm j₁ generic (some p) (factorProj n β p) (factorProj n (!β) p)
      (splitSelfTarget n C M F hF hred) (splitOtherTarget n C M F hF hred))) :
    Nonempty (Ree.ChartImage.ComponentGeometry mm j₀ j₁ (reeComponentContraction n (some (p, β)))) := by
  apply geometry_of_finalPieces n C m' M hM F hF hred h₂ mm j₁ generic (some (p, β))
  intro i
  by_cases hi : i = some p
  · subst hi
    obtain ⟨S⟩ := split
    refine ⟨⟨S.chart, S.chart_generic, ?_⟩⟩
    apply split_reduce n p β
    · exact S.reduce_self.trans (splitSelf_target n C m' M hM F hF hred h₂ β p).symm
    · exact S.reduce_other.trans (splitOther_target n C m' M hM F hF hred h₂ β p).symm
  · obtain ⟨P⟩ := cusps i hi
    refine ⟨P.retarget (cusp_target n C m' M hM F hF hred h₂ i (some (p, β)) ?_).symm⟩
    cases i with
    | none => exact originResidue_contraction_ne n (by simp)
    | some q =>
      have hq : q ≠ p := fun h => hi (by rw [h])
      exact criticalResidue_contraction_ne n q (by simp [hq]) (by simp [hq])

end Ree.ComponentModel.Assembly

#print axioms Ree.ComponentModel.Assembly.geometry_of_finalPieces
#print axioms Ree.ComponentModel.Assembly.originGeometry_of_pieces
#print axioms Ree.ComponentModel.Assembly.sheetGeometry_of_pieces
