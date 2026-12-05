/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Full.ComponentModel.ReeAssemblyCore
import Full.ComponentModel.GlueComponentModel
import Full.Mathlib.FiniteHenselian

/-! # Ree assembly: component geometry from chart maps, over an abstract completion

`C : LaurentAlgebraicCompletion w` with constants `k₀ = Constants n`, `O = C.v.valuationSubring`,
`𝒞 = asModel O 3 M F hF` (`F̄ = X²`), `ν = nuC`. For the residue charts of `P₀`:

* `originSelf_target`: on the origin chart, followed by the origin contraction,
  `res ≫ c ≫ νC ≫ incl = Spec (originResidueGaussianEquiv.symm ∘ affineReduction) ≫ asAffineChart`;
* `cusp_target`: whenever `res_i ≫ c` is the constant point at infinity,
  `res_i ≫ c ≫ νC ≫ incl = Spec ((k₀ → D_i) ∘ cuspReduction) ≫ asInfinityChart`;
* `splitSelf_target`, `splitOther_target`: on the critical chart `some p` followed by the
  contraction of the sheet `(p, β)`, on the factor `β` the affine reduction, on the other factor
  the cusp;
* `split_reduce`: these two factor equations give the full equation on `Spec (B × B)`;
* `componentGeometry_of_charts`: the `ComponentGeometry` from chart maps with these reductions.
-/
noncomputable section
namespace Ree.ComponentModel.Assembly
open Polynomial Ladic CategoryTheory CategoryTheory.Limits AlgebraicGeometry Katz.ComponentModel
  Ree.ComponentModel.Nu Katz Ree.LaurentTower Katz.FiniteCoefficients Katz.GaussChartSpecialization
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1600000

local instance reeAssemblyBuildFactThree : Fact (Nat.Prime 3) := ⟨by decide⟩

variable (n : ℕ)
local notation "k₀" => Ree.LaurentTower.Constants n
local notation "Bk" => QuadraticASCurveAlgebra k₀
local notation "j₀" => reeResidueOpen n k₀

variable {A : Type} [Field A] [Algebra (LaurentSeries (Ree.LaurentTower.Constants n)) A]
  {w : Valuation (LaurentSeries (Ree.LaurentTower.Constants n)) NNReal} (C : LaurentAlgebraicCompletion (A := A) w)
  (m' M : ℕ) (hM : m' + 1 = M) (F : C.v.valuationSubring[X]) (hF : F.natDegree ≤ 3 * M)
  (hred : F.map (IsLocalRing.residue C.v.valuationSubring) = X ^ 2)
  (h₂ : (X ^ 2 : (Ree.LaurentTower.Constants n)[X]).natDegree ≤ 3 * M)

local notation "incl" => Ree.ChartImage.closedFibreInclusion (asStructure C.v.valuationSubring 3 M F hF)
local notation "νC" => nuC C m' M hM F hF hred h₂

theorem originSelf_target :
    algebraicResidueInclusion j₀ none ≫ reeComponentContraction n none ≫ νC ≫ incl =
      Spec.map (CommRingCat.ofHom ((originResidueGaussianEquiv k₀).symm.toAlgHom.toRingHom.comp
        (completionAffineReduction C F hred))) ≫ asAffineChart C.v.valuationSubring 3 M F hF := by
  have h := affineChart_nuC C m' M hM F hF hred h₂
  rw [← Category.assoc, originResidue_contraction_self]
  refine (Category.assoc _ _ _).trans ?_
  refine (congrArg (originResidueChart n ≫ ·) (Category.assoc _ _ _)).trans ?_
  refine (congrArg (originResidueChart n ≫ ·) h).trans ?_
  exact (Category.assoc _ _ _).symm.trans
    (congrArg (· ≫ asAffineChart C.v.valuationSubring 3 M F hF) (Spec.map_comp _ _).symm)

theorem cusp_target (i : ChartLabels n) (c : ReeGaussianLabels n)
    (h : algebraicResidueInclusion j₀ i ≫ reeComponentContraction n c =
      Spec.map (CommRingCat.ofHom ((algebraMap (Polynomial k₀) (ReeChartResidue n k₀ i)).comp Polynomial.C)) ≫
        gaussianInfinityPoint) :
    algebraicResidueInclusion j₀ i ≫ reeComponentContraction n c ≫ νC ≫ incl =
      Spec.map (CommRingCat.ofHom (((algebraMap (Polynomial k₀) (ReeChartResidue n k₀ i)).comp Polynomial.C).comp
        (cuspReduction C M F hred))) ≫ asInfinityChart C.v.valuationSubring 3 M F hF := by
  rw [← Category.assoc, h, Category.assoc, infinityPoint_nuC, ← Category.assoc, ← Spec.map_comp]
  rfl

/-- The projection of `D_{some p} = B × B` onto factor `β`. -/
def factorProj (β : Bool) (p : (FiniteConstants n)ˣ × FiniteConstants n) :
    ReeChartResidue n k₀ (some p) →+* Bk :=
  match β with
  | false => RingHom.fst Bk Bk
  | true => RingHom.snd Bk Bk

theorem factorProj_eval (β : Bool) (p : (FiniteConstants n)ˣ × FiniteConstants n) :
    Spec.map (CommRingCat.ofHom (factorProj n β p)) ≫
        Spec.map (CommRingCat.ofHom (Pi.evalRingHom (ReeChartResidue n k₀) (some p))) =
      Spec.map (CommRingCat.ofHom (gaussianFactor n (some (p, β)))) := by
  rw [← Spec.map_comp]
  cases β <;> rfl

theorem splitSelf_target (β : Bool) (p : (FiniteConstants n)ˣ × FiniteConstants n) :
    Spec.map (CommRingCat.ofHom (factorProj n β p)) ≫ algebraicResidueInclusion j₀ (some p) ≫
        reeComponentContraction n (some (p, β)) ≫ νC ≫ incl =
      Spec.map (CommRingCat.ofHom (completionAffineReduction C F hred)) ≫
        asAffineChart C.v.valuationSubring 3 M F hF := by
  rw [algebraicResidueInclusion, Category.assoc, ← Category.assoc (Spec.map _) (Spec.map _),
    factorProj_eval, ← Category.assoc (Spec.map _) j₀, ← Category.assoc _ _ (νC ≫ incl),
    Category.assoc (Spec.map _) j₀, gaussian_contraction_self, Category.assoc]
  exact affineChart_nuC C m' M hM F hF hred h₂

theorem splitOther_target (β : Bool) (p : (FiniteConstants n)ˣ × FiniteConstants n) :
    Spec.map (CommRingCat.ofHom (factorProj n (!β) p)) ≫ algebraicResidueInclusion j₀ (some p) ≫
        reeComponentContraction n (some (p, β)) ≫ νC ≫ incl =
      Spec.map (CommRingCat.ofHom ((algebraMap k₀ Bk).comp (cuspReduction C M F hred))) ≫
        asInfinityChart C.v.valuationSubring 3 M F hF := by
  have hne : some (p, !β) ≠ (some (p, β) : ReeGaussianLabels n) := by
    cases β <;> simp
  rw [algebraicResidueInclusion, Category.assoc, ← Category.assoc (Spec.map _) (Spec.map _),
    factorProj_eval, ← Category.assoc (Spec.map _) j₀, ← Category.assoc _ _ (νC ≫ incl),
    Category.assoc (Spec.map _) j₀, gaussian_contraction_ne n hne, Category.assoc,
    infinityPoint_nuC, ← Category.assoc, ← Spec.map_comp]
  rfl

/-- Two factor equations on `Spec (B × B)` give the full equation. -/
theorem split_reduce {X : Scheme.{0}} (p : (FiniteConstants n)ˣ × FiniteConstants n) (β : Bool)
    (f g : Spec (CommRingCat.of (ReeChartResidue n k₀ (some p))) ⟶ X)
    (hβ : Spec.map (CommRingCat.ofHom (factorProj n β p)) ≫ f =
      Spec.map (CommRingCat.ofHom (factorProj n β p)) ≫ g)
    (hnβ : Spec.map (CommRingCat.ofHom (factorProj n (!β) p)) ≫ f =
      Spec.map (CommRingCat.ofHom (factorProj n (!β) p)) ≫ g) : f = g := by
  rw [← cancel_epi (coprodSpec Bk Bk)]
  apply coprod.hom_ext
  · rw [coprodSpec_inl_assoc, coprodSpec_inl_assoc]
    cases β
    · exact hβ
    · exact hnβ
  · rw [coprodSpec_inr_assoc, coprodSpec_inr_assoc]
    cases β
    · exact hnβ
    · exact hβ

/-! ## Targets of the chart reductions -/

/-- The affine target on the origin chart. -/
def originAffineTarget :
    Spec (CommRingCat.of (ReeChartResidue n k₀ none)) ⟶ asModel C.v.valuationSubring 3 M F hF :=
  Spec.map (CommRingCat.ofHom ((originResidueGaussianEquiv k₀).symm.toAlgHom.toRingHom.comp
    (completionAffineReduction C F hred))) ≫ asAffineChart C.v.valuationSubring 3 M F hF

/-- The cusp target on a chart `i`: `(w, V) ↦ (0, 0)` through `k₀ → D_i`. -/
def cuspTarget (i : ChartLabels n) :
    Spec (CommRingCat.of (ReeChartResidue n k₀ i)) ⟶ asModel C.v.valuationSubring 3 M F hF :=
  Spec.map (CommRingCat.ofHom (((algebraMap (Polynomial k₀) (ReeChartResidue n k₀ i)).comp Polynomial.C).comp
    (cuspReduction C M F hred))) ≫ asInfinityChart C.v.valuationSubring 3 M F hF

/-- The split target on the own factor: the affine chart of the closed fibre. -/
def splitSelfTarget : Spec (CommRingCat.of Bk) ⟶ asModel C.v.valuationSubring 3 M F hF :=
  Spec.map (CommRingCat.ofHom (completionAffineReduction C F hred)) ≫
    asAffineChart C.v.valuationSubring 3 M F hF

/-- The split target on the other factor: the cusp. -/
def splitOtherTarget : Spec (CommRingCat.of Bk) ⟶ asModel C.v.valuationSubring 3 M F hF :=
  Spec.map (CommRingCat.ofHom ((algebraMap k₀ Bk).comp (cuspReduction C M F hred))) ≫
    asInfinityChart C.v.valuationSubring 3 M F hF

/-- The valuation ring of a Laurent algebraic completion is Henselian. -/
theorem completion_henselian : HenselianLocalRing C.v.valuationSubring := by
  haveI : CompleteSpace (CompletedAlgClosure.Base C.v) := C.complete
  exact LaurentComp.henselian_of_complete C.v

/-- **Component geometry from chart maps**, for the contraction `c`. -/
def componentGeometry_of_charts {Ty : Type} [CommRing Ty] {T B : ChartLabels n → Type}
    [(i : ChartLabels n) → CommRing (T i)] [(i : ChartLabels n) → CommRing (B i)]
    (mm : ∀ i, ChartModelAlgebras Ty (T i) (B i) (ReeChartResidue n k₀ i))
    {Q : Scheme.{0}} (j₁ : Spec (CommRingCat.of Ty) ⟶ Q) (c : ReeGaussianLabels n)
    (generic : Q ⟶ asModel C.v.valuationSubring 3 M F hF)
    (chart : ∀ i, Spec (CommRingCat.of (B i)) ⟶ asModel C.v.valuationSubring 3 M F hF)
    (chart_generic : ∀ i, Spec.map (CommRingCat.ofHom (mm i).generic) ≫ chart i =
      Spec.map (CommRingCat.ofHom (mm i).restrict) ≫ j₁ ≫ generic)
    (reduce : ∀ i, Spec.map (CommRingCat.ofHom (mm i).reduce) ≫ chart i =
      algebraicResidueInclusion j₀ i ≫ reeComponentContraction n c ≫ νC ≫ incl) :
    Ree.ChartImage.ComponentGeometry mm j₀ j₁ (reeComponentContraction n c) :=
  letI := completion_henselian n C
  haveI := nuC_isIntegralHom C m' M hM F hF hred h₂
  haveI := nuC_universallyInjective C m' M hM F hF hred h₂
  haveI := nuC_surjective C m' M hM F hF hred h₂
  { Base := C.v.valuationSubring
    total := asModel C.v.valuationSubring 3 M F hF
    structureMap := asStructure C.v.valuationSubring 3 M F hF
    generic := generic
    chart := chart
    chart_generic := chart_generic
    ν := νC
    reduce_comm := fun i => by
      rw [reduce i]
      simp only [Category.assoc] }

end Ree.ComponentModel.Assembly

namespace Ree.ComponentModel.Assembly
open CategoryTheory AlgebraicGeometry Katz.GaussChartSpecialization

variable {I Ty : Type} [CommRing Ty] {T B D : I → Type}
  [(i : I) → CommRing (T i)] [(i : I) → CommRing (B i)] [(i : I) → CommRing (D i)]
  (mm : ∀ i, ChartModelAlgebras Ty (T i) (B i) (D i)) {Q : Scheme.{0}}
  (j₁ : Spec (CommRingCat.of Ty) ⟶ Q)

/-- A chart map `Spec B_i ⟶ 𝒞` over the generic map, with prescribed reduction `target`. -/
structure ChartPiece {𝒞 : Scheme.{0}} (generic : Q ⟶ 𝒞) (i : I)
    (target : Spec (CommRingCat.of (D i)) ⟶ 𝒞) : Type 1 where
  chart : Spec (CommRingCat.of (B i)) ⟶ 𝒞
  chart_generic : Spec.map (CommRingCat.ofHom (mm i).generic) ≫ chart =
    Spec.map (CommRingCat.ofHom (mm i).restrict) ≫ j₁ ≫ generic
  reduce : Spec.map (CommRingCat.ofHom (mm i).reduce) ≫ chart = target

/-- A chart map on a chart whose residue ring splits through two projections `D_i → E`, with
prescribed reductions on each projection. -/
structure SplitPiece {𝒞 : Scheme.{0}} (generic : Q ⟶ 𝒞) (i : I) {E : Type} [CommRing E]
    (projSelf projOther : D i →+* E) (targetSelf targetOther : Spec (CommRingCat.of E) ⟶ 𝒞) :
    Type 1 where
  chart : Spec (CommRingCat.of (B i)) ⟶ 𝒞
  chart_generic : Spec.map (CommRingCat.ofHom (mm i).generic) ≫ chart =
    Spec.map (CommRingCat.ofHom (mm i).restrict) ≫ j₁ ≫ generic
  reduce_self : Spec.map (CommRingCat.ofHom projSelf) ≫
    Spec.map (CommRingCat.ofHom (mm i).reduce) ≫ chart = targetSelf
  reduce_other : Spec.map (CommRingCat.ofHom projOther) ≫
    Spec.map (CommRingCat.ofHom (mm i).reduce) ≫ chart = targetOther

end Ree.ComponentModel.Assembly

#print axioms Ree.ComponentModel.Assembly.originSelf_target
#print axioms Ree.ComponentModel.Assembly.cusp_target
#print axioms Ree.ComponentModel.Assembly.splitSelf_target
#print axioms Ree.ComponentModel.Assembly.splitOther_target
#print axioms Ree.ComponentModel.Assembly.split_reduce
#print axioms Ree.ComponentModel.Assembly.componentGeometry_of_charts
