/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import SuzukiGrossFourierLisse
import SuzukiGrossChartConstants
import SuzukiGrossMonodromyLisse
import SuzukiActualInertiaRepresentation

/-! The geometric action on the descended Fourier stalk. -/
noncomputable section
namespace Suzuki.GrossMonodromy
open AlgebraicGeometry CategoryTheory Ladic
set_option autoImplicit false
set_option pp.maxSteps 1500
set_option backward.defeqAttrib.useBackward true

section Lift
variable {k F Ω : Type} [Field k] [Field F] [Field Ω] [IsAlgClosed Ω]
  [Algebra k F] [Algebra F Ω] (u : Fˣ)

theorem nativeInertia_precompose (σ : Ω ≃ₐ[F] Ω) :
    nativeInertia (k := k) u σ =
      finiteEtaleFiberPrecompose (descendedPoint (k := k) u) (krullFieldSpecIso σ)
        (by rw [descendedPoint, ← Category.assoc, krullFieldSpecIso_base]) :=
  finiteEtaleBaseChangeFundamentalGroupMap_precompose _ _ _ (krullFieldSpecIso_base σ)
end Lift

local notation "kbar" => GeometricConstants
local notation "GrossBase" => LaurentSeries kbar
local notation "MarkedBase" => InertiaPoint.Base
local notation "M" => OuterChartField
variable (n : ℕ) {Ω : Type} [Field Ω] [IsAlgClosed Ω] [CharP Ω 2] [Algebra GrossBase Ω]
  (κ : kbarˣ) (v : Valuation Ω NNReal)
  (ℓ : ℕ) [Fact ℓ.Prime]

abbrev grossToDescendedAffine : multiplicativeLine kbar ⟶ Spec (.of (Polynomial kbar)) :=
  grossToDescendedSchemeMap n κ ≫ affineInclusion kbar

section WithChart
attribute [local instance] constantsInMarkedBase

variable [aBase : Algebra (MarkedBase n) Ω] [aMΩ : Algebra (M n) Ω] [aKM : Algebra kbar (M n)]
  [towerConst : @IsScalarTower kbar (MarkedBase n) (M n) (constantsInMarkedBase n).toSMul
    (inferInstance : SMul (MarkedBase n) (M n)) aKM.toSMul]
  [towerExt : @IsScalarTower (MarkedBase n) (M n) Ω
    (inferInstance : SMul (MarkedBase n) (M n)) aMΩ.toSMul aBase.toSMul]
  (hBase : aBase = scaledChartBaseAlgebra n κ Ω)

include hBase in
/-- Field automorphisms retain the same ring map after changing the
Laurent presentation of their base. -/
def presentedChartInertia :
    ChartInertia.preserving (B := GrossBase) v →*
      ChartInertia.preserving (B := MarkedBase n) v := by
  refine MonoidHom.mk' (fun σ => ⟨
    { σ.val.toRingEquiv with commutes' := fun x => ?_ }, σ.property⟩) ?_
  · have hx : algebraMap (MarkedBase n) Ω x = algebraMap GrossBase Ω (chartBaseInGross n κ x) :=
      congrArg (fun a : Algebra (MarkedBase n) Ω => a.algebraMap x) hBase
    rw [hx]
    exact σ.val.commutes _
  · intro σ τ
    apply Subtype.ext
    apply AlgEquiv.ext
    intro x
    rfl

abbrev normalizedGrossPoint := descendedPoint (k := kbar) (Ω := Ω) grossInverseUnit

include hBase in
omit [IsAlgClosed Ω] [CharP Ω 2] in
theorem grossPoint_scaledToFourier :
    normalizedGrossPoint (Ω := Ω) ≫ grossToDescendedAffine n κ =
      OuterFourier.b (k := kbar) (Ω := Ω) n := by
  let parameterPoint := fun a : Algebra (MarkedBase n) Ω =>
    Spec.map (CommRingCat.ofHom a.algebraMap) ≫
      Spec.map (CommRingCat.ofHom
        (Polynomial.aeval (R := kbar) (InertiaPoint.parameter n)⁻¹).toRingHom)
  have hParameter : InertiaPoint.b (k := kbar) (Ω := Ω) n = parameterPoint aBase :=
    @InertiaPoint.parameter_factors n kbar Ω _ _ (constantsInMarkedBase n) aKM
      towerConst aBase aMΩ towerExt
  exact (Category.assoc (normalizedGrossPoint (Ω := Ω)) _ _).symm.trans
    ((grossPoint_scaledToKatz n κ).trans
      ((congrArg parameterPoint hBase.symm).trans hParameter.symm))

local notation "F" => DescendedFibre.family (k := kbar) n
local notation "ξFourier" => @InertiaPoint.b n kbar Ω _ _ aKM aMΩ
local notation "ξGross" => normalizedGrossPoint (Ω := Ω)
local notation "y_over" => grossPoint_scaledToFourier n κ hBase

/-- The lisse realization of the descended Fourier sheaf on the
normalized Gross torus, on the same geometric stalk as the chart proof. -/
abbrev DescendedGrossMonodromy :=
  LisseStalkMonodromy (E := fourthCoefficientField ℓ) (grossToDescendedAffine n κ)
    ξGross ξFourier y_over (CoverInclusion.V F ℓ)

variable (G : DescendedGrossMonodromy (Ω := Ω) n κ ℓ hBase)
local notation "iInf" => chartInertiaToGeometric (k := kbar) grossInverseUnit
  (ChartInertia.preserving (B := GrossBase) v)
local notation "across" => presentedChartInertia n κ v hBase

local notation "localAction" => @OuterFourier.stalkRepresentation n kbar Ω _ _ _ _
  (constantsInMarkedBase n) aKM towerConst aBase aMΩ towerExt v ℓ _
local notation "localBorel" => @ChartInertia.borel n Ω _ aBase aMΩ towerExt v

/-- The same geometric field map fixes the parameter, viewed either over
the Gross presentation or over the chart base. -/
theorem presentedChartInertia_spec (σ : ChartInertia.preserving (B := GrossBase) v) :
    (krullFieldSpecIso σ.val).hom = InertiaPoint.specAut (across σ).val := by
  change Spec.map (CommRingCat.ofHom σ.val.toRingHom) =
    Spec.map (CommRingCat.ofHom (across σ).val.toRingHom)
  rfl

local notation "localFixed" => @InertiaPoint.fixed n kbar Ω _ _
  (constantsInMarkedBase n) aKM towerConst aBase aMΩ towerExt
local notation "localFieldMap" => @InertiaPoint.specAut (MarkedBase n) Ω _ _ aBase
local notation "localStalkAction" => @OuterFourier.stalkAction n Ω _ aMΩ kbar _ _ aKM aBase towerExt
  v (constantsInMarkedBase n) towerConst ℓ _

private theorem chartLocalRep_point (transport : InertiaPoint.GeometricPointTransport)
    (σ : ChartInertia.preserving (B := MarkedBase n) v) :
    localAction transport σ = CoverInclusion.geometricEnd F ℓ ξFourier
      (localFieldMap σ.val) (localFixed σ.val) :=
  @OuterFourier.stalkRepresentation_apply n kbar Ω _ _ _ _
    (constantsInMarkedBase n) aKM towerConst aBase aMΩ towerExt v ℓ _ transport σ

private theorem grossInertia_fixed (σ : ChartInertia.preserving (B := GrossBase) v) :
    (krullFieldSpecIso σ.val).hom ≫ ξGross = ξGross := by
  change (krullFieldSpecIso σ.val).hom ≫ descendedPoint (k := kbar) grossInverseUnit = _
  rw [descendedPoint, ← Category.assoc, krullFieldSpecIso_base]

theorem descendedGrossMonodromy_inertia
    (transport : InertiaPoint.GeometricPointTransport) :
    G.action.comp iInf = (localAction transport).comp across :=
  LisseStalkMonodromy.fourierRestriction F ℓ (grossToDescendedAffine n κ) ξGross ξFourier y_over G
    iInf ((localAction transport).comp across) (fun σ => krullFieldSpecIso σ.val)
    (grossInertia_fixed v) (fun σ => nativeInertia_precompose grossInverseUnit σ.val)
    (fun σ => localFieldMap (across σ).val) (fun σ => localFixed (across σ).val)
    (presentedChartInertia_spec n κ v hBase)
    (fun σ => chartLocalRep_point n v ℓ transport (across σ))

include hBase in
/-- The chosen chart field embedding viewed over the normalized Gross
base. Its underlying field map remains the map used on the Fourier stalk. -/
def presentedChartEmbedding :
    @AlgHom (MarkedBase n) (M n) Ω _ _ _ _ (scaledChartBaseAlgebra n κ Ω) := by
  let a := @IsScalarTower.toAlgHom (MarkedBase n) (M n) Ω _ _ _ _ aMΩ aBase towerExt
  exact @AlgHom.mk (MarkedBase n) (M n) Ω _ _ _ _ (scaledChartBaseAlgebra n κ Ω) a.toRingHom
    (fun x => (a.commutes x).trans (congrArg (fun b : Algebra (MarkedBase n) Ω => b.algebraMap x) hBase))

/-- The global monodromy meets the local kernel condition required by the
normalized Gross comparison. The sole hypothesis is the Borel
factorization proved by `Suzuki.OuterFourier.stalkRepresentation_factors`. -/
theorem descendedGrossMonodromy_kernel
    (transport : InertiaPoint.GeometricPointTransport)
    (factors : ∃ rB : Representation (fourthCoefficientField ℓ) (BorelGroup n)
      (OuterFourier.V (k := kbar) (Ω := Ω) n ℓ),
      rB.comp (localBorel) =
        localAction transport) :
    (chartBorelOverGross n κ Ω v (presentedChartEmbedding (Ω := Ω) n κ hBase)).ker ≤
      (G.action.comp iInf).ker := by
  obtain ⟨rB, hrB⟩ := factors
  intro σ hσ
  have hcomp := DFunLike.congr_fun (descendedGrossMonodromy_inertia n κ v ℓ hBase G transport) σ
  have hfact := DFunLike.congr_fun hrB (across σ)
  change (G.action.comp iInf) σ = 1
  refine hcomp.trans (hfact.symm.trans ?_)
  change rB (localBorel (across σ)) = 1
  have hb : localBorel (across σ) = 1 :=
    (@ChartInertia.borel_eq_one_iff n Ω _ aBase aMΩ towerExt v _).mpr (by
      have h := (chartBorelOverGross_eq_one_iff n κ Ω v _ σ).mp hσ
      exact h)
  rw [hb, map_one]

end WithChart
end Suzuki.GrossMonodromy
