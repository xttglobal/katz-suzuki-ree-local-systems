/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Ladic.CoherentCoefficientSchemeIsoNativeExtForward
import Ladic.CoherentCoefficientSchemeIsoNativeExtBijective
import Ladic.CoherentProetaleAbSchemeIsoFixedBoundaryConnecting
import Ladic.ShortComplexForwardFunctorSquare
import Ladic.ModuleSheafExact

/-! A forward map of the short exact coefficient sequence with identity
boundary action fixes the same LES connecting image. The Ext map is
canceled using its proved bijectivity. -/
noncomputable section
namespace Ladic
open CategoryTheory Limits Opposite AlgebraicGeometry AlgebraicGeometry.Scheme
universe u
variable (L : Type u) [CommRing L] [Module.IsTorsionFree ℤ L]
  [TopologicalSpace L] [IsTopologicalRing L] {X : Scheme.{u}}
set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true
attribute [local irreducible] largeCoefficientGlobalCohomology
  torsionFreeGlobalCohomologyForgetDerivedIso coefficientGlobalCohomologyExtAddEquiv
  proetaleAbSchemeIsoExtMap coefficientPushforwardGlobalCohomologyIso
  largeCoefficientPushforwardUnderlyingIso

theorem coefficientGlobalCohomologyBoundary_ext_coordinate
    (S : ShortComplex (SheafOfModules.{u+1} (largeCoefficientRing X L)))
    (hS : S.ShortExact) (n : ℕ)
    (x : (largeCoefficientGlobalCohomology L X n).obj S.X₃) :
    coefficientGlobalCohomologyExtAddEquiv L X S.X₁ (n+1)
      (coefficientGlobalCohomologyBoundary L X S hS n x) =
    sheafCohomologyBoundary (S.map (SheafOfModules.toSheaf (largeCoefficientRing X L)))
      ((moduleToSheaf_shortExact_iff (largeCoefficientRing X L) S).mpr hS) n
      (coefficientGlobalCohomologyExtAddEquiv L X S.X₃ n x) :=
  (coefficientGlobalCohomologyExtAddEquiv L X S.X₁ (n+1)).apply_symm_apply _

theorem coefficientSchemeIsoForward_fixedConnecting
    (e : X ≅ X) (S : ShortComplex (SheafOfModules.{u+1} (largeCoefficientRing X L)))
    (hS : S.ShortExact) (φ : S ⟶ S.map (largeCoefficientPushforward L e.hom))
    (n : ℕ)
    (h3 : forwardGlobalCohomologyTransport (largeCoefficientPushforward L e.hom)
      (largeCoefficientGlobalCohomology L X n)
      (largeCoefficientSchemeIsoGlobalCohomologyIso L e n) φ.τ₃ = 𝟙 _)
    (x : (largeCoefficientGlobalCohomology L X n).obj S.X₃) :
    forwardGlobalCohomologyTransport (largeCoefficientPushforward L e.hom)
      (largeCoefficientGlobalCohomology L X (n+1))
      (largeCoefficientSchemeIsoGlobalCohomologyIso L e (n+1)) φ.τ₁
      (coefficientGlobalCohomologyBoundary L X S hS n x) =
    coefficientGlobalCohomologyBoundary L X S hS n x := by
  let U := SheafOfModules.toSheaf.{u+1} (largeCoefficientRing X L)
  let Q := proetaleAbPushforward e.hom
  let ψ := shortComplexForwardFunctorSquare (largeCoefficientPushforward L e.hom)
    U Q (largeCoefficientPushforwardUnderlyingIso L e.hom) S φ
  let hSU := (moduleToSheaf_shortExact_iff (largeCoefficientRing X L) S).mpr hS
  let EX1 := coefficientGlobalCohomologyExtAddEquiv L X S.X₁ (n+1)
  let EX3 := coefficientGlobalCohomologyExtAddEquiv L X S.X₃ n
  let y := coefficientGlobalCohomologyBoundary L X S hS n x
  let r := forwardGlobalCohomologyTransport (largeCoefficientPushforward L e.hom)
    (largeCoefficientGlobalCohomology L X (n+1))
    (largeCoefficientSchemeIsoGlobalCohomologyIso L e (n+1)) φ.τ₁
  have h3x := ConcreteCategory.congr_hom h3 x
  have hk3 : proetaleAbSchemeIsoExtMap e (U.obj S.X₃) n (EX3 x) =
      Sheaf.H.map ψ.τ₃ n (EX3 x) := by
    have hc := coefficientSchemeIsoNativeExt_forward L e S.X₃ φ.τ₃ n x
    have hfx : (coefficientPushforwardGlobalCohomologyIso L e.hom n).hom.app S.X₃
        ((largeCoefficientGlobalCohomology L X n).map φ.τ₃ x) = x := h3x
    exact (congrArg (fun q => proetaleAbSchemeIsoExtMap e (U.obj S.X₃) n (EX3 q))
      hfx.symm).trans hc
  have hδ := coefficientGlobalCohomologyBoundary_ext_coordinate L S hS n x
  have hkδ := proetaleAbSchemeIsoExtMap_fixedBoundary_connecting e (S.map U)
    hSU ψ n (EX3 x) hk3
  apply EX1.injective
  apply (coefficientSchemeIsoNativeExtCohomology_bijective L e S.X₁ (n+1)).injective
  calc
    _ = Sheaf.H.map ψ.τ₁ (n+1) (EX1 y) :=
      coefficientSchemeIsoNativeExt_forward L e S.X₁ φ.τ₁ (n+1) y
    _ = Sheaf.H.map ψ.τ₁ (n+1) (sheafCohomologyBoundary (S.map U) hSU n (EX3 x)) :=
      congrArg (Sheaf.H.map ψ.τ₁ (n+1)) hδ
    _ = proetaleAbSchemeIsoExtMap e (U.obj S.X₁) (n+1)
        (sheafCohomologyBoundary (S.map U) hSU n (EX3 x)) := hkδ.symm
    _ = _ := congrArg (proetaleAbSchemeIsoExtMap e (U.obj S.X₁) (n+1)) hδ.symm

end Ladic
