/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import SuzukiInertiaPoint
import SuzukiFourierCoverInclusion
import SuzukiDescendedFibre

/-! Geometric point functoriality produces the inertia action on the
descended Suzuki character stalk itself. The only abstract input here
is the composition law for transport on sections of a coefficient sheaf. -/
noncomputable section
namespace Suzuki.InertiaPoint
open CategoryTheory AlgebraicGeometry AlgebraicGeometry.Scheme Polynomial Ladic
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true

def specAut {K F : Type} [Field K] [Field F] [Algebra K F] (σ : F ≃ₐ[K] F) :=
  Spec.map (CommRingCat.ofHom σ.toRingHom)

def GeometricPointTransport : Prop :=
  ∀ {K F E : Type} [Field K] [Field F] [Algebra K F] [IsAlgClosed F]
    [Field E] [TopologicalSpace E] [IsTopologicalRing E]
    {S : Scheme} (b : Spec (.of F) ⟶ S) (A : SheafOfModules.{1} (largeCoefficientRing S E))
    (hb : ∀ σ : F ≃ₐ[K] F, specAut σ ≫ b = b),
    ∃ ρ : Representation E (F ≃ₐ[K] F) ((pointSections E b).obj A),
      ∀ σ, ρ σ = ((pointSectionsAction E b (specAut σ) (hb σ)).app A).hom

variable (n : ℕ) {k Ω : Type} [Field k] [CharP k 2] [Field Ω] [IsAlgClosed Ω]
  [Algebra k (Base n)] [Algebra k (SecondExtension GeometricConstants n)]
  [IsScalarTower k (Base n) (SecondExtension GeometricConstants n)]
  [Algebra (Base n) Ω] [Algebra (SecondExtension GeometricConstants n) Ω]
  [IsScalarTower (Base n) (SecondExtension GeometricConstants n) Ω]

theorem fourierRepresentation (v : Valuation Ω NNReal) (ℓ : ℕ) [Fact ℓ.Prime]
    (functoriality : GeometricPointTransport) :
    let E := fourthCoefficientField ℓ
    let f := DescendedFibre.family (k := k) n
    let y := b (k := k) (Ω := Ω) n
    let A := CoverInclusion.V f ℓ
    ∃ ρ : Representation E (ChartInertia.preserving (B := Base n) v) ((pointSections E y).obj A),
      ∀ σ : ChartInertia.preserving (B := Base n) v,
        ρ σ = ((pointSectionsAction E y (specAut σ.val) (fixed (k := k) n σ.val)).app A).hom := by
  obtain ⟨ρ, hρ⟩ := functoriality (K := Base n) (b (k := k) (Ω := Ω) n)
    (CoverInclusion.V (DescendedFibre.family (k := k) n) ℓ) (fixed (k := k) n)
  exact ⟨ρ.comp (ChartInertia.preserving v).subtype, fun σ => hρ σ.val⟩

end Suzuki.InertiaPoint
