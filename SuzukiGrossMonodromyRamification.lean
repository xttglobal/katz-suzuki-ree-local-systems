/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import SuzukiGrossMonodromyFields
import SuzukiChartInertia

/-! The decomposition group at the specified branch is the inertia image
on the regular fibre. This derives the statement about the fundamental
group from the point stabilizer of the completed-base-change component. -/
noncomputable section
namespace Suzuki.GrossMonodromy
open AlgebraicGeometry CategoryTheory Ladic
open Suzuki.ChartInertia

variable {k K Ω : Type} [Field k] [Field K] [Field Ω] [IsAlgClosed Ω]
  [Algebra k K] [Algebra K Ω]
  (u : Kˣ) (v : Valuation Ω NNReal)

/-- The uniform local Galois orbit theorem for finite étale schemes over a
complete valued field with algebraically closed residue field. A chosen
prolongation is preserved by all absolute Galois automorphisms, which extend
to the completed algebraic closure. For the completed fibre, its points over
a single component are the embeddings of that one finite separable field
into the geometric field. -/
def CompleteFibreInertiaOrbits : Prop :=
  ∀ (Y : FiniteEtaleOver (multiplicativeLine k))
    (p q : (finiteEtaleGeometricFiber (descendedPoint (k := k) (Ω := Ω) u)).obj Y),
    Set.range (completedFibrePoint u Y p).val = Set.range (completedFibrePoint u Y q).val ↔
      ∃ σ : preserving (B := K) v, ((nativeInertia (k := k) u σ.val).hom.app Y) p = q

variable (n : ℕ) (Y : FiniteEtaleOver (multiplicativeLine k))
  (action : G n →* Aut Y)
  (p : (finiteEtaleGeometricFiber (descendedPoint (k := k) (Ω := Ω) u)).obj Y)
  (regular : Function.Bijective (fun g : G n =>
    (finiteEtaleGeometricFiber (descendedPoint (k := k) (Ω := Ω) u)).map (action g).hom p))

/-- The exact content of Gross's Corollary to Theorem 1(a),(d) on the
marked wild point. Its stabilizer is the standard Borel for the Suzuki
plane coordinate, as in Giulietti–Korchmáros–Torres §3. -/
def GrossWildPointStabilizer : Prop :=
  ∀ g : G n,
    Set.range (completedFibrePoint u Y p).val =
      Set.range (completedFibrePoint u Y
        ((finiteEtaleGeometricFiber (descendedPoint (k := k) (Ω := Ω) u)).map
          (action g⁻¹).hom p)).val
    ↔ g ∈ (borelToSuzuki n).range

/-- The wild quotient has the Borel as its image. The input from Gross
is the stabilizer of the marked point, not a representation intertwiner
or the result of the completed-field comparison. -/
theorem nativeGrossWildRange
    (orbits : CompleteFibreInertiaOrbits (k := k) u v)
    (stabilizer : GrossWildPointStabilizer u n Y action p) :
    ((nativeGrossQuotient n u Y action p regular).comp
      (chartInertiaToGeometric u (preserving (B := K) v))).range =
      (borelToSuzuki n).range := by
  let i := chartInertiaToGeometric (k := k) u (preserving (B := K) v)
  let g := nativeGrossQuotient n u Y action p regular
  let F := finiteEtaleGeometricFiber (descendedPoint (k := k) (Ω := Ω) u)
  let e := torsorFiberEquiv F Y action p regular
  have eqPoint (σ : preserving (B := K) v) (x : G n) :
      g (i σ) = x ↔ ((i σ).hom.app Y) p = e x⁻¹ := by
    change (e.symm (((i σ).hom.app Y) p))⁻¹ = x ↔ _
    rw [inv_eq_iff_eq_inv, Equiv.symm_apply_eq]
  ext x
  change (∃ σ : preserving (B := K) v, g (i σ) = x) ↔ _
  rw [← stabilizer x, orbits Y p]
  exact exists_congr (fun σ => eqPoint σ x)

end Suzuki.GrossMonodromy
