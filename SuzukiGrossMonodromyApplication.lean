/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import SuzukiGrossMonodromyNormalizedField
import SuzukiGrossMonodromyRamification
import SuzukiGrossMonodromyCoefficients
import SuzukiGrossMonodromyKummerAiry

/-! Assemble the normalized marked Gross cover, the checked local kernel
and physical rigidity. The geometric action is on the regular
finite-étale fibre over the inverse Gross parameter. -/
noncomputable section
namespace Suzuki.GrossMonodromy
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Ladic Module
open Suzuki.ChartInertia
set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true

local notation "kbar" => GeometricConstants
local notation "GrossBase" => LaurentSeries kbar

/-- The Laurent coordinate on the geometric comparison line is
`1 / τ`, where `τ = localS` is the Gross quotient with a pole at
the wild branch. -/
def inverseGrossParameter : GrossBaseˣ :=
  Units.mk0 (localParameter kbar) (localParameter_ne_zero kbar)

theorem inverseGrossParameter_val :
    (inverseGrossParameter : GrossBase) = (localS kbar)⁻¹ := by
  simp [inverseGrossParameter, localS]

variable {Ω : Type} [Field Ω] [CharP Ω 2] [IsAlgClosed Ω] [Algebra GrossBase Ω]
  (n : ℕ) (v : Valuation Ω NNReal)

local notation "I" => preserving (B := GrossBase) v
local notation "Γ" => FiniteEtaleFundamentalGroup
  (descendedPoint (k := kbar) (Ω := Ω) inverseGrossParameter)
local notation "iInf" => chartInertiaToGeometric (k := kbar) inverseGrossParameter I

variable (Y : FiniteEtaleOver (multiplicativeLine kbar))
  (action : G n →* Aut Y)
  (p : (finiteEtaleGeometricFiber
    (descendedPoint (k := kbar) (Ω := Ω) inverseGrossParameter)).obj Y)
  (regular : Function.Bijective (fun g : G n =>
    (finiteEtaleGeometricFiber (descendedPoint (k := kbar) (Ω := Ω) inverseGrossParameter)).map
      (action g).hom p))

variable (LF : FieldFactorAtPoint
  (completedFibreStructure inverseGrossParameter Y) (completedFibrePoint inverseGrossParameter Y p))
local notation "gross" => nativeGrossQuotient n inverseGrossParameter Y action p regular

/-- The marked Suzuki comparison on the geometric fundamental group. The
plane data are on the *canonical completed field factor* of Gross's torsor.
Their numerical pole and ramification index determine the scalar. The local
Katz kernel, obtained from the outer-chart theorem, suffices after this
choice. -/
theorem normalizedNativeSuzukiImage
    [ConnectedSpace Y.left] [IsNoetherian Y.left]
    (hn : 1 ≤ n)
    [grossExtension : (Valued.v : Valuation GrossBase (WithZero (Multiplicative ℤ))).HasExtension v]
    (grossHenselian : HenselianLocalRing (v.comap LF.embedding.fieldRange.val.toRingHom).valuationSubring)
    (plane : GrossPlaneCoordinates (k := kbar) (L := LF.L) n)
    (orbits : CompleteFibreInertiaOrbits (k := kbar) inverseGrossParameter v)
    (stabilizer : GrossWildPointStabilizer inverseGrossParameter n Y action p)
    (tameAction : Multiplicative (ZMod (e n)) →* Aut (kummerCover kbar n))
    (q : (finiteEtaleGeometricFiber
      (descendedPoint (k := kbar) (Ω := Ω) inverseGrossParameter)).obj (kummerCover kbar n))
    (qRegular : Function.Bijective (fun c : Multiplicative (ZMod (e n)) =>
      (finiteEtaleGeometricFiber (descendedPoint (k := kbar) (Ω := Ω) inverseGrossParameter)).map
        (tameAction c).hom q))
    {I0 : Type} [Group I0] (iZero : I0 →* Γ)
    {T : Type} [Field T] [CharZero T]
    (table : BorelDegreeBound n (AlgebraicClosure T))
    (exceptional : ExceptionalCharacters n (AlgebraicClosure T)) :
    let deck := nativeKummerQuotient n inverseGrossParameter tameAction q qRegular
    (∀ τ : (deck.comp iZero).ker, gross (iZero τ.val) = 1) →
    Function.Surjective (deck.comp iInf) →
    ∃ κ : kbarˣ, ∀
      (a : letI := scaledChartBaseAlgebra n κ Ω
        SecondExtension kbar n →ₐ[InertiaPoint.Base n] Ω)
      {V : Type*} [AddCommGroup V] [Module T V] [FiniteDimensional T V]
      (r : Representation T Γ V) (rank : finrank T V = D n),
      let C := embeddedChartField n κ a
      let r' := suzukiScalarExtension n r rank
      HenselianLocalRing (v.comap C.val.toRingHom).valuationSubring →
      Representation.IsIrreducible (r'.comp iInf) →
      (chartBorelOverGross n κ Ω v a).ker ≤ (r.comp iInf).ker →
      AiryPhysicalRigidity (n := n) iZero iInf deck r' gross →
      Nonempty (r.toHomUnits.range ≃* G n) := by
  intro deck zeroGross deckInfSurj
  obtain ⟨κ, compare⟩ := normalizedChartFields n hn plane LF.embedding v grossHenselian
  refine ⟨κ, ?_⟩
  intro a V _ _ _ r rank C r' hLocal irred hKernel rigid
  let b := chartBorelOverGross n κ Ω v a
  letI : Representation.IsIrreducible (r'.comp iInf) := irred
  have hKernel' : b.ker ≤ (r'.comp iInf).ker :=
    (suzukiScalarExtension_inertiaKernel n r rank iInf b.ker).mpr hKernel
  have lift : Spec.map (CommRingCat.ofHom LF.embedding.toRingHom) ≫ LF.inclusion ≫
      pullback.fst Y.hom (multiplicativeLinePoint kbar GrossBase inverseGrossParameter) = p.val := by
    rw [← Category.assoc, LF.factors]
    exact pullback.lift_fst _ _ _
  have bRange := nativeGrossWildRange inverseGrossParameter v n Y action p regular orbits stabilizer
  apply (suzukiScalarExtension_image n r rank).mpr
  exact nativeGeometricImage n inverseGrossParameter I hn table exceptional r'
    (by simp [W]) b hKernel' C.val LF.embedding (compare a hLocal)
    (chartBorelOverGross_fixesField n κ a v) Y action p regular
    LF.inclusion lift LF.liesOver bRange
    tameAction q qRegular iZero zeroGross deckInfSurj rigid

end Suzuki.GrossMonodromy
