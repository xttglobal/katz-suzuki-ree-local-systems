/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import SuzukiGrossMonodromyGeometry
import SuzukiBorelQuotient
import Suzuki.LaurentValuations

/-! The two ramification facts for the power cover on the inverse Gross
coordinate. The local inputs are total ramification of a root of a
uniformizer, and Abhyankar's lemma for a tame cover. -/
noncomputable section
namespace Suzuki.GrossMonodromy
open CategoryTheory AlgebraicGeometry Ladic ChartInertia
set_option autoImplicit false

abbrev torusFiber {k Ω : Type} [Field k] [Field Ω] (x : Spec (.of Ω) ⟶ multiplicativeLine k) :=
  finiteEtaleGeometricFiber x

/-- A path moves a Laurent inertia map to the common geometric point. -/
def torusBranchMap {k K Ω : Type} [Field k] [Field K] [Field Ω] [IsAlgClosed Ω]
    [Algebra k K] [Algebra K Ω] (u : Kˣ) (v : Valuation Ω NNReal)
    {ξ : Spec (.of Ω) ⟶ multiplicativeLine k}
    (path : torusFiber (descendedPoint (k := k) (Ω := Ω) u) ≅ torusFiber ξ) :
    preserving (B := K) v →* FiniteEtaleFundamentalGroup ξ :=
  (Aut.autMulEquivOfIso path).toMonoidHom.comp (chartInertiaToGeometric u (preserving (B := K) v))

def SignedUniformizer {k : Type} [Field k] (u : (LaurentSeries k)ˣ) : Prop :=
  Valued.v (u : LaurentSeries k) = WithZero.exp (1 : ℤ) ∨
    Valued.v (u : LaurentSeries k) = WithZero.exp (-1 : ℤ)

/-- The cover is isomorphic over the torus to the stated power map. -/
def IsPowerCover {k : Type} [Field k] (m : ℕ) (Y : FiniteEtaleOver (multiplicativeLine k)) : Prop :=
  ∃ a : Y.left ≅ multiplicativeLine k, a.hom ≫ laurentPowerSchemeMap k m = Y.hom

def torsorRegular {k Ω H : Type} [Field k] [Field Ω] [Group H]
    (ξ : Spec (.of Ω) ⟶ multiplicativeLine k) (Y : FiniteEtaleOver (multiplicativeLine k))
    (action : H →* Aut Y) (y : (torusFiber ξ).obj Y) :=
  Function.Bijective (fun h : H => (torusFiber ξ).map (action h).hom y)

/-- On a complete strictly henselian trait with algebraically closed
residue field, adjoining an m-th root of a uniformizer has ramification
index m for m invertible. The inverse uniformizer gives the same field.
Abhyankar's lemma trivializes any regular tame cover whose inertia order
divides m. The second conclusion is the order of the inertia image on
the base-changed cover, expressed at an arbitrary common geometric point.
See Stacks, Tag 0BRM. -/
def LaurentKummerRamification : Prop :=
  ∀ {k Ω : Type} [Field k] [IsAlgClosed k] [Field Ω] [IsAlgClosed Ω]
    [Algebra (LaurentSeries k) Ω] (v : Valuation Ω NNReal) [v.IsNontrivial]
    [CompleteSpace (WithAbs (valuationRealAbsoluteValue v))]
    [(Valued.v : Valuation (LaurentSeries k) (WithZero (Multiplicative ℤ))).HasExtension v],
    Dense {x : WithAbs (valuationRealAbsoluteValue v) | IsAlgebraic (LaurentSeries k) x.ofAbs} →
    (u : (LaurentSeries k)ˣ) → SignedUniformizer u →
    {ξ : Spec (.of Ω) ⟶ multiplicativeLine k} →
    (path : torusFiber (descendedPoint (k := k) (Ω := Ω) u) ≅ torusFiber ξ) →
    (m : ℕ) → 0 < m → (m : k) ≠ 0 →
    (Y : FiniteEtaleOver (multiplicativeLine k)) → IsPowerCover m Y →
    {C : Type} → [Group C] → [Finite C] → (deck : C →* Aut Y) →
    (y : (torusFiber ξ).obj Y) → (reg : torsorRegular ξ Y deck y) →
    let i := torusBranchMap u v path
    let d := torsorFiberMonodromy (torusFiber ξ) Y deck y reg
    Function.Surjective (d.comp i) ∧
      ∀ (Z : FiniteEtaleOver (multiplicativeLine k)) {H : Type} [Group H] [Finite H]
        (g : H →* Aut Z) (z : (torusFiber ξ).obj Z) (hz : torsorRegular ξ Z g z),
        let r := torsorFiberMonodromy (torusFiber ξ) Z g z hz
        Nat.card (r.comp i).range ∣ m →
        Nat.card (((r.comp i).comp (d.comp i).ker.subtype).range) = 1

theorem suzukiKummer_isPower (k : Type) [Field k] [CharP k 2] (n : ℕ) :
    IsPowerCover (e n) (kummerCover k n) :=
  ⟨Iso.refl _, Category.id_comp _⟩

theorem suzukiKummer_nonzero (k : Type) [Field k] [CharP k 2] (n : ℕ) : (e n : k) ≠ 0 :=
  fun h => (e_odd n).not_two_dvd_nat ((CharP.cast_eq_zero_iff k 2 (e n)).mp h)

variable {k : Type} [Field k]

def wildInverseCoordinate : (LaurentSeries k)ˣ :=
  Units.mk0 (localParameter k) (localParameter_ne_zero k)

/-- The inverse Gross coordinate is a uniformizer at the wild branch
and has a simple pole at the tame branch. -/
theorem gross_signed_parameters :
    SignedUniformizer (wildInverseCoordinate (k := k)) ∧ SignedUniformizer (wildInverseCoordinate (k := k))⁻¹ :=
  ⟨Or.inr (by simpa only [wildInverseCoordinate, Units.val_mk0, pow_one, Int.natCast_one]
    using localParameter_pow_valuation k 1), Or.inl (localS_valuation k)⟩

/-- Isomorphism of fibre functors on a connected scheme, SGA 1,
Exposé V, or Stacks Tag 0BND. -/
def GeometricPointPaths : Prop :=
  ∀ {S : Scheme} [ConnectedSpace S] {Ω : Type} [Field Ω] [IsAlgClosed Ω]
    (p q : Spec (.of Ω) ⟶ S),
    Nonempty (finiteEtaleGeometricFiber p ≅ finiteEtaleGeometricFiber q)

/-- The étale Kummer sequence for a positive exponent invertible on the
base. Over algebraically closed constants the root-of-unity group is
cyclic of order m and acts simply transitively on every geometric fibre. -/
def EtalePowerTorsors : Prop :=
  ∀ {k Ω : Type} [Field k] [IsAlgClosed k] [Field Ω] [IsAlgClosed Ω]
    (x : Spec (.of Ω) ⟶ multiplicativeLine k) (m : ℕ), 0 < m → (m : k) ≠ 0 →
    (Y : FiniteEtaleOver (multiplicativeLine k)) → IsPowerCover m Y →
    ∃ (a : Multiplicative (ZMod m) →* Aut Y) (y : (torusFiber x).obj Y), torsorRegular x Y a y

section Marked
variable [IsAlgClosed k] [CharP k 2] {Ω : Type} [Field Ω] [IsAlgClosed Ω]
  [Algebra (LaurentSeries k) Ω] (v : Valuation Ω NNReal) [v.IsNontrivial]
  [CompleteSpace (WithAbs (valuationRealAbsoluteValue v))]
  [(Valued.v : Valuation (LaurentSeries k) (WithZero (Multiplicative ℤ))).HasExtension v]
  (dense : Dense {x : WithAbs (valuationRealAbsoluteValue v) | IsAlgebraic (LaurentSeries k) x.ofAbs})
  (n : ℕ)
abbrev wildPoint := descendedPoint (k := k) (Ω := Ω) (wildInverseCoordinate (k := k))
abbrev tamePoint := descendedPoint (k := k) (Ω := Ω) (wildInverseCoordinate (k := k))⁻¹

theorem markedKummerData (paths : GeometricPointPaths) (powerTorsors : EtalePowerTorsors) :
    Nonempty (torusFiber (tamePoint (k := k) (Ω := Ω)) ≅ torusFiber (wildPoint (k := k) (Ω := Ω))) ∧
    ∃ (a : Multiplicative (ZMod (e n)) →* Aut (kummerCover k n))
      (y : (torusFiber (wildPoint (k := k) (Ω := Ω))).obj (kummerCover k n)),
      torsorRegular (wildPoint (k := k) (Ω := Ω)) (kummerCover k n) a y := by
  letI : ConnectedSpace (multiplicativeLine k) := by
    change ConnectedSpace (PrimeSpectrum (LaurentPolynomial k))
    infer_instance
  exact ⟨paths _ _, powerTorsors _ (e n) (e_pos n) (suzukiKummer_nonzero k n)
    (kummerCover k n) (suzukiKummer_isPower k n)⟩
variable (path : torusFiber (tamePoint (k := k) (Ω := Ω)) ≅ torusFiber (wildPoint (k := k) (Ω := Ω)))
  (action : Multiplicative (ZMod (e n)) →* Aut (kummerCover k n))
  (y : (torusFiber (wildPoint (k := k) (Ω := Ω))).obj (kummerCover k n))
  (reg : torsorRegular (wildPoint (k := k) (Ω := Ω)) (kummerCover k n) action y)

private theorem trivial_of_range_card {A H : Type*} [Group A] [Group H] (r : A →* H)
    (h : Nat.card r.range = 1) (a : A) : r a = 1 := by
  letI : Subsingleton r.range := (Nat.card_eq_one_iff_unique.mp h).1
  exact congrArg Subtype.val (Subsingleton.elim (r.rangeRestrict a) 1)

include dense in
/-- Both inputs to the global Kummer argument. Gross supplies the order of
the tame stabilizer at τ = 0. The two opposite local parameters are
checked explicitly on the inverse torus coordinate. -/
theorem suzukiKummerBranchInputs
    (localTheorem : LaurentKummerRamification)
    (Z : FiniteEtaleOver (multiplicativeLine k)) (g : G n →* Aut Z)
    (z : (torusFiber (wildPoint (k := k) (Ω := Ω))).obj Z) (hz : torsorRegular (wildPoint (k := k) (Ω := Ω)) Z g z) :
    let d := nativeKummerQuotient n (wildInverseCoordinate (k := k)) action y reg
    let r := nativeGrossQuotient n (wildInverseCoordinate (k := k)) Z g z hz
    let i₀ := torusBranchMap (wildInverseCoordinate (k := k))⁻¹ v path
    Nat.card (r.comp i₀).range = e n →
      (∀ a : (d.comp i₀).ker, r (i₀ a.val) = 1) ∧
      Function.Surjective (d.comp (chartInertiaToGeometric (wildInverseCoordinate (k := k)) (preserving (B := LaurentSeries k) v))) := by
  dsimp only
  letI : NeZero (e n) := ⟨(e_pos n).ne'⟩
  let d := nativeKummerQuotient n (wildInverseCoordinate (k := k)) action y reg
  let r := nativeGrossQuotient n (wildInverseCoordinate (k := k)) Z g z hz
  let i₀ := torusBranchMap (wildInverseCoordinate (k := k))⁻¹ v path
  intro ord
  have hWild := localTheorem v dense (wildInverseCoordinate (k := k)) (gross_signed_parameters (k := k)).1 (Iso.refl (torusFiber (wildPoint (k := k) (Ω := Ω))))
    (e n) (e_pos n) (suzukiKummer_nonzero k n) (kummerCover k n) (suzukiKummer_isPower k n) action y reg
  have hTame := localTheorem v dense (wildInverseCoordinate (k := k))⁻¹ (gross_signed_parameters (k := k)).2 path
    (e n) (e_pos n) (suzukiKummer_nonzero k n) (kummerCover k n) (suzukiKummer_isPower k n) action y reg
  refine ⟨trivial_of_range_card ((r.comp i₀).comp (d.comp i₀).ker.subtype)
    (hTame.2 Z g z hz (dvd_of_eq ord)), ?_⟩
  intro c
  obtain ⟨a, ha⟩ := hWild.1 c
  refine ⟨a, ?_⟩
  change d (chartInertiaToGeometric (wildInverseCoordinate (k := k)) (preserving (B := LaurentSeries k) v) a) = c
  change d ((Aut.autMulEquivOfIso (Iso.refl (torusFiber (wildPoint (k := k) (Ω := Ω))))) (chartInertiaToGeometric (wildInverseCoordinate (k := k)) (preserving (B := LaurentSeries k) v) a)) = c at ha
  let σ := chartInertiaToGeometric (k := k) (wildInverseCoordinate (k := k)) (preserving (B := LaurentSeries k) v) a
  have reflConj : Aut.autMulEquivOfIso (Iso.refl (torusFiber (wildPoint (k := k) (Ω := Ω)))) σ = σ := by
    apply Iso.ext
    change 𝟙 _ ≫ σ.hom ≫ 𝟙 _ = σ.hom
    simp
  exact (congrArg d reflConj.symm).trans ha

end Marked

end Suzuki.GrossMonodromy
