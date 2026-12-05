/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Full.ComponentModel.ReeCriticalCharts
import Ladic.SchemeBinaryDescent

/-! # Ree charts: the generic map of a translated sheet

For sheet data `d` (`ξ = z + ρZ`, `Y = W + y`), `sheetGeneric : Q ⟶ asModel O 3 M d.F`.
Q's affine chart maps through `sheetAffineMap`. Q's infinity chart `Spec B` is covered by the
overlap `Spec (OverlapAlgebra) = D(u)` (mapped through the affine chart) and by `D(1 − z u)`
(mapped through `sheetInfinityMap`); the two pieces are glued with `Scheme.Cover.glueMorphisms`.
The critical sheets of the Ree curve are the instance `criticalSheetData`.
-/

noncomputable section
namespace Ree.ComponentModel
open Polynomial Ladic CategoryTheory CategoryTheory.Limits AlgebraicGeometry
open Katz.ComponentModel Ree.InfinityChart
open scoped TensorProduct LaurentPolynomial
set_option autoImplicit false
set_option maxHeartbeats 800000

variable {L Γ : Type} [Field L] [CharP L 3] [LinearOrderedCommGroupWithZero Γ]
  {v : Valuation L Γ} {n : ℕ} {s : L}

local notation "O" => v.valuationSubring
local notation "M" => scaleExponent n
local notation "f" => quadraticLocalCubicPhase n s
set_option hygiene false in
local notation "Bq" => CoordinateAlgebra n s
set_option hygiene false in
local notation "Ov" => OverlapAlgebra n s

/-! ## The overlap map into anything over both pieces -/

section Compat
variable [Infinite L] (hs : s ≠ 0) (d : SheetData v n s) {S : Type} [CommRing S]
  (a : Ov →+* S) (b : SheetBg d →+* S)
  (hab : b.comp (algebraMap Bq (SheetBg d)) = a.comp (infinityOverlapMap n s hs))

include hab in
theorem sheet_b_iota (p : L[X]) :
    b (sheetIota d p) = a (algebraMap L[T;T⁻¹] Ov (laurentCoordinate p)) := by
  have h1 := RingHom.congr_fun hab (algebraMap L[X] Bq p)
  have h2 := RingHom.congr_fun (infinityOverlapMap_base n s hs) p
  simp only [RingHom.comp_apply] at h1 h2
  change b (algebraMap Bq (SheetBg d) (algebraMap L[X] Bq p)) = _
  rw [h1, h2]

include hab in
theorem sheetW_val_inv : b (sheetIota d (C d.ρ * X) * sheetGamma d) *
    a (algebraMap L[T;T⁻¹] Ov
      (LaurentPolynomial.C d.ρ⁻¹ * (LaurentPolynomial.T (-1) - LaurentPolynomial.C d.z))) = 1 := by
  have hg := congrArg b (sheetGamma_spec d)
  rw [map_mul, map_one, sheet_b_iota hs d a b hab] at hg
  rw [map_mul, sheet_b_iota hs d a b hab]
  set α := a.comp (algebraMap L[T;T⁻¹] Ov)
  have hl : ∀ p : L[X], a (algebraMap L[T;T⁻¹] Ov (laurentCoordinate p)) =
      α (laurentCoordinate p) := fun _ => rfl
  rw [hl] at hg
  rw [hl, show a (algebraMap L[T;T⁻¹] Ov (LaurentPolynomial.C d.ρ⁻¹ *
    (LaurentPolynomial.T (-1) - LaurentPolynomial.C d.z))) = α (LaurentPolynomial.C d.ρ⁻¹ *
    (LaurentPolynomial.T (-1) - LaurentPolynomial.C d.z)) from rfl]
  simp only [laurentCoordinate, coe_eval₂RingHom, eval₂_mul, eval₂_C, eval₂_X, eval₂_sub,
    eval₂_one, map_mul, map_sub, map_one] at hg ⊢
  have h1 : α (LaurentPolynomial.T 1) * α (LaurentPolynomial.T (-1)) = 1 := by
    rw [← map_mul, ← LaurentPolynomial.T_add, add_neg_cancel, LaurentPolynomial.T_zero, map_one]
  have h2 : α (LaurentPolynomial.C d.ρ) * α (LaurentPolynomial.C d.ρ⁻¹) = 1 := by
    rw [← map_mul, ← map_mul, mul_inv_cancel₀ d.hρ, map_one, map_one]
  set G := b (sheetGamma d)
  set A := α (LaurentPolynomial.T 1)
  set A' := α (LaurentPolynomial.T (-1))
  set Z := α (LaurentPolynomial.C d.z)
  linear_combination (G * (A * A' - Z * A)) * h2 + G * h1 + hg

/-- The unit `w = ρ u / g` of `S`. -/
def sheetW : Sˣ where
  val := b (sheetIota d (C d.ρ * X) * sheetGamma d)
  inv := a (algebraMap L[T;T⁻¹] Ov
    (LaurentPolynomial.C d.ρ⁻¹ * (LaurentPolynomial.T (-1) - LaurentPolynomial.C d.z)))
  val_inv := sheetW_val_inv hs d a b hab
  inv_val := by rw [mul_comm]; exact sheetW_val_inv hs d a b hab

/-- `O[T;T⁻¹] → S`, `T ↦ w`. -/
def sheetPsiBase : O[T;T⁻¹] →+* S :=
  LaurentPolynomial.eval₂
    ((a.comp ((algebraMap L[T;T⁻¹] Ov).comp LaurentPolynomial.C)).comp v.valuationSubring.subtype)
    (sheetW hs d a b hab)

omit [Infinite L] in
theorem sheetAffineBase_C (o : O) : sheetAffineBase d (C o) = C (o : L) := by
  simp [sheetAffineBase]

omit [Infinite L] in
theorem sheetAffineBase_X : sheetAffineBase d X = C d.ρ⁻¹ * (X - C d.z) := by
  simp [sheetAffineBase]

theorem sheetPsiBase_opposite :
    (sheetPsiBase hs d a b hab).comp (asOpposite O) =
      (a.comp (affineOverlapMap n s)).comp
        ((algebraMap L[X] (QuadraticLocalCurveAlgebra n s)).comp (sheetAffineBase d)) := by
  apply Polynomial.ringHom_ext
  · intro o
    have h := RingHom.congr_fun (affineOverlapMap_base n s) (sheetAffineBase d (C o))
    simp only [RingHom.comp_apply] at h ⊢
    rw [h, sheetAffineBase_C]
    simp [sheetPsiBase, asOpposite, oppositeCoordinate]
  · have h := RingHom.congr_fun (affineOverlapMap_base n s) (sheetAffineBase d X)
    simp only [RingHom.comp_apply] at h ⊢
    rw [h, sheetAffineBase_X]
    simp only [asOpposite, coe_eval₂RingHom, eval₂_X, sheetPsiBase]
    rw [show (-1 : ℤ) = -((1 : ℕ) : ℤ) by norm_num, LaurentPolynomial.eval₂_T_neg_n, pow_one]
    simp [oppositeCoordinate, sheetW]

/-- The generator image `W ↦ Y − y` on the overlap. -/
def sheetPsiGen : S := a (affineOverlapMap n s (sheetAffineMap d (primeASGenerator 3 d.F)))

/-- The overlap map `ψ : asOverlapRing → S`. -/
def sheetPsi : asOverlapRing O 3 d.F →+* S :=
  AdjoinRoot.lift (sheetPsiBase hs d a b hab) (sheetPsiGen d a) (by
    rw [primeASPolynomial_eval₂]
    have e := RingHom.congr_fun (sheetPsiBase_opposite hs d a b hab) d.F
    have e2 := RingHom.congr_fun (sheetAffineMap_base d) d.F
    simp only [RingHom.comp_apply] at e e2
    rw [e, ← e2, sheetPsiGen]
    set χ := a.comp ((affineOverlapMap n s).comp (sheetAffineMap d))
    change χ (primeASGenerator 3 d.F) ^ 3 - χ (primeASGenerator 3 d.F) -
      χ (algebraMap O[X] (asAffineRing O 3 d.F) d.F) = 0
    rw [← map_pow, ← map_sub, ← map_sub, primeASGenerator_equation, sub_self, map_zero])

theorem sheetPsi_of (q : O[T;T⁻¹]) :
    sheetPsi hs d a b hab (algebraMap O[T;T⁻¹] (asOverlapRing O 3 d.F) q) =
      sheetPsiBase hs d a b hab q := by
  unfold sheetPsi
  simp only [AdjoinRoot.algebraMap_eq, AdjoinRoot.lift_of]

theorem sheetPsi_gen :
    sheetPsi hs d a b hab (primeASGenerator 3 (asOpposite O d.F)) = sheetPsiGen d a := by
  unfold sheetPsi
  exact AdjoinRoot.lift_root _

theorem sheetPsi_affine :
    (sheetPsi hs d a b hab).comp asAffineOverlap =
      a.comp ((affineOverlapMap n s).comp (sheetAffineMap d)) := by
  apply adjoinRoot_ringHom_ext
  · apply RingHom.ext
    intro q
    have a1 := RingHom.congr_fun (asAffineOverlap_base (F := d.F)) q
    have a3 := RingHom.congr_fun (sheetAffineMap_base d) q
    have a5 := RingHom.congr_fun (sheetPsiBase_opposite hs d a b hab) q
    simp only [RingHom.comp_apply] at a1 a3 a5
    change sheetPsi hs d a b hab (asAffineOverlap (algebraMap O[X] (asAffineRing O 3 d.F) q)) =
      a (affineOverlapMap n s (sheetAffineMap d (algebraMap O[X] (asAffineRing O 3 d.F) q)))
    rw [a1, a3, sheetPsi_of, a5]
  · change sheetPsi hs d a b hab (asAffineOverlap (primeASGenerator 3 d.F)) =
      a (affineOverlapMap n s (sheetAffineMap d (primeASGenerator 3 d.F)))
    rw [asAffineOverlap_generator, sheetPsi_gen]
    rfl

theorem sheetPsiBase_laurent :
    (sheetPsiBase hs d a b hab).comp (asLaurent O) = b.comp (sheetInfinityBase d) := by
  apply Polynomial.ringHom_ext
  · intro o
    simp only [RingHom.comp_apply, asLaurent, coe_eval₂RingHom, eval₂_C, sheetPsiBase,
      LaurentPolynomial.eval₂_C, sheetInfinityBase]
    rw [sheet_b_iota hs d a b hab]
    simp [laurentCoordinate]
  · simp only [RingHom.comp_apply, asLaurent, coe_eval₂RingHom, eval₂_X, sheetPsiBase,
      sheetInfinityBase]
    rw [show (1 : ℤ) = ((1 : ℕ) : ℤ) by norm_num, LaurentPolynomial.eval₂_T_n, pow_one]
    rfl

theorem sheetPsi_infinity :
    (sheetPsi hs d a b hab).comp (asInfinityOverlap d.hdeg) = b.comp (sheetInfinityMap hs d) := by
  apply adjoinRoot_ringHom_ext
  · apply RingHom.ext
    intro q
    have a1 := RingHom.congr_fun (asInfinityOverlap_base d.hdeg) q
    have a3 := RingHom.congr_fun (sheetInfinityMap_base hs d) q
    have a5 := RingHom.congr_fun (sheetPsiBase_laurent hs d a b hab) q
    simp only [RingHom.comp_apply] at a1 a3 a5
    change sheetPsi hs d a b hab (asInfinityOverlap d.hdeg
        (algebraMap O[X] (asInfinityRing O 3 M d.F) q)) =
      b (sheetInfinityMap hs d (algebraMap O[X] (asInfinityRing O 3 M d.F) q))
    rw [a1, a3, sheetPsi_of, a5]
  · change sheetPsi hs d a b hab (asInfinityOverlap d.hdeg
        (AdjoinRoot.root (asInfinityPolynomial O 3 M d.F))) =
      b (sheetInfinityMap hs d (AdjoinRoot.root (asInfinityPolynomial O 3 M d.F)))
    rw [asInfinityOverlap_root, sheetInfinityMap_root, map_mul, sheetPsi_gen, sheetPsi_of]
    set α := a.comp (algebraMap L[T;T⁻¹] Ov) with hα
    have hgen : sheetPsiGen d a = a (primeASGenerator 3 (oppositePhase n s)) -
        α (LaurentPolynomial.C d.y) := by
      have h := RingHom.congr_fun (affineOverlapMap_base n s) (C d.y)
      simp only [RingHom.comp_apply] at h
      rw [sheetPsiGen, sheetAffineMap_generator, map_sub, map_sub, affineOverlapMap_generator, h]
      simp [oppositeCoordinate, α]
    have hroot : b (algebraMap Bq (SheetBg d) (AdjoinRoot.root (equation n s))) =
        α (LaurentPolynomial.T (M : ℤ)) * a (primeASGenerator 3 (oppositePhase n s)) := by
      have h := RingHom.congr_fun hab (AdjoinRoot.root (equation n s))
      simp only [RingHom.comp_apply] at h
      rw [h, infinityOverlapMap_root, map_mul]
      rfl
    have hT : (LaurentPolynomial.T (M : ℤ) : L[T;T⁻¹]) = LaurentPolynomial.T 1 ^ M := by
      rw [LaurentPolynomial.T_pow, mul_one]
    rw [hgen, sheetPsiBase, LaurentPolynomial.eval₂_T_n, sheetInfinityRoot]
    simp only [map_mul, map_pow, map_sub, sheetW]
    rw [hroot, sheet_b_iota hs d a b hab, sheet_b_iota hs d a b hab, sheet_b_iota hs d a b hab, hT]
    simp only [laurentCoordinate, coe_eval₂RingHom, eval₂_mul, eval₂_C, eval₂_X, eval₂_X_pow]
    simp only [hα, RingHom.comp_apply, map_mul, map_pow]
    ring

include hab in
theorem sheet_overlap_compat :
    Spec.map (CommRingCat.ofHom a) ≫ toAffine n s ≫
        Spec.map (CommRingCat.ofHom (sheetAffineMap d)) ≫ asAffineChart O 3 M d.F d.hdeg =
      Spec.map (CommRingCat.ofHom b) ≫ Spec.map (CommRingCat.ofHom (sheetInfinityMap hs d)) ≫
        asInfinityChart O 3 M d.F d.hdeg := by
  have ha : Spec.map (CommRingCat.ofHom a) ≫ Spec.map (CommRingCat.ofHom (affineOverlapMap n s)) ≫
      Spec.map (CommRingCat.ofHom (sheetAffineMap d)) =
      Spec.map (CommRingCat.ofHom (sheetPsi hs d a b hab)) ≫
        Spec.map (CommRingCat.ofHom (asAffineOverlap (p := 3) (F := d.F))) := by
    rw [← Spec.map_comp, ← Spec.map_comp, ← Spec.map_comp, ← CommRingCat.ofHom_comp,
      ← CommRingCat.ofHom_comp, ← CommRingCat.ofHom_comp, sheetPsi_affine]
  have hi : Spec.map (CommRingCat.ofHom b) ≫ Spec.map (CommRingCat.ofHom (sheetInfinityMap hs d)) =
      Spec.map (CommRingCat.ofHom (sheetPsi hs d a b hab)) ≫
        Spec.map (CommRingCat.ofHom (asInfinityOverlap d.hdeg)) := by
    rw [← Spec.map_comp, ← Spec.map_comp, ← CommRingCat.ofHom_comp, ← CommRingCat.ofHom_comp,
      sheetPsi_infinity]
  have ha' := congrArg (· ≫ asAffineChart O 3 M d.F d.hdeg) ha
  have hi' := congrArg (· ≫ asInfinityChart O 3 M d.F d.hdeg) hi
  simp only [Category.assoc] at ha' hi'
  have hc := asCharts_agree O 3 M d.F d.hdeg
  simp only [asToAffine, asToInfinity] at hc
  rw [toAffine, ha', hc, hi']

end Compat

/-! ## Gluing over Q's infinity chart -/

section Glue
variable [Infinite L] (hs : s ≠ 0) (d : SheetData v n s)

/-- `D(g) ⊂ Spec B`. -/
abbrev sheetGPiece : Spec (.of (SheetBg d)) ⟶ chart n s :=
  Spec.map (CommRingCat.ofHom (algebraMap Bq (SheetBg d)))

omit [Infinite L] in
theorem sheet_cover_points (x : chart n s) :
    (∃ a, toInfinity n s hs a = x) ∨ (∃ b, sheetGPiece d b = x) := by
  letI := (infinityOverlapMap n s hs).toAlgebra
  letI : IsLocalization.Away ((algebraMap L[X] Bq X)) Ov := by
    change IsLocalization.Away (algebraMap L[X] Bq X) Ov
    exact infinityOverlapMap_localization n s hs
  have hr : Set.range (toInfinity n s hs) = (PrimeSpectrum.basicOpen ((algebraMap L[X] Bq X))).carrier := by
    change Set.range (PrimeSpectrum.comap (infinityOverlapMap n s hs)) = _
    exact PrimeSpectrum.localization_away_comap_range Ov ((algebraMap L[X] Bq X))
  have hg : Set.range (sheetGPiece d) = (PrimeSpectrum.basicOpen (sheetG d)).carrier := by
    change Set.range (PrimeSpectrum.comap (algebraMap Bq (SheetBg d))) = _
    exact PrimeSpectrum.localization_away_comap_range (SheetBg d) (sheetG d)
  let p : PrimeSpectrum Bq := x
  by_cases hu : (algebraMap L[X] Bq X) ∈ p.asIdeal
  · right
    have hx : x ∈ Set.range (sheetGPiece d) := by
      rw [hg]
      change sheetG d ∉ p.asIdeal
      intro hgx
      apply p.isPrime.ne_top
      rw [Ideal.eq_top_iff_one]
      have h1 : (1 : Bq) = sheetG d + algebraMap L[X] Bq (C d.z) * (algebraMap L[X] Bq X) := by
        simp only [sheetG, map_sub, map_one, map_mul]
        ring
      rw [h1]
      exact p.asIdeal.add_mem hgx (p.asIdeal.mul_mem_left _ hu)
    exact hx
  · left
    have hx : x ∈ Set.range (toInfinity n s hs) := by
      rw [hr]
      exact hu
    exact hx

/-- The cover `D(u) ∪ D(g)` of Q's infinity chart. -/
def sheetInfinityCover : (chart n s).OpenCover :=
  binaryOpenCover (toInfinity n s hs) (sheetGPiece d) (sheet_cover_points hs d)

/-- The two pieces of the map on Q's infinity chart. -/
def sheetPieces : (i : Bool) → (sheetInfinityCover hs d).X i ⟶ asModel O 3 M d.F d.hdeg
  | false => toAffine n s ≫ Spec.map (CommRingCat.ofHom (sheetAffineMap d)) ≫
      asAffineChart O 3 M d.F d.hdeg
  | true => Spec.map (CommRingCat.ofHom (sheetInfinityMap hs d)) ≫ asInfinityChart O 3 M d.F d.hdeg

theorem sheetPieces_compat :
    pullback.fst ((sheetInfinityCover hs d).f false) ((sheetInfinityCover hs d).f true) ≫
        sheetPieces hs d false =
      pullback.snd ((sheetInfinityCover hs d).f false) ((sheetInfinityCover hs d).f true) ≫
        sheetPieces hs d true := by
  letI := (infinityOverlapMap n s hs).toAlgebra
  change pullback.fst (Spec.map (CommRingCat.ofHom (algebraMap Bq Ov)))
      (Spec.map (CommRingCat.ofHom (algebraMap Bq (SheetBg d)))) ≫
      (toAffine n s ≫ Spec.map (CommRingCat.ofHom (sheetAffineMap d)) ≫
        asAffineChart O 3 M d.F d.hdeg) =
    pullback.snd (Spec.map (CommRingCat.ofHom (algebraMap Bq Ov)))
      (Spec.map (CommRingCat.ofHom (algebraMap Bq (SheetBg d)))) ≫
      (Spec.map (CommRingCat.ofHom (sheetInfinityMap hs d)) ≫ asInfinityChart O 3 M d.F d.hdeg)
  rw [← cancel_epi (pullbackSpecIso Bq Ov (SheetBg d)).inv, pullbackSpecIso_inv_fst_assoc,
    pullbackSpecIso_inv_snd_assoc]
  have hab : ((Algebra.TensorProduct.includeRight : SheetBg d →ₐ[Bq] Ov ⊗[Bq] SheetBg d) :
      SheetBg d →+* Ov ⊗[Bq] SheetBg d).comp (algebraMap Bq (SheetBg d)) =
      (Algebra.TensorProduct.includeLeftRingHom : Ov →+* Ov ⊗[Bq] SheetBg d).comp
        (infinityOverlapMap n s hs) :=
    (Algebra.TensorProduct.includeLeftRingHom_comp_algebraMap).symm
  exact sheet_overlap_compat hs d (S := Ov ⊗[Bq] SheetBg d)
    Algebra.TensorProduct.includeLeftRingHom
    (Algebra.TensorProduct.includeRight : SheetBg d →ₐ[Bq] Ov ⊗[Bq] SheetBg d).toRingHom hab

/-- The map on Q's infinity chart. -/
def sheetInfinityGlue : chart n s ⟶ asModel O 3 M d.F d.hdeg :=
  Scheme.Cover.glueMorphisms (sheetInfinityCover hs d) (sheetPieces hs d) (by
    intro i j
    cases i <;> cases j
    · rw [fst_eq_snd_of_mono_eq]
    · exact sheetPieces_compat hs d
    · rw [← pullbackSymmetry_hom_comp_snd ((sheetInfinityCover hs d).f true)
          ((sheetInfinityCover hs d).f false),
        ← pullbackSymmetry_hom_comp_fst ((sheetInfinityCover hs d).f true)
          ((sheetInfinityCover hs d).f false), Category.assoc, Category.assoc,
        sheetPieces_compat hs d]
    · rw [fst_eq_snd_of_mono_eq])

theorem sheetInfinityGlue_overlap :
    toInfinity n s hs ≫ sheetInfinityGlue hs d =
      toAffine n s ≫ Spec.map (CommRingCat.ofHom (sheetAffineMap d)) ≫
        asAffineChart O 3 M d.F d.hdeg :=
  Scheme.Cover.ι_glueMorphisms (sheetInfinityCover hs d) (sheetPieces hs d) _ false

theorem sheetInfinityGlue_g :
    sheetGPiece d ≫ sheetInfinityGlue hs d =
      Spec.map (CommRingCat.ofHom (sheetInfinityMap hs d)) ≫ asInfinityChart O 3 M d.F d.hdeg :=
  Scheme.Cover.ι_glueMorphisms (sheetInfinityCover hs d) (sheetPieces hs d) _ true

/-- **The generic map of a sheet model** `Q ⟶ asModel O 3 M d.F`. -/
def sheetGeneric : gluedCurve n s hs ⟶ asModel O 3 M d.F d.hdeg :=
  pushout.desc (Spec.map (CommRingCat.ofHom (sheetAffineMap d)) ≫ asAffineChart O 3 M d.F d.hdeg)
    (sheetInfinityGlue hs d) (sheetInfinityGlue_overlap hs d).symm

theorem sheetGeneric_affine :
    affineInclusion n s hs ≫ sheetGeneric hs d =
      Spec.map (CommRingCat.ofHom (sheetAffineMap d)) ≫ asAffineChart O 3 M d.F d.hdeg :=
  pushout.inl_desc _ _ _

theorem sheetGeneric_infinity :
    infinityInclusion n s hs ≫ sheetGeneric hs d = sheetInfinityGlue hs d :=
  pushout.inr_desc _ _ _

end Glue

/-! ## The critical sheets -/

section Critical
variable [Infinite L]

/-- The critical sheet at centre `c` (scale `b`): `ξ = z + ρ Z` with `z² = s c`,
`ρ = criticalSheetRadius c b z`, and `Y = W + y` with `y³ − y = Φ(c)`. -/
def criticalSheetData (hn : 1 ≤ n) (c b z y : L) (hs : 1 < v s) (hc : v c = 1)
    (hb : v b ^ 2 = 1 / v s ^ (3 * h n + 2))
    (hcrit : (descentPhase n s).derivative.eval c = 0)
    (hquad : s ^ (3 * h n + 2) * c ^ (m n - 2) * b ^ 2 = -1) (hε : v (b / c) ≤ 1)
    (hz : z ^ 2 = s * c) (hy : y ^ 3 - y = (descentPhase n s).eval c) : SheetData v n s where
  z := z
  ρ := criticalSheetRadius c b z
  y := y
  F := criticalModelPhaseO v hn s c b hs hc hb hcrit hquad hε
  hρ := by
    have hs0 : s ≠ 0 := by rintro rfl; simp at hs
    have hc0 : c ≠ 0 := by rintro rfl; simp at hc
    have hb0 : b ≠ 0 := by
      rintro rfl
      rw [map_zero, zero_pow two_ne_zero] at hb
      exact one_div_ne_zero (pow_ne_zero _ (v.ne_zero_iff.mpr hs0)) hb.symm
    have hz0 : z ≠ 0 := by
      rintro rfl
      exact mul_ne_zero hs0 hc0 (by rw [← hz]; ring)
    exact neg_ne_zero.mpr (div_ne_zero (mul_ne_zero hz0 hb0) hc0)
  hdeg := by
    have := criticalModelPhaseO_natDegree_le v hn s c b hs hc hb hcrit hquad hε
    have e := scaleExponent_identity n
    omega
  hmap := by
    have hs0 : s ≠ 0 := by rintro rfl; simp at hs
    have hc0 : c ≠ 0 := by rintro rfl; simp at hc
    rw [criticalModelPhaseO_map, ← criticalModelPhase_spec n s c b z hs0 hc0 hz, hy]

end Critical

#print axioms sheetGeneric

end Ree.ComponentModel
