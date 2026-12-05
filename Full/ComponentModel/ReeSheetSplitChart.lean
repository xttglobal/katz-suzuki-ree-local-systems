/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Full.ComponentModel.ReeChartMaps
import Full.ComponentModel.ReeSheetSplitGlue

/-! # Split chart maps: one sheet into the affine chart, the other into the cusp

Abstract chart rings `R : ChartRings O B T D` (`g : B → T`, `q : B → D`; `ReeChartMaps`)
and the Artin–Schreier model `𝒞 = asModel O 3 m F` with `natDegree F < 3m`, `F(0) = 0`.

For a critical Ree chart `Spec B` is not one disc: `D = D₊ × D₋`, and the idempotent
`e ∈ B` (with `q e = (1, 0)`) splits it into the `+` sheet `D(e)` and the `−` sheet
`D(1 − e)`. For the component of the `+` sheet, the generic map `Q → 𝒞` is given on `T`
in the affine chart by `Z, W` (`W³ − W = F(Z)`), and (`SplitData`):

* on the `+` sheet `g(e) Z`, `g(e) W` are integral;
* on the `−` sheet `(1 − g e) W` is integral and `Z · g(τ) = 1 − g(e)` for some
  `τ ∈ B` with `e τ = 0` and `q τ = 0` (`τ = (1 − e)·ε/(u + 1)`, `‖ε/(u+1)‖ < 1`).

`splitChart` glues (`idemGlue`) the affine chart map with values `(g(e)Z, g(e)W)`
(`reeAffineChart`) on `D(e)` and the chart map at infinity with values `(τ, W τ^m)` on
`D(1 − e)`.

* `splitChart_generic`: `Spec g ≫ splitChart = Spec (Z, W) ≫ asAffineChart`.
* `splitChart_reduce_pos`: for `φ : D → S` with `φ (q e)` a unit,
  `Spec φ ≫ Spec q ≫ splitChart = Spec φ ≫ (Spec (residue) ≫ asAffineFibreChart) ≫ ι₀`.
* `splitChart_reduce_neg`: for `φ` with `φ (1 − q e)` a unit,
  `Spec φ ≫ Spec q ≫ splitChart = Spec φ ≫ (Spec κ ≫ asCuspFibre) ≫ ι₀` (the cusp).
-/
noncomputable section
namespace Katz.ComponentModel
open Polynomial Ladic CategoryTheory CategoryTheory.Limits AlgebraicGeometry Ree.ChartImage
open scoped TensorProduct
set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option maxHeartbeats 1600000

/-! ## Ring lemmas -/

theorem eval₂_idem_mul {R S : Type*} [CommRing R] [CommRing S] (f : R →+* S) (P : R[X])
    {e : S} (he : IsIdempotentElem e) (x : S) :
    P.eval₂ f (e * x) = e * P.eval₂ f x + (1 - e) * f (P.coeff 0) := by
  induction P using Polynomial.induction_on' with
  | add p q hp hq =>
    rw [eval₂_add, eval₂_add, hp, hq, coeff_add, map_add]
    ring
  | monomial n a =>
    rw [eval₂_monomial, eval₂_monomial, coeff_monomial]
    rcases n with _ | k
    · simp
      ring
    · have hk : e ^ (k + 1) = e := he.pow_succ_eq k
      rw [if_neg (by omega), map_zero, mul_zero, add_zero, mul_pow, hk]
      ring

/-- With `x y = f` idempotent, `f y = y` and `deg P < N`: `P(x) y^N = (reflect N P)(y)`. -/
theorem eval₂_mul_pow_reflect {R S : Type*} [CommRing R] [CommRing S] (ι : R →+* S) (x y f : S)
    (hf : IsIdempotentElem f) (hxy : x * y = f) (hfy : f * y = y) (N : ℕ) (P : R[X])
    (hP : P.natDegree < N) :
    P.eval₂ ι x * y ^ N = (reflect N P).eval₂ ι y := by
  obtain ⟨M, rfl⟩ : ∃ M, N = M + 1 := ⟨N - 1, by omega⟩
  refine induction_with_natDegree_le
    (fun P => P.eval₂ ι x * y ^ (M + 1) = (reflect (M + 1) P).eval₂ ι y) M ?_ ?_ ?_ P
    (by omega)
  · simp
  · intro n s _ hn
    rw [reflect_C_mul_X_pow, revAt_le (by omega), eval₂_mul, eval₂_C, eval₂_X_pow, eval₂_mul,
      eval₂_C, eval₂_X_pow]
    obtain ⟨j, hj⟩ : ∃ j, M + 1 - n = j + 1 := ⟨M - n, by omega⟩
    have hsplit : y ^ (M + 1) = y ^ n * y ^ (M + 1 - n) := by
      rw [← pow_add]; congr 1; omega
    rw [hsplit, hj]
    rcases n with _ | n
    · ring
    · have h1 : x ^ (n + 1) * y ^ (n + 1) = f := by
        rw [← mul_pow, hxy, hf.pow_succ_eq n]
      have h2 : f * y ^ (j + 1) = y ^ (j + 1) := by
        rw [pow_succ, ← mul_assoc, mul_comm f, mul_assoc, hfy]
      calc ι s * x ^ (n + 1) * (y ^ (n + 1) * y ^ (j + 1))
          = ι s * (x ^ (n + 1) * y ^ (n + 1)) * y ^ (j + 1) := by ring
        _ = ι s * y ^ (j + 1) := by rw [h1, mul_assoc, h2]
  · intro p q _ _ hp hq
    rw [eval₂_add, add_mul, hp, hq, reflect_add, eval₂_add]

/-- In a ring where the idempotent `e` maps to a unit, it maps to `1`. -/
theorem idem_map_eq_one {S R : Type*} [CommRing S] [CommRing R] {e : S} (he : IsIdempotentElem e)
    (φ : S →+* R) (hφ : IsUnit (φ e)) : φ e = 1 := by
  have h : φ e * φ e = φ e := by rw [← map_mul, he.eq]
  obtain ⟨u, hu⟩ := hφ
  rw [← hu] at h ⊢
  have := congrArg (· * (u⁻¹ : Rˣ).val) h
  simpa [mul_assoc] using this

section Lifts
variable {O : Type} [CommRing O] [Nontrivial O] {p : ℕ} [Fact p.Prime] {m : ℕ} {F : O[X]}

theorem asAffineLift_comp {R S : Type} [CommRing R] [CommRing S] (ι : O →+* R) (φ : R →+* S)
    (Z W : R) (h : W ^ p - W = F.eval₂ ι Z) (Z' W' : S) (h' : W' ^ p - W' = F.eval₂ (φ.comp ι) Z')
    (hZ : φ Z = Z') (hW : φ W = W') :
    φ.comp (asAffineLift ι Z W h) = asAffineLift (φ.comp ι) Z' W' h' := by
  apply asAdjoinRoot_ringHom_ext
  · change φ.comp ((asAffineLift ι Z W h).comp (algebraMap O[X] (asAffineRing O p F))) =
      (asAffineLift (φ.comp ι) Z' W' h').comp (algebraMap O[X] (asAffineRing O p F))
    rw [asAffineLift_base, asAffineLift_base]
    apply Polynomial.ringHom_ext
    · intro o; simp
    · simp [hZ]
  · change φ (asAffineLift ι Z W h (primeASGenerator p F)) =
      asAffineLift (φ.comp ι) Z' W' h' (primeASGenerator p F)
    rw [asAffineLift_generator, asAffineLift_generator, hW]

theorem asInfinityLift_comp {R S : Type} [CommRing R] [CommRing S] (ι : O →+* R) (φ : R →+* S)
    (w V : R) (h : AsInfinityRelation p m F ι w V) (w' V' : S)
    (h' : AsInfinityRelation p m F (φ.comp ι) w' V') (hw : φ w = w') (hV : φ V = V') :
    φ.comp (asInfinityLift ι w V h) = asInfinityLift (φ.comp ι) w' V' h' := by
  apply asAdjoinRoot_ringHom_ext
  · change φ.comp ((asInfinityLift ι w V h).comp (algebraMap O[X] (asInfinityRing O p m F))) =
      (asInfinityLift (φ.comp ι) w' V' h').comp (algebraMap O[X] (asInfinityRing O p m F))
    rw [asInfinityLift_base, asInfinityLift_base]
    apply Polynomial.ringHom_ext
    · intro o; simp
    · simp [hw]
  · change φ (asInfinityLift ι w V h (AdjoinRoot.root _)) =
      asInfinityLift (φ.comp ι) w' V' h' (AdjoinRoot.root _)
    rw [asInfinityLift_root, asInfinityLift_root, hV]

end Lifts

/-! ## The split chart -/

section Chart
variable {O : Type} [CommRing O] [IsLocalRing O] [Nontrivial O] {B T D : Type} [CommRing B]
  [CommRing T] [CommRing D] (R : ChartRings O B T D) {m : ℕ} (F : O[X])

/-- Hypotheses of the split case. -/
structure SplitData where
  e : B
  idem : IsIdempotentElem e
  Z : T
  W : T
  relation : W ^ 3 - W = F.eval₂ (R.g.comp R.ι) Z
  coeff_zero : F.coeff 0 = 0
  integralZ : R.g.IsIntegralElem (R.g e * Z)
  integralW : R.g.IsIntegralElem (R.g e * W)
  integralW' : R.g.IsIntegralElem ((1 - R.g e) * W)
  τ : B
  τ_neg : e * τ = 0
  τ_inv : Z * R.g τ = 1 - R.g e
  τ_small : R.q τ = 0

variable {R F}

theorem SplitData.idemT (d : SplitData R F) : IsIdempotentElem (R.g d.e) :=
  isIdempotentElem_map d.idem R.g

theorem SplitData.pos_relation (d : SplitData R F) :
    (R.g d.e * d.W) ^ 3 - R.g d.e * d.W = F.eval₂ (R.g.comp R.ι) (R.g d.e * d.Z) := by
  rw [eval₂_idem_mul _ F d.idemT d.Z, d.coeff_zero, map_zero, mul_zero, add_zero, ← d.relation]
  have h3 : (R.g d.e) ^ 3 = R.g d.e := d.idemT.pow_succ_eq 2
  rw [mul_pow, h3]
  ring

/-- The `+` sheet as affine-case data. -/
def SplitData.posData (d : SplitData R F) : AffineData R F where
  Z := R.g d.e * d.Z
  W := R.g d.e * d.W
  relation := d.pos_relation
  integralZ := d.integralZ
  integralW := d.integralW

theorem SplitData.τ_fix (d : SplitData R F) : (1 - R.g d.e) * R.g d.τ = R.g d.τ := by
  rw [sub_mul, one_mul, ← map_mul, d.τ_neg, map_zero, sub_zero]

variable (m)

theorem SplitData.neg_relation (hF' : F.natDegree < 3 * m) (d : SplitData R F) :
    AsInfinityRelation 3 m F (R.g.comp R.ι) (R.g d.τ) (d.W * (R.g d.τ) ^ m) := by
  have key := eval₂_mul_pow_reflect (R.g.comp R.ι) d.Z (R.g d.τ) (1 - R.g d.e) d.idemT.one_sub
    d.τ_inv d.τ_fix (3 * m) F hF'
  unfold AsInfinityRelation asReflect
  rw [← key, ← d.relation]
  ring

/-- `(w, V) = (τ, W τ^m)` on `T`. -/
def SplitData.negGeneric (hF' : F.natDegree < 3 * m) (d : SplitData R F) :
    asInfinityRing O 3 m F →+* T :=
  asInfinityLift (R.g.comp R.ι) (R.g d.τ) (d.W * (R.g d.τ) ^ m) (d.neg_relation m hF')

theorem SplitData.negGeneric_base (hF' : F.natDegree < 3 * m) (d : SplitData R F) :
    (d.negGeneric m hF').comp (algebraMap O[X] (asInfinityRing O 3 m F)) =
      Polynomial.eval₂RingHom (R.g.comp R.ι) (R.g d.τ) :=
  asInfinityLift_base _ _ _ _

theorem SplitData.negGeneric_integral (hF' : F.natDegree < 3 * m) (d : SplitData R F)
    (x : asInfinityRing O 3 m F) : R.g.IsIntegralElem (d.negGeneric m hF' x) := by
  have hbase := d.negGeneric_base m hF'
  apply R.integral_of_adjoinRoot
  · rw [← RingHom.comp_assoc]
    change ((d.negGeneric m hF').comp (algebraMap O[X] _)).comp C = _
    rw [hbase]
    apply RingHom.ext; intro o; simp
  · change R.g.IsIntegralElem (d.negGeneric m hF' (algebraMap O[X] _ X))
    rw [← RingHom.comp_apply (d.negGeneric m hF'), hbase]
    simpa using RingHom.isIntegralElem_map R.g (x := d.τ)
  · rw [SplitData.negGeneric, asInfinityLift_root]
    obtain ⟨j, rfl⟩ : ∃ j, m = j + 1 := ⟨m - 1, by omega⟩
    have e : d.W * R.g d.τ ^ (j + 1) = ((1 - R.g d.e) * d.W) * R.g d.τ ^ (j + 1) := by
      calc d.W * R.g d.τ ^ (j + 1) = d.W * (R.g d.τ ^ j * ((1 - R.g d.e) * R.g d.τ)) := by
            rw [d.τ_fix, pow_succ]
        _ = ((1 - R.g d.e) * d.W) * R.g d.τ ^ (j + 1) := by ring
    rw [e, ← map_pow]
    exact RingHom.IsIntegralElem.mul R.g d.integralW' (RingHom.isIntegralElem_map R.g)

/-- The ring map of the `−` sheet, `asInfinityRing → B`. -/
def SplitData.negRing (hF' : F.natDegree < 3 * m) (d : SplitData R F) :
    asInfinityRing O 3 m F →+* B :=
  R.lift (d.negGeneric m hF') (d.negGeneric_integral m hF')

variable {m} (hF : F.natDegree ≤ 3 * m) (hF' : F.natDegree < 3 * m)

/-- The chart map at infinity of the `−` sheet (on all of `Spec B`; used on `D(1 − e)`). -/
def SplitData.negChart (d : SplitData R F) : Spec (CommRingCat.of B) ⟶ asModel O 3 m F hF :=
  Spec.map (CommRingCat.ofHom (d.negRing m hF')) ≫ asInfinityChart O 3 m F hF

/-- **The split chart map** `Spec B ⟶ 𝒞`. -/
def splitChart (d : SplitData R F) : Spec (CommRingCat.of B) ⟶ asModel O 3 m F hF :=
  idemGlue d.idem (reeAffineChart hF d.posData) (d.negChart hF hF')

/-- **`chart_generic`** for the split chart. -/
theorem splitChart_generic (d : SplitData R F) :
    Spec.map (CommRingCat.ofHom R.g) ≫ splitChart hF hF' d =
      Spec.map (CommRingCat.ofHom (asAffineLift (R.g.comp R.ι) d.Z d.W d.relation)) ≫
        asAffineChart O 3 m F hF := by
  rw [splitChart, specMap_idemGlue]
  symm
  apply eq_idemGlue
  · -- the `+` sheet
    rw [reeAffineChart_generic, ← Category.assoc, ← Category.assoc, ← Spec.map_comp,
      ← Spec.map_comp, ← CommRingCat.ofHom_comp, ← CommRingCat.ofHom_comp]
    set φ := algebraMap T (Localization.Away (R.g d.e))
    have h1 : φ (R.g d.e) = 1 :=
      idem_map_eq_one d.idemT φ (IsLocalization.Away.algebraMap_isUnit _)
    have hrel : (φ d.W) ^ 3 - φ d.W = F.eval₂ (φ.comp (R.g.comp R.ι)) (φ d.Z) := by
      rw [← map_pow, ← map_sub, d.relation, Polynomial.hom_eval₂]
    have e1 := asAffineLift_comp (R.g.comp R.ι) φ d.Z d.W d.relation (φ d.Z) (φ d.W) hrel rfl rfl
    have e2 := asAffineLift_comp (R.g.comp R.ι) φ _ _ d.posData.relation (φ d.Z) (φ d.W) hrel
      (by change φ (R.g d.e * d.Z) = _; rw [map_mul, h1, one_mul])
      (by change φ (R.g d.e * d.W) = _; rw [map_mul, h1, one_mul])
    rw [e1, e2]
  · -- the `−` sheet
    rw [SplitData.negChart, ← Category.assoc, ← Category.assoc, ← Category.assoc,
      ← Spec.map_comp, ← Spec.map_comp, ← Spec.map_comp, ← CommRingCat.ofHom_comp,
      ← CommRingCat.ofHom_comp, ← CommRingCat.ofHom_comp, SplitData.negRing, RingHom.comp_assoc,
      R.lift_generic]
    set φ := algebraMap T (Localization.Away (1 - R.g d.e))
    have h1 : φ (1 - R.g d.e) = 1 :=
      idem_map_eq_one d.idemT.one_sub φ (IsLocalization.Away.algebraMap_isUnit _)
    have hτφ : φ d.Z * φ (R.g d.τ) = 1 := by rw [← map_mul, d.τ_inv, h1]
    let u : (Localization.Away (1 - R.g d.e))ˣ :=
      ⟨φ (R.g d.τ), φ d.Z, by rw [mul_comm]; exact hτφ, hτφ⟩
    have hrel : (φ d.W) ^ 3 - φ d.W =
        F.eval₂ (φ.comp (R.g.comp R.ι)) ((u⁻¹ : (Localization.Away (1 - R.g d.e))ˣ) :
          Localization.Away (1 - R.g d.e)) := by
      change _ = F.eval₂ (φ.comp (R.g.comp R.ι)) (φ d.Z)
      rw [← map_pow, ← map_sub, d.relation, Polynomial.hom_eval₂]
    have hV := asInfinityRelation_of_overlap (φ.comp (R.g.comp R.ι)) hF u (φ d.W) hrel
    have e1 := asAffineLift_comp (R.g.comp R.ι) φ d.Z d.W d.relation _ (φ d.W) hrel rfl rfl
    have e2 := asInfinityLift_comp (R.g.comp R.ι) φ _ _ (d.neg_relation m hF') _ _ hV rfl
      (by rw [map_mul, map_pow])
    change Spec.map (CommRingCat.ofHom (φ.comp (asAffineLift (R.g.comp R.ι) d.Z d.W d.relation)))
        ≫ asAffineChart O 3 m F hF =
      Spec.map (CommRingCat.ofHom (φ.comp (asInfinityLift (R.g.comp R.ι) (R.g d.τ)
        (d.W * R.g d.τ ^ m) (d.neg_relation m hF')))) ≫ asInfinityChart O 3 m F hF
    rw [e1, e2]
    exact asLift_charts_agree (φ.comp (R.g.comp R.ι)) hF u (φ d.W) hrel hV

/-! ### Reductions -/

theorem SplitData.negRing_reduce (d : SplitData R F) :
    R.q.comp (d.negRing m hF') = R.κ.comp (asCuspRing (p := 3) hF' (IsLocalRing.residue O)) := by
  haveI := R.reduced
  set χ := d.negRing m hF'
  have hm : m ≠ 0 := by rintro rfl; omega
  have hbase := d.negGeneric_base m hF'
  have hconst : χ.comp ((algebraMap O[X] (asInfinityRing O 3 m F)).comp C) = R.ι := by
    apply R.lift_comp
    rw [← RingHom.comp_assoc, hbase]
    apply RingHom.ext; intro o; simp
  set wB := χ (algebraMap O[X] (asInfinityRing O 3 m F) X)
  have hwB : wB = d.τ := by
    apply R.lift_eq
    rw [← RingHom.comp_apply (d.negGeneric m hF'), hbase]
    simp
  have hw : R.q wB = 0 := by rw [hwB, d.τ_small]
  have e : χ.comp (AdjoinRoot.of (asInfinityPolynomial O 3 m F)) =
      Polynomial.eval₂RingHom R.ι wB := by
    apply Polynomial.ringHom_ext
    · intro o
      simp only [RingHom.comp_apply, coe_eval₂RingHom, eval₂_C]
      exact RingHom.congr_fun hconst o
    · simp only [RingHom.comp_apply, coe_eval₂RingHom, eval₂_X]
      rfl
  set VB := χ (AdjoinRoot.root (asInfinityPolynomial O 3 m F))
  have hV : R.q VB = 0 := by
    have hroot := AdjoinRoot.eval₂_root (asInfinityPolynomial O 3 m F)
    rw [asInfinityPolynomial_eval₂] at hroot
    have hχ := congrArg (fun x => R.q (χ x)) hroot
    simp only [map_zero, map_sub, map_mul, map_pow] at hχ
    have hX : R.q (χ (AdjoinRoot.of (asInfinityPolynomial O 3 m F) X)) = 0 := hw
    have hR : R.q (χ (AdjoinRoot.of (asInfinityPolynomial O 3 m F) (asReflect O 3 m F))) = 0 := by
      rw [← RingHom.comp_apply χ, e, coe_eval₂RingHom, Polynomial.hom_eval₂, hw, R.constants,
        asReflect_eval_zero hF']
    change R.q VB ^ 3 - R.q (χ (AdjoinRoot.of _ X)) ^ ((3 - 1) * m) * R.q VB -
      R.q (χ (AdjoinRoot.of _ (asReflect O 3 m F))) = 0 at hχ
    rw [hX, hR, zero_pow (by omega), zero_mul, sub_zero, sub_zero] at hχ
    exact IsReduced.eq_zero _ ⟨3, hχ⟩
  apply asAdjoinRoot_ringHom_ext
  · apply Polynomial.ringHom_ext
    · intro o
      have e1 := RingHom.congr_fun hconst o
      have e2 := RingHom.congr_fun (asCuspRing_constants m F hF') o
      simp only [RingHom.comp_apply] at e1 e2 ⊢
      change R.q (χ (algebraMap O[X] _ (C o))) =
        R.κ (asCuspRing hF' _ (algebraMap O[X] (asInfinityRing O 3 m F) (C o)))
      rw [e1, e2, ← RingHom.comp_apply, R.constants, RingHom.comp_apply]
    · change R.q wB = R.κ (asCuspRing hF' _ (algebraMap O[X] (asInfinityRing O 3 m F) X))
      rw [hw, asCuspRing, ← RingHom.comp_apply (asInfinityLift _ _ _ _), asInfinityLift_base]
      simp
  · change R.q VB = R.κ (asCuspRing hF' _ (AdjoinRoot.root _))
    rw [hV, asCuspRing, asInfinityLift_root, map_zero]

theorem SplitData.negChart_reduce (d : SplitData R F) :
    Spec.map (CommRingCat.ofHom R.q) ≫ d.negChart hF hF' =
      (Spec.map (CommRingCat.ofHom R.κ) ≫ asCuspFibre m F hF hF') ≫
        closedFibreInclusion (asStructure O 3 m F hF) := by
  rw [Category.assoc, asCuspFibre_inclusion, SplitData.negChart, ← Category.assoc,
    ← Spec.map_comp, ← CommRingCat.ofHom_comp, d.negRing_reduce hF', CommRingCat.ofHom_comp,
    Spec.map_comp, Category.assoc]

/-- **The reduction of the split chart on the `+` part**: through the affine chart of the
closed fibre. -/
theorem splitChart_reduce_pos (d : SplitData R F) {S : Type} [CommRing S] (φ : D →+* S)
    (hφ : IsUnit (φ (R.q d.e))) :
    Spec.map (CommRingCat.ofHom φ) ≫ Spec.map (CommRingCat.ofHom R.q) ≫ splitChart hF hF' d =
      Spec.map (CommRingCat.ofHom φ) ≫
        (Spec.map (CommRingCat.ofHom d.posData.residue) ≫ asAffineFibreChart m F hF) ≫
          closedFibreInclusion (asStructure O 3 m F hF) := by
  rw [← Category.assoc, ← Spec.map_comp, ← CommRingCat.ofHom_comp, splitChart,
    specMap_idemGlue_of_unit_pos d.idem _ _ (φ.comp R.q) hφ,
    CommRingCat.ofHom_comp, Spec.map_comp, Category.assoc, reeAffineChart_reduce]

/-- **The reduction of the split chart on the `−` part**: the cusp. -/
theorem splitChart_reduce_neg (d : SplitData R F) {S : Type} [CommRing S] (φ : D →+* S)
    (hφ : IsUnit (φ (1 - R.q d.e))) :
    Spec.map (CommRingCat.ofHom φ) ≫ Spec.map (CommRingCat.ofHom R.q) ≫ splitChart hF hF' d =
      Spec.map (CommRingCat.ofHom φ) ≫
        (Spec.map (CommRingCat.ofHom R.κ) ≫ asCuspFibre m F hF hF') ≫
          closedFibreInclusion (asStructure O 3 m F hF) := by
  rw [← Category.assoc, ← Spec.map_comp, ← CommRingCat.ofHom_comp, splitChart,
    specMap_idemGlue_of_unit_neg d.idem _ _ (φ.comp R.q)
      (by rw [RingHom.comp_apply, map_sub, map_one]; exact hφ),
    CommRingCat.ofHom_comp, Spec.map_comp, Category.assoc, d.negChart_reduce hF hF']

end Chart

end Katz.ComponentModel

#print axioms Katz.ComponentModel.splitChart_generic
#print axioms Katz.ComponentModel.splitChart_reduce_pos
#print axioms Katz.ComponentModel.splitChart_reduce_neg
