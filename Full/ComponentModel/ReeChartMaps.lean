/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Full.ComponentModel.ReeChartAlgebra
import Full.ReeChartImage.ProperModelReduction

/-! # Chart maps `Spec B ⟶ asModel O 3 m F` and their reductions (abstract form)

Data (`ChartRings`): rings `B, T, D`, an injective `g : B → T` whose image is integrally
closed in `T` (every element of `T` integral over `g` is in the image), `q : B → D` with
`D` reduced, constants `ι : O → B` over a local ring `O`, and `κ : κ(O) → D` with
`q ∘ ι = κ ∘ residue`. For the canonical chart models of the library this is supplied
by `canonicalChartRings` (`ReeChartMapsCompat.lean`).

On the chart the generic map `Q → 𝒞 = asModel O 3 m F` is given in the affine chart
of `𝒞` by `Z, W ∈ T`, `W³ − W = F(Z)` (constants `g ∘ ι`).

* **Cusp case** (`reeCuspChart`, chart `j ≠ k`, data `CuspData`): `Z = τ⁻¹` for a unit `τ`
  with `τ² + g(β₁) τ + g(β₀) = 0`, `q β₁ = q β₀ = 0`; and `natDegree F < 3m`.
  `reeCuspChart_generic`: `Spec g ≫ chart = Spec (Z, W) ≫ asAffineChart`;
  `reeCuspChart_reduce`: `Spec q ≫ chart = (Spec κ ≫ asCuspFibre) ≫ closedFibreInclusion`.
* **Affine case** (`reeAffineChart`, chart `j = k`, data `AffineData`): `Z, W` integral
  over `g`. `reeAffineChart_generic`, and `reeAffineChart_reduce`: the reduction factors
  through the affine chart `asAffineFibreChart : Spec κ[Z][W]/(W³ − W − F̄) ⟶ 𝒞₀` by
  `AffineData.residue`.
-/
noncomputable section
namespace Katz.ComponentModel
open Polynomial Ladic CategoryTheory CategoryTheory.Limits AlgebraicGeometry Ree.ChartImage
set_option autoImplicit false
set_option linter.unusedSectionVars false

/-! ## Closed-fibre points of the model -/

section Fibre
variable {O : Type} [CommRing O] [IsLocalRing O] (m : ℕ) (F : O[X])

local notation "κ₀" => IsLocalRing.ResidueField O

theorem asCuspRing_constants (hF' : F.natDegree < 3 * m) :
    (asCuspRing (p := 3) hF' (IsLocalRing.residue O)).comp
        ((algebraMap O[X] (asInfinityRing O 3 m F)).comp C) = IsLocalRing.residue O := by
  rw [← RingHom.comp_assoc, asCuspRing, asInfinityLift_base]
  apply RingHom.ext
  intro o
  simp

/-- The cusp `w = V = 0` as a point of the closed fibre. -/
def asCuspFibre (hF : F.natDegree ≤ 3 * m) (hF' : F.natDegree < 3 * m) :
    Spec (CommRingCat.of κ₀) ⟶ closedFibre (asStructure O 3 m F hF) :=
  pullback.lift (Spec.map (CommRingCat.ofHom (asCuspRing (p := 3) hF' (IsLocalRing.residue O))) ≫
      asInfinityChart O 3 m F hF) (𝟙 _) (by
    rw [Category.assoc, asInfinityChart_structure, asInfinityStructure, ← Spec.map_comp,
      ← CommRingCat.ofHom_comp, asCuspRing_constants, Category.id_comp])

theorem asCuspFibre_inclusion (hF : F.natDegree ≤ 3 * m) (hF' : F.natDegree < 3 * m) :
    asCuspFibre m F hF hF' ≫ closedFibreInclusion (asStructure O 3 m F hF) =
      Spec.map (CommRingCat.ofHom (asCuspRing (p := 3) hF' (IsLocalRing.residue O))) ≫
        asInfinityChart O 3 m F hF :=
  pullback.lift_fst _ _ _

/-- The reduced affine chart ring `κ[Z][W]/(W³ − W − F̄(Z))`. -/
abbrev asAffineFibreRing := PrimeASAlgebra 3 (F.map (IsLocalRing.residue O))

/-- Constants of the reduced affine chart. -/
def asAffineFibreConstants : κ₀ →+* asAffineFibreRing F :=
  (algebraMap κ₀[X] (asAffineFibreRing F)).comp C

theorem asAffineFibre_relation :
    primeASGenerator 3 (F.map (IsLocalRing.residue O)) ^ 3 -
        primeASGenerator 3 (F.map (IsLocalRing.residue O)) =
      F.eval₂ ((asAffineFibreConstants F).comp (IsLocalRing.residue O))
        (algebraMap κ₀[X] (asAffineFibreRing F) X) := by
  rw [primeASGenerator_equation, asAffineFibreConstants, RingHom.comp_assoc, ← Polynomial.hom_eval₂]
  rfl

/-- `O[Z][W]/(W³ − W − F) → κ[Z][W]/(W³ − W − F̄)`. -/
def asAffineFibreMap : asAffineRing O 3 F →+* asAffineFibreRing F :=
  asAffineLift ((asAffineFibreConstants F).comp (IsLocalRing.residue O))
    (algebraMap κ₀[X] (asAffineFibreRing F) X) (primeASGenerator 3 _) (asAffineFibre_relation F)

/-- The affine chart of the closed fibre. -/
def asAffineFibreChart (hF : F.natDegree ≤ 3 * m) :
    Spec (CommRingCat.of (asAffineFibreRing F)) ⟶ closedFibre (asStructure O 3 m F hF) :=
  pullback.lift (Spec.map (CommRingCat.ofHom (asAffineFibreMap F)) ≫ asAffineChart O 3 m F hF)
    (Spec.map (CommRingCat.ofHom (asAffineFibreConstants F))) (by
    rw [Category.assoc, asAffineChart_structure, asAffineStructure, ← Spec.map_comp, ← Spec.map_comp,
      ← CommRingCat.ofHom_comp, ← CommRingCat.ofHom_comp]
    congr 2
    rw [← RingHom.comp_assoc, asAffineFibreMap, asAffineLift_base]
    apply RingHom.ext
    intro o
    simp)

theorem asAffineFibreChart_inclusion (hF : F.natDegree ≤ 3 * m) :
    asAffineFibreChart m F hF ≫ closedFibreInclusion (asStructure O 3 m F hF) =
      Spec.map (CommRingCat.ofHom (asAffineFibreMap F)) ≫ asAffineChart O 3 m F hF :=
  pullback.lift_fst _ _ _

end Fibre

theorem asInfinityPolynomial_eval₂ {O : Type} [CommRing O] [Nontrivial O] {m : ℕ} {F : O[X]}
    {S : Type} [CommRing S] (f : O[X] →+* S) (x : S) :
    (asInfinityPolynomial O 3 m F).eval₂ f x =
      x ^ 3 - f (X ^ ((3 - 1) * m)) * x - f (asReflect O 3 m F) := by
  unfold asInfinityPolynomial
  simp only [eval₂_sub, eval₂_mul, eval₂_X_pow, eval₂_C, eval₂_X]

/-! ## Abstract chart rings -/

/-- The data of a chart: `g : B → T` injective with integrally closed image, `q : B → D`
reduced, constants `ι : O → B`, residue constants `κ` with `q ∘ ι = κ ∘ residue`. -/
structure ChartRings (O : Type) [CommRing O] [IsLocalRing O] (B T D : Type) [CommRing B]
    [CommRing T] [CommRing D] where
  g : B →+* T
  q : B →+* D
  ι : O →+* B
  κ : IsLocalRing.ResidueField O →+* D
  injective : Function.Injective g
  closed : ∀ x : T, g.IsIntegralElem x → ∃ b, g b = x
  reduced : IsReduced D
  constants : q.comp ι = κ.comp (IsLocalRing.residue O)

namespace ChartRings
variable {O : Type} [CommRing O] [IsLocalRing O] {B T D : Type} [CommRing B] [CommRing T]
  [CommRing D] (R : ChartRings O B T D)

theorem lift_aux {R₀ : Type} [CommRing R₀] (ψ : R₀ →+* T) (hint : ∀ x, R.g.IsIntegralElem (ψ x))
    (x : R₀) : R.g (Classical.choose (R.closed (ψ x) (hint x))) = ψ x :=
  Classical.choose_spec (R.closed (ψ x) (hint x))

/-- Lift of a ring map with integral values. -/
def lift {R₀ : Type} [CommRing R₀] (ψ : R₀ →+* T) (hint : ∀ x, R.g.IsIntegralElem (ψ x)) :
    R₀ →+* B where
  toFun x := Classical.choose (R.closed (ψ x) (hint x))
  map_one' := by
    apply R.injective
    rw [R.lift_aux ψ hint, RingHom.map_one ψ, RingHom.map_one]
  map_mul' x y := by
    apply R.injective
    refine (R.lift_aux ψ hint (x * y)).trans ?_
    rw [RingHom.map_mul ψ, RingHom.map_mul, R.lift_aux ψ hint x, R.lift_aux ψ hint y]
  map_zero' := by
    apply R.injective
    rw [R.lift_aux ψ hint, RingHom.map_zero ψ, RingHom.map_zero]
  map_add' x y := by
    apply R.injective
    refine (R.lift_aux ψ hint (x + y)).trans ?_
    rw [RingHom.map_add ψ, RingHom.map_add, R.lift_aux ψ hint x, R.lift_aux ψ hint y]

theorem lift_generic {R₀ : Type} [CommRing R₀] (ψ : R₀ →+* T) (hint : ∀ x, R.g.IsIntegralElem (ψ x)) :
    R.g.comp (R.lift ψ hint) = ψ :=
  RingHom.ext (R.lift_aux ψ hint)

theorem lift_eq {R₀ : Type} [CommRing R₀] (ψ : R₀ →+* T) (hint : ∀ x, R.g.IsIntegralElem (ψ x))
    (x : R₀) (y : B) (hy : R.g y = ψ x) : R.lift ψ hint x = y :=
  R.injective ((R.lift_aux ψ hint x).trans hy.symm)

theorem lift_comp {R₀ : Type} [CommRing R₀] (ψ : R₀ →+* T) (hint : ∀ x, R.g.IsIntegralElem (ψ x))
    (j : O →+* R₀) (hj : ψ.comp j = R.g.comp R.ι) : (R.lift ψ hint).comp j = R.ι := by
  apply RingHom.ext
  intro o
  refine R.lift_eq ψ hint _ _ ?_
  rw [← RingHom.comp_apply ψ, hj, RingHom.comp_apply]

theorem constant_integral (o : O) : R.g.IsIntegralElem (R.g (R.ι o)) :=
  RingHom.isIntegralElem_map _

theorem integral_of_adjoinRoot {f : O[X][X]} (ψ : AdjoinRoot f →+* T)
    (hc : ψ.comp ((AdjoinRoot.of f).comp C) = R.g.comp R.ι)
    (hX : R.g.IsIntegralElem (ψ (AdjoinRoot.of f X)))
    (hr : R.g.IsIntegralElem (ψ (AdjoinRoot.root f))) (x : AdjoinRoot f) :
    R.g.IsIntegralElem (ψ x) := by
  letI := R.g.toAlgebra
  change IsIntegral B (ψ x)
  have hc' : ∀ o : O, IsIntegral B (ψ (AdjoinRoot.of f (C o))) := by
    intro o
    have e := RingHom.congr_fun hc o
    simp only [RingHom.comp_apply] at e
    rw [e]
    exact R.constant_integral o
  have hX : IsIntegral B (ψ (AdjoinRoot.of f X)) := hX
  have hr : IsIntegral B (ψ (AdjoinRoot.root f)) := hr
  have base : ∀ a : O[X], IsIntegral B (ψ (AdjoinRoot.of f a)) := by
    intro a
    induction a using Polynomial.induction_on with
    | C o => exact hc' o
    | add a b ha hb => rw [map_add, map_add]; exact ha.add hb
    | monomial n o _ =>
      rw [map_mul, map_pow, map_mul, map_pow]
      exact (hc' o).mul (hX.pow (n + 1))
  induction x using AdjoinRoot.induction_on with
  | ih p =>
    induction p using Polynomial.induction_on with
    | C a => exact base a
    | add a b ha hb =>
      rw [map_add, map_add]; exact ha.add hb
    | monomial n a _ =>
      rw [map_mul, map_pow, map_mul, map_pow, AdjoinRoot.mk_C, AdjoinRoot.mk_X]
      exact (base a).mul (hr.pow (n + 1))

/-- An element satisfying `x³ − a x − b = 0` with `a, b` in the image of `g` is integral. -/
theorem integral_of_cubic (x : T) (a b : B) (hx : x ^ 3 - R.g a * x - R.g b = 0) :
    R.g.IsIntegralElem x := by
  refine ⟨X ^ 3 - (C a * X + C b), ?_, ?_⟩
  · exact monic_X_pow_sub (lt_of_le_of_lt degree_linear_le (by exact_mod_cast (by norm_num : 1 < 3)))
  · simp only [eval₂_sub, eval₂_add, eval₂_mul, eval₂_X_pow, eval₂_C, eval₂_X]
    linear_combination hx

/-- An element satisfying `x² + a x + b = 0` with `a, b` in the image of `g` is integral. -/
theorem integral_of_quadratic (x : T) (a b : B) (hx : x ^ 2 + R.g a * x + R.g b = 0) :
    R.g.IsIntegralElem x := by
  refine ⟨X ^ 2 + (C a * X + C b), ?_, ?_⟩
  · exact monic_X_pow_add (lt_of_le_of_lt degree_linear_le (by exact_mod_cast (by norm_num : 1 < 2)))
  · simp only [eval₂_add, eval₂_mul, eval₂_X_pow, eval₂_C, eval₂_X]
    linear_combination hx

/-- A root of a monic quadratic with coefficients in `ker q` is in `ker q`. -/
theorem reduce_zero_of_quadratic (x b₁ b₀ : B) (hx : x ^ 2 + b₁ * x + b₀ = 0) (h₁ : R.q b₁ = 0)
    (h₀ : R.q b₀ = 0) : R.q x = 0 := by
  haveI := R.reduced
  have h := congrArg R.q hx
  rw [map_add, map_add, map_mul, map_pow, h₁, h₀, map_zero, zero_mul, add_zero, add_zero] at h
  exact IsReduced.eq_zero _ ⟨2, h⟩

end ChartRings

/-! ## Chart maps -/

section Chart
variable {O : Type} [CommRing O] [IsLocalRing O] [Nontrivial O] {B T D : Type} [CommRing B]
  [CommRing T] [CommRing D] (R : ChartRings O B T D) {m : ℕ} (F : O[X])

/-! ### The cusp case -/

/-- Hypotheses of the cusp case: `τ` a unit, `τ² + g β₁ τ + g β₀ = 0`, `q β = 0`, and the
affine relation `W³ − W = F(τ⁻¹)`. -/
structure CuspData where
  τ : Tˣ
  W : T
  β₁ : B
  β₀ : B
  quadratic : (τ : T) ^ 2 + R.g β₁ * τ + R.g β₀ = 0
  small₁ : R.q β₁ = 0
  small₀ : R.q β₀ = 0
  relation : W ^ 3 - W = F.eval₂ (R.g.comp R.ι) ((τ⁻¹ : Tˣ) : T)

variable {R F}

theorem CuspData.unit_integral (d : CuspData R F) : R.g.IsIntegralElem (d.τ : T) :=
  R.integral_of_quadratic _ d.β₁ d.β₀ d.quadratic

/-- The lift of `τ` to `B`. -/
def CuspData.τB (d : CuspData R F) : B := Classical.choose (R.closed _ d.unit_integral)

theorem CuspData.τB_spec (d : CuspData R F) : R.g d.τB = d.τ :=
  Classical.choose_spec (R.closed _ d.unit_integral)

variable (hF : F.natDegree ≤ 3 * m)

/-- `(w, V) = (τ, W τ^m)` on `T`. -/
def CuspData.genericMap (d : CuspData R F) : asInfinityRing O 3 m F →+* T :=
  asInfinityLift (R.g.comp R.ι) (d.τ : T) (d.W * (d.τ : T) ^ m)
    (asInfinityRelation_of_overlap (R.g.comp R.ι) hF d.τ d.W d.relation)

theorem CuspData.genericMap_base (d : CuspData R F) :
    (d.genericMap hF).comp (algebraMap O[X] (asInfinityRing O 3 m F)) =
      Polynomial.eval₂RingHom (R.g.comp R.ι) (d.τ : T) :=
  asInfinityLift_base _ _ _ _

theorem CuspData.genericMap_integral (d : CuspData R F) (x : asInfinityRing O 3 m F) :
    R.g.IsIntegralElem (d.genericMap hF x) := by
  have hbase := d.genericMap_base hF
  apply R.integral_of_adjoinRoot
  · rw [← RingHom.comp_assoc]
    change ((d.genericMap hF).comp (algebraMap O[X] _)).comp C = _
    rw [hbase]
    apply RingHom.ext; intro o; simp
  · change R.g.IsIntegralElem (d.genericMap hF (algebraMap O[X] _ X))
    rw [← RingHom.comp_apply (d.genericMap hF), hbase]
    simpa using d.unit_integral
  · rw [CuspData.genericMap, asInfinityLift_root]
    have hrel := asInfinityRelation_of_overlap (R.g.comp R.ι) hF d.τ d.W d.relation
    unfold AsInfinityRelation at hrel
    apply R.integral_of_cubic _ (d.τB ^ ((3 - 1) * m)) ((asReflect O 3 m F).eval₂ R.ι d.τB)
    rw [map_pow, d.τB_spec, Polynomial.hom_eval₂, d.τB_spec]
    exact hrel

/-- The ring map of the cusp chart, `asInfinityRing → B`. -/
def CuspData.chartRing (d : CuspData R F) : asInfinityRing O 3 m F →+* B :=
  R.lift (d.genericMap hF) (d.genericMap_integral hF)

/-- **The chart map at infinity** `Spec B ⟶ 𝒞` (cusp case). -/
def reeCuspChart (d : CuspData R F) : Spec (CommRingCat.of B) ⟶ asModel O 3 m F hF :=
  Spec.map (CommRingCat.ofHom (d.chartRing hF)) ≫ asInfinityChart O 3 m F hF

/-- **`chart_generic`, cusp case**: on `Spec T` the chart map is the generic map, given in
the affine chart by `(Z, W) = (τ⁻¹, W)`. -/
theorem reeCuspChart_generic (d : CuspData R F) :
    Spec.map (CommRingCat.ofHom R.g) ≫ reeCuspChart hF d =
      Spec.map (CommRingCat.ofHom (asAffineLift (R.g.comp R.ι) ((d.τ⁻¹ : Tˣ) : T) d.W d.relation)) ≫
        asAffineChart O 3 m F hF := by
  rw [reeCuspChart, ← Category.assoc, ← Spec.map_comp, ← CommRingCat.ofHom_comp,
    CuspData.chartRing, R.lift_generic]
  exact (asLift_charts_agree (R.g.comp R.ι) hF d.τ d.W d.relation _).symm

theorem CuspData.chartRing_reduce (hF' : F.natDegree < 3 * m) (d : CuspData R F) :
    R.q.comp (d.chartRing hF) = R.κ.comp (asCuspRing (p := 3) hF' (IsLocalRing.residue O)) := by
  haveI := R.reduced
  set χ := d.chartRing hF
  have hm : m ≠ 0 := by rintro rfl; omega
  have hbase := d.genericMap_base hF
  have hconst : χ.comp ((algebraMap O[X] (asInfinityRing O 3 m F)).comp C) = R.ι := by
    apply R.lift_comp
    rw [← RingHom.comp_assoc, hbase]
    apply RingHom.ext; intro o; simp
  set wB := χ (algebraMap O[X] (asInfinityRing O 3 m F) X)
  have hwB : R.g wB = d.τ := by
    have e := RingHom.congr_fun (R.lift_generic (d.genericMap hF) (d.genericMap_integral hF))
      (algebraMap O[X] (asInfinityRing O 3 m F) X)
    simp only [RingHom.comp_apply] at e
    change R.g wB = _ at e
    rw [e, ← RingHom.comp_apply (d.genericMap hF), hbase]
    simp
  have hw : R.q wB = 0 := by
    apply R.reduce_zero_of_quadratic wB d.β₁ d.β₀ _ d.small₁ d.small₀
    apply R.injective
    rw [map_add, map_add, map_mul, map_pow, map_zero, hwB]
    exact d.quadratic
  have e : χ.comp (AdjoinRoot.of (asInfinityPolynomial O 3 m F)) = Polynomial.eval₂RingHom R.ι wB := by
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

/-- **The reduction of a cusp chart** is the cusp of the closed fibre. -/
theorem reeCuspChart_reduce (hF' : F.natDegree < 3 * m) (d : CuspData R F) :
    Spec.map (CommRingCat.ofHom R.q) ≫ reeCuspChart hF d =
      (Spec.map (CommRingCat.ofHom R.κ) ≫ asCuspFibre m F hF hF') ≫
        closedFibreInclusion (asStructure O 3 m F hF) := by
  rw [Category.assoc, asCuspFibre_inclusion, reeCuspChart, ← Category.assoc, ← Spec.map_comp,
    ← CommRingCat.ofHom_comp, d.chartRing_reduce hF hF', CommRingCat.ofHom_comp, Spec.map_comp,
    Category.assoc]

/-! ### The affine case -/

variable (R F) in
/-- Hypotheses of the affine case. -/
structure AffineData where
  Z : T
  W : T
  relation : W ^ 3 - W = F.eval₂ (R.g.comp R.ι) Z
  integralZ : R.g.IsIntegralElem Z
  integralW : R.g.IsIntegralElem W

/-- The generic affine values. -/
def AffineData.genericMap (d : AffineData R F) : asAffineRing O 3 F →+* T :=
  asAffineLift (R.g.comp R.ι) d.Z d.W d.relation

theorem AffineData.genericMap_integral (d : AffineData R F) (x : asAffineRing O 3 F) :
    R.g.IsIntegralElem (d.genericMap x) := by
  have hbase := asAffineLift_base (R.g.comp R.ι) d.Z d.W d.relation
  apply R.integral_of_adjoinRoot
  · rw [← RingHom.comp_assoc]
    change ((asAffineLift (R.g.comp R.ι) d.Z d.W d.relation).comp (algebraMap O[X] _)).comp C = _
    rw [hbase]
    apply RingHom.ext; intro o; simp
  · change R.g.IsIntegralElem (asAffineLift (R.g.comp R.ι) d.Z d.W d.relation (algebraMap O[X] _ X))
    rw [← RingHom.comp_apply (asAffineLift _ _ _ _), hbase]
    simpa using d.integralZ
  · change R.g.IsIntegralElem (asAffineLift (R.g.comp R.ι) d.Z d.W d.relation (primeASGenerator 3 F))
    rw [asAffineLift_generator]
    exact d.integralW

def AffineData.chartRing (d : AffineData R F) : asAffineRing O 3 F →+* B :=
  R.lift d.genericMap d.genericMap_integral

/-- **The affine chart map** `Spec B ⟶ 𝒞` (affine case). -/
def reeAffineChart (d : AffineData R F) : Spec (CommRingCat.of B) ⟶ asModel O 3 m F hF :=
  Spec.map (CommRingCat.ofHom d.chartRing) ≫ asAffineChart O 3 m F hF

theorem reeAffineChart_generic (d : AffineData R F) :
    Spec.map (CommRingCat.ofHom R.g) ≫ reeAffineChart hF d =
      Spec.map (CommRingCat.ofHom (asAffineLift (R.g.comp R.ι) d.Z d.W d.relation)) ≫
        asAffineChart O 3 m F hF := by
  rw [reeAffineChart, ← Category.assoc, ← Spec.map_comp, ← CommRingCat.ofHom_comp,
    AffineData.chartRing, R.lift_generic]
  rfl

theorem AffineData.chartRing_constants (d : AffineData R F) :
    d.chartRing.comp ((algebraMap O[X] (asAffineRing O 3 F)).comp C) = R.ι := by
  apply R.lift_comp
  rw [← RingHom.comp_assoc]
  change ((asAffineLift (R.g.comp R.ι) d.Z d.W d.relation).comp (algebraMap O[X] _)).comp C = _
  rw [asAffineLift_base]
  apply RingHom.ext; intro o; simp

theorem AffineData.chartRing_base (d : AffineData R F) :
    d.chartRing.comp (algebraMap O[X] (asAffineRing O 3 F)) =
      Polynomial.eval₂RingHom R.ι (d.chartRing (algebraMap O[X] _ X)) := by
  apply Polynomial.ringHom_ext
  · intro o
    simp only [RingHom.comp_apply, coe_eval₂RingHom, eval₂_C]
    exact RingHom.congr_fun d.chartRing_constants o
  · simp only [RingHom.comp_apply, coe_eval₂RingHom, eval₂_X]

/-- The residue chart of the affine case: `Z ↦ q(Z_B)`, `W ↦ q(W_B)`. -/
def AffineData.residue (d : AffineData R F) : asAffineFibreRing F →+* D :=
  AdjoinRoot.lift (Polynomial.eval₂RingHom R.κ (R.q (d.chartRing (algebraMap O[X] _ X))))
    (R.q (d.chartRing (primeASGenerator 3 F))) (by
    have hrel := congrArg (fun x => R.q (d.chartRing x)) (primeASGenerator_equation 3 F)
    simp only [map_sub, map_pow] at hrel
    rw [← RingHom.comp_apply d.chartRing, d.chartRing_base, coe_eval₂RingHom, Polynomial.hom_eval₂,
      R.constants] at hrel
    rw [primeASPolynomial_eval₂, coe_eval₂RingHom, hrel, Polynomial.eval₂_map, sub_self])

theorem AffineData.chartRing_reduce (d : AffineData R F) :
    R.q.comp d.chartRing = d.residue.comp (asAffineFibreMap F) := by
  apply asAdjoinRoot_ringHom_ext
  · apply Polynomial.ringHom_ext
    · intro o
      have e1 := RingHom.congr_fun d.chartRing_constants o
      simp only [RingHom.comp_apply] at e1 ⊢
      change R.q (d.chartRing (algebraMap O[X] _ (C o))) =
        d.residue (asAffineFibreMap F (algebraMap O[X] _ (C o)))
      rw [e1, ← RingHom.comp_apply (asAffineFibreMap F), asAffineFibreMap, asAffineLift_base]
      simp only [coe_eval₂RingHom, eval₂_C, RingHom.comp_apply, asAffineFibreConstants]
      rw [AffineData.residue, AdjoinRoot.algebraMap_eq (f := primeASPolynomial 3 (F.map (IsLocalRing.residue O))),
        AdjoinRoot.lift_of]
      simp only [coe_eval₂RingHom, eval₂_C]
      rw [← RingHom.comp_apply, R.constants, RingHom.comp_apply]
    · change R.q (d.chartRing (algebraMap O[X] _ X)) =
        d.residue (asAffineFibreMap F (algebraMap O[X] _ X))
      rw [← RingHom.comp_apply (asAffineFibreMap F), asAffineFibreMap, asAffineLift_base]
      simp only [coe_eval₂RingHom, eval₂_X]
      rw [AffineData.residue, AdjoinRoot.algebraMap_eq (f := primeASPolynomial 3 (F.map (IsLocalRing.residue O))),
        AdjoinRoot.lift_of]
      simp
  · change R.q (d.chartRing (primeASGenerator 3 F)) =
      d.residue (asAffineFibreMap F (primeASGenerator 3 F))
    rw [asAffineFibreMap, asAffineLift_generator, AffineData.residue]
    exact (AdjoinRoot.lift_root _).symm

/-- **The reduction of the affine chart** factors through the affine chart of the closed
fibre. -/
theorem reeAffineChart_reduce (d : AffineData R F) :
    Spec.map (CommRingCat.ofHom R.q) ≫ reeAffineChart hF d =
      (Spec.map (CommRingCat.ofHom d.residue) ≫ asAffineFibreChart m F hF) ≫
        closedFibreInclusion (asStructure O 3 m F hF) := by
  rw [Category.assoc, asAffineFibreChart_inclusion, reeAffineChart, ← Category.assoc, ← Spec.map_comp,
    ← CommRingCat.ofHom_comp, d.chartRing_reduce, CommRingCat.ofHom_comp, Spec.map_comp,
    Category.assoc]

end Chart

end Katz.ComponentModel
