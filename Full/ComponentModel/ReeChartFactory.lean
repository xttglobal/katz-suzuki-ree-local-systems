/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Full.ComponentModel.ReeChartAlgebra
import Full.ReeChartImage.ProperModelReduction
import ReeChartIntegralClosure
import GaussChartFlatness

/-! # Chart maps from the bounded chart rings into an Artin–Schreier model

For a canonical chart model `canonicalChartModel v c a r A D unit red model`
(`B = O⟨Z⟩ ⊗_{k[Z]} D`, `T = K⟨Z⟩ ⊗_{K[X]} A`, `g = generic : B → T`, `q = reduce : B → D`)
with `D` finite free over `k[Z]` and reduced (every Ree chart; `reeChartResidue_isReduced`):

* `reeChartLift ψ hint`: a ring map `ψ : R₀ → T` with values integral over `g` lifts
  uniquely to `R₀ → B` (from the library's `boundedChart_integrallyClosed`); for
  `R₀ = AdjoinRoot f` over `O[X]` integrality on generators suffices
  (`adjoinRoot_values_integral`).
* `reeCuspChart` (`ReeChartMaps.lean`; chart `j ≠ k`, *cusp case*): if, on the chart ring `T`,
  the affine coordinate `Z` of the model is a unit whose inverse `w` satisfies
  `w² + α₁ w + α₀ = 0` with Gauss-small `α₀, α₁`, the chart map at infinity
  `w ↦ w`, `V ↦ w^m W` lifts to `B`; its spectrum map agrees on `Spec T` with the
  affine chart map (`reeCuspChart_generic`), and its reduction is the cusp point
  (`w = V = 0`) through the closed fibre (`reeCuspChart_reduce`).
* `reeAffineChart` (`ReeChartMaps.lean`; chart `j = k`, *affine case*): if `Z` and `W` are
  integral, the affine chart map lifts (`reeAffineChart_generic`), and its reduction factors
  through the affine chart of the closed fibre (`reeAffineChart_reduce`).
* For canonical chart models both apply through `canonicalChartRings` (`ReeChartMapsCompat.lean`).
-/
noncomputable section
namespace Katz.ComponentModel
open Polynomial Ladic CategoryTheory CategoryTheory.Limits AlgebraicGeometry
  Katz.GaussChartSpecialization Ree.ChartImage
open scoped TensorProduct
set_option autoImplicit false
set_option quotPrecheck false
set_option linter.unusedSectionVars false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 4000000
set_option synthInstance.maxHeartbeats 200000

/-! ## Integrality of the values of a lift out of `AdjoinRoot` -/

theorem adjoinRoot_values_integral {Rb O' S T' : Type} [CommRing Rb] [CommRing O'] [CommRing S]
    [CommRing T'] (gT : S →+* T') {f : O'[X][X]} (ψ : AdjoinRoot f →+* T')
    (hc : ∀ o : O', gT.IsIntegralElem (ψ (AdjoinRoot.of f (C o))))
    (hX : gT.IsIntegralElem (ψ (AdjoinRoot.of f X)))
    (hr : gT.IsIntegralElem (ψ (AdjoinRoot.root f))) (x : AdjoinRoot f) :
    gT.IsIntegralElem (ψ x) := by
  letI := gT.toAlgebra
  change IsIntegral S (ψ x)
  have hc : ∀ o : O', IsIntegral S (ψ (AdjoinRoot.of f (C o))) := hc
  have hX : IsIntegral S (ψ (AdjoinRoot.of f X)) := hX
  have hr : IsIntegral S (ψ (AdjoinRoot.root f)) := hr
  have base : ∀ a : O'[X], IsIntegral S (ψ (AdjoinRoot.of f a)) := by
    intro a
    induction a using Polynomial.induction_on with
    | C o => exact hc o
    | add a b ha hb => rw [map_add, map_add]; exact ha.add hb
    | monomial n o _ =>
      rw [map_mul, map_pow, map_mul, map_pow]
      exact (hc o).mul (hX.pow (n + 1))
  induction x using AdjoinRoot.induction_on with
  | ih p =>
    induction p using Polynomial.induction_on with
    | C a => exact base a
    | add a b ha hb =>
      rw [map_add, map_add]; exact ha.add hb
    | monomial n a _ =>
      rw [map_mul, map_pow, map_mul, map_pow, AdjoinRoot.mk_C, AdjoinRoot.mk_X]
      exact (base a).mul (hr.pow (n + 1))

/-- A root of a monic quadratic with coefficients in the kernel of a map to a
reduced ring is in that kernel. -/
theorem reduce_eq_zero_of_quadratic {B D : Type} [CommRing B] [CommRing D] [IsReduced D]
    (q : B →+* D) (x s₁ s₀ : B) (hx : x ^ 2 + s₁ * x + s₀ = 0) (h₁ : q s₁ = 0) (h₀ : q s₀ = 0) :
    q x = 0 := by
  have h := congrArg q hx
  rw [map_add, map_add, map_mul, map_pow, h₁, h₀, map_zero, zero_mul, add_zero, add_zero] at h
  exact IsReduced.eq_zero _ ⟨2, h⟩

section Chart
variable {L k : Type} [Field L] [Field k] {v : Valuation L NNReal} {c : k →+* L}
    {unit : ∀ x : k, x ≠ 0 → v (c x) = 1} {a : L} {r : Lˣ}
    {A D : Type} [CommRing A] [Algebra L[X] A] [CommRing D] [Algebra k[X] D]
    [Module.Free k[X] D] [Module.Finite k[X] D] [IsReduced D]
    (red : GaussSectionReduction v c unit) (model : ChartModelEquiv v c a r A D)

local notation "Bc" => boundedConstantPullback v c unit D
local notation "Tc" => finitePullback v a r A
local notation "Gs" => unitGaussCompletion v
local notation "g" => (canonicalChartModel v c a r A D unit red model).generic
local notation "q" => (canonicalChartModel v c a r A D unit red model).reduce
local notation "O" => v.valuationSubring

private theorem baseChange_coord' {R S U D' ι : Type} [CommRing R] [CommRing S] [CommRing U]
    [CommRing D'] [Algebra R S] [Algebra R U] [Algebra R D'] (f : S →ₐ[R] U)
    (b : Module.Basis ι R D') (x : S ⊗[R] D') (i : ι) :
    (b.baseChange U).repr (Algebra.TensorProduct.map f (AlgHom.id R D') x) i =
      f ((b.baseChange S).repr x i) := by
  induction x using TensorProduct.induction_on with
  | zero => simp
  | tmul x d => simp [Algebra.smul_def]
  | add a b ha hb => simp [ha, hb]

/-- The generic map of a canonical chart model is injective. -/
theorem canonicalGeneric_injective' : Function.Injective g := by
  classical
  letI : Algebra k[X] (integralGauss v) := (integralGaussConstants v c unit).toAlgebra
  letI : Algebra k[X] (unitGaussCompletion v) :=
    ((polynomialUnitGaussEmbedding v).comp (Polynomial.mapRingHom c)).toAlgebra
  letI : Algebra L[X] (unitGaussCompletion v) := (coordinate v a r).toAlgebra
  let b := Module.Free.chooseBasis k[X] D
  let bB := b.baseChange (integralGauss v)
  let bT := b.baseChange (unitGaussCompletion v)
  let inc : integralGauss v →ₐ[k[X]] unitGaussCompletion v :=
    { (integralGauss v).subtype with commutes' := fun _ => rfl }
  have coord (z : Bc) (i : Module.Free.ChooseBasisIndex k[X] D) :
      bT.repr (model (g z)) i = (bB.repr z i : unitGaussCompletion v) := by
    change bT.repr (model (model.symm _)) i = _
    rw [model.apply_symm_apply]
    exact baseChange_coord' inc b z i
  intro z w h
  apply bB.repr.injective
  apply Finsupp.ext
  intro i
  exact Subtype.ext ((coord z i).symm.trans ((congrArg (fun s => bT.repr (model s) i) h).trans (coord w i)))

/-- The bounded scalars `O⟨Z⟩ → B`, `x ↦ x ⊗ 1`. -/
def reeBoundedScalar : integralGauss v →+* Bc := by
  letI : Algebra k[X] (integralGauss v) := (integralGaussConstants v c unit).toAlgebra
  exact Algebra.TensorProduct.includeLeftRingHom

theorem generic_boundedScalar (x : integralGauss v) :
    g (reeBoundedScalar (c := c) (unit := unit) (D := D) x) = algebraMap Gs Tc (x : Gs) := by
  letI : Algebra k[X] (integralGauss v) := (integralGaussConstants v c unit).toAlgebra
  letI : Algebra k[X] Gs := ((polynomialUnitGaussEmbedding v).comp (Polynomial.mapRingHom c)).toAlgebra
  let inclusion : integralGauss v →ₐ[k[X]] Gs :=
    { toRingHom := (integralGauss v).subtype, commutes' := fun _ => rfl }
  change model.symm (Algebra.TensorProduct.map inclusion (AlgHom.id k[X] D) (x ⊗ₜ[k[X]] (1 : D))) = _
  rw [Algebra.TensorProduct.map_tmul, AlgHom.id_apply]
  exact model.symm.commutes _

theorem reduce_boundedScalar (x : integralGauss v) :
    q (reeBoundedScalar (c := c) (unit := unit) (D := D) x) = algebraMap k[X] D (red.reduce x) := by
  letI : Algebra k[X] (integralGauss v) := (integralGaussConstants v c unit).toAlgebra
  let rd : integralGauss v →ₐ[k[X]] k[X] :=
    { toRingHom := red.reduce, commutes' := fun p => RingHom.congr_fun red.fixesSection p }
  change Algebra.TensorProduct.lid k[X] D (Algebra.TensorProduct.map rd (AlgHom.id k[X] D)
    (x ⊗ₜ[k[X]] (1 : D))) = _
  rw [Algebra.TensorProduct.map_tmul, AlgHom.id_apply, Algebra.TensorProduct.lid_tmul,
    Algebra.smul_def, mul_one]
  rfl

theorem reduce_boundedScalar_small (x : integralGauss v) (hx : ‖(x : Gs)‖ < 1) :
    q (reeBoundedScalar (c := c) (unit := unit) (D := D) x) = 0 := by
  rw [reduce_boundedScalar red model]
  have hk : x ∈ RingHom.ker red.reduce := by
    rw [red.kernel]
    exact hx
  rw [RingHom.mem_ker.mp hk, map_zero]

/-- Constants `O → T`. -/
def chartConstant : O →+* Tc :=
  (algebraMap Gs Tc).comp ((integralGauss v).subtype.comp (integralGaussCoefficient v))

/-- Constants `O → B`. -/
def boundedConstant : O →+* Bc :=
  (reeBoundedScalar (c := c) (unit := unit) (D := D)).comp (integralGaussCoefficient v)

theorem generic_boundedConstant :
    (g).comp (boundedConstant (c := c) (unit := unit) (D := D)) = chartConstant (a := a) (r := r) (A := A) := by
  apply RingHom.ext
  intro o
  exact generic_boundedScalar red model _

/-- Bounded Gauss scalars are integral over the bounded chart ring. -/
theorem gaussScalar_integral (x : Gs) (hx : ‖x‖ ≤ 1) : (g).IsIntegralElem (algebraMap Gs Tc x) := by
  rw [show algebraMap Gs Tc x = g (reeBoundedScalar (c := c) (unit := unit) (D := D) ⟨x, hx⟩) from
    (generic_boundedScalar red model ⟨x, hx⟩).symm]
  exact RingHom.isIntegralElem_map _

theorem chartConstant_integral (o : O) : (g).IsIntegralElem (chartConstant (a := a) (r := r) (A := A) o) := by
  rw [← generic_boundedConstant red model, RingHom.comp_apply]
  exact RingHom.isIntegralElem_map _

theorem reeChartLift_aux {R₀ : Type} [CommRing R₀] (ψ : R₀ →+* Tc)
    (hint : ∀ x, (g).IsIntegralElem (ψ x)) (x : R₀) :
    g (Classical.choose (boundedChart_integrallyClosed red model (ψ x) (hint x))) = ψ x :=
  Classical.choose_spec (boundedChart_integrallyClosed red model (ψ x) (hint x))

/-- **Ree chart lift.** A ring map into the generic chart ring with values integral over
the bounded chart ring lifts to the bounded chart ring. -/
def reeChartLift {R₀ : Type} [CommRing R₀] (ψ : R₀ →+* Tc) (hint : ∀ x, (g).IsIntegralElem (ψ x)) :
    R₀ →+* Bc where
  toFun x := Classical.choose (boundedChart_integrallyClosed red model (ψ x) (hint x))
  map_one' := by
    apply canonicalGeneric_injective' red model
    rw [reeChartLift_aux red model ψ hint, RingHom.map_one ψ, RingHom.map_one]
  map_mul' x y := by
    apply canonicalGeneric_injective' red model
    refine (reeChartLift_aux red model ψ hint (x * y)).trans ?_
    rw [RingHom.map_mul ψ, RingHom.map_mul, reeChartLift_aux red model ψ hint x,
      reeChartLift_aux red model ψ hint y]
  map_zero' := by
    apply canonicalGeneric_injective' red model
    rw [reeChartLift_aux red model ψ hint, RingHom.map_zero ψ, RingHom.map_zero]
  map_add' x y := by
    apply canonicalGeneric_injective' red model
    refine (reeChartLift_aux red model ψ hint (x + y)).trans ?_
    rw [RingHom.map_add ψ, RingHom.map_add, reeChartLift_aux red model ψ hint x,
      reeChartLift_aux red model ψ hint y]

theorem reeChartLift_generic {R₀ : Type} [CommRing R₀] (ψ : R₀ →+* Tc)
    (hint : ∀ x, (g).IsIntegralElem (ψ x)) :
    (g).comp (reeChartLift red model ψ hint) = ψ := by
  apply RingHom.ext
  intro x
  exact Classical.choose_spec (boundedChart_integrallyClosed red model (ψ x) (hint x))

theorem reeChartLift_apply_eq {R₀ : Type} [CommRing R₀] (ψ : R₀ →+* Tc)
    (hint : ∀ x, (g).IsIntegralElem (ψ x)) (x : R₀) (y : Bc) (hy : g y = ψ x) :
    reeChartLift red model ψ hint x = y := by
  apply canonicalGeneric_injective' red model
  rw [hy]
  exact reeChartLift_aux red model ψ hint x

theorem reeChartLift_constant {R₀ : Type} [CommRing R₀] (ψ : R₀ →+* Tc)
    (hint : ∀ x, (g).IsIntegralElem (ψ x)) (ι₀ : O →+* R₀)
    (hι : ψ.comp ι₀ = chartConstant (a := a) (r := r) (A := A)) :
    (reeChartLift red model ψ hint).comp ι₀ = boundedConstant (c := c) (unit := unit) (D := D) := by
  apply RingHom.ext
  intro o
  refine reeChartLift_apply_eq red model ψ hint _ _ ?_
  rw [← RingHom.comp_apply g, generic_boundedConstant red model, ← hι, RingHom.comp_apply]

end Chart

end Katz.ComponentModel
