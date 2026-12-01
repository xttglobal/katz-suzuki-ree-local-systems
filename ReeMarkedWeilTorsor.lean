/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import ReeMarkedWeilFiber
import ReePrimeMarkedFrobenius
import Mathlib.RepresentationTheory.Intertwining

/-! The deck translation determined by semilinear Frobenius implements exactly
the same conjugation on the geometric fundamental group as arithmetic Frobenius. -/
noncomputable section
namespace Ree.MarkedWeil
open CategoryTheory AlgebraicGeometry Ladic Module
universe u
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
section General
variable {X : Scheme.{u}} {Ω : Type u} [Field Ω] [IsSepClosed Ω]
    (ξ : Spec (.of Ω) ⟶ X) (b : X ≅ X) (s : Spec (.of Ω) ≅ Spec (.of Ω))
    (base : ξ ≫ b.hom = s.hom ≫ ξ)
    (Y : FiniteEtaleOver X) (S : Y.left ⟶ Y.left) (sq : S ≫ Y.hom = Y.hom ≫ b.hom)
    {G : Type u} [Group G] (deck : G →* Aut Y) (p : (finiteEtaleGeometricFiber ξ).obj Y)
    (regular : Function.Bijective (fun g : G =>
      (finiteEtaleGeometricFiber ξ).map (deck g).hom p))
    (comm : ∀ g : G, (deck g).hom.hom.left ≫ S = S ≫ (deck g).hom.hom.left)

local notation "P" => finiteEtaleGeometricFiber ξ
local notation "T" => torsorFiberEquiv P Y deck p regular
local notation "M" => torsorFiberMonodromy P Y deck p regular
local notation "L" => fiberOperator ξ b s base Y S sq

def weilDeckElement : G := ((T).symm (L p))⁻¹

include comm in
theorem operator_deck (g : G) (q : (P).obj Y) :
    L ((P).map (deck g).hom q) = (P).map (deck g).hom (L q) := by
  apply Subtype.ext
  change s.inv ≫ (q.val ≫ (deck g).hom.hom.left) ≫ S =
    (s.inv ≫ q.val ≫ S) ≫ (deck g).hom.hom.left
  simp only [Category.assoc, comm]

include comm in
theorem weilDeck_pow_eq_one_iff (k : ℕ) :
    (weilDeckElement ξ b s base Y S sq deck p regular)^k=1 ↔ L^[k] p=p := by
  let t := (T).symm (L p)
  have ht : T t=L p := (T).apply_symm_apply _
  have h1 : T 1=p := by
    change (P).map (deck 1).hom p=p
    rw [map_one]
    change (P).map (𝟙 Y) p=p
    rw [(P).map_id]
    rfl
  have iter (j : ℕ) : T (t^j)=L^[j] p := by
    induction j with
    | zero => simpa using h1
    | succ j ih =>
      rw [pow_succ,torsorFiberEquiv_mul,ht,←operator_deck ξ b s base Y S sq deck comm,
        Function.iterate_succ_apply',←ih]
      rfl
  change (t⁻¹)^k=1 ↔ _
  rw [inv_pow,inv_eq_one,←(T).injective.eq_iff,iter,h1]

include comm in
theorem weilDeck_conjugation (g : FiniteEtaleFundamentalGroup ξ) :
    weilDeckElement ξ b s base Y S sq deck p regular * M g =
      M (geometricTwist ξ b s base g) * weilDeckElement ξ b s base Y S sq deck p regular := by
  let t := (T).symm (L p)
  let g' := geometricTwist ξ b s base g
  have ht : T t = L p := (T).apply_symm_apply _
  let a := torsorFiberTranslation P Y deck p regular g
  let a' := torsorFiberTranslation P Y deck p regular g'
  have ha : T a = g.hom.app Y p := (T).apply_symm_apply _
  have h : T (a * t) = T (t * a') := by
    calc
      _ = (P).map (deck a).hom (L p) := (torsorFiberEquiv_mul P Y deck p regular a t).trans (congrArg _ ht)
      _ = L (T a) := (operator_deck ξ b s base Y S sq deck comm a p).symm
      _ = L (g.hom.app Y p) := congrArg L ha
      _ = g'.hom.app Y (L p) := fiberOperator_conjugation ξ b s base g Y S sq p
      _ = g'.hom.app Y (T t) := congrArg (g'.hom.app Y) ht.symm
      _ = T (t * a') := torsorFiberTranslation_action P Y deck p regular g' t
  have hi := congrArg (fun z : G => z⁻¹) ((T).injective h)
  change t⁻¹ * a⁻¹ = a'⁻¹ * t⁻¹
  simpa only [mul_inv_rev] using hi

theorem weilDeck_eq_of_lift (g : G) (hg : L p = (P).map (deck g).hom p) :
    weilDeckElement ξ b s base Y S sq deck p regular = g⁻¹ := by
  change ((T).symm (L p))⁻¹ = g⁻¹
  exact congrArg Inv.inv ((T).symm_apply_eq.mpr hg)

include comm regular in
/-- Transport a period-seven deck computation to any reference point
in the same regular geometric fiber. -/
theorem seventh_at_reference {p₀ : (P).obj Y} {g : G}
    (period : g^7 = 1) (atPoint : L p₀ = (P).map (deck g).hom p₀) :
    ∃ k : G, k^7 = 1 ∧ L p = (P).map (deck k).hom p := by
  let a := (T).symm p₀
  let t := (T).symm (L p)
  have ha : T a = p₀ := (T).apply_symm_apply _
  have ht : T t = L p := (T).apply_symm_apply _
  have eq : T (a*t) = T (g*a) := by
    rw [torsorFiberEquiv_mul, ht, ← operator_deck ξ b s base Y S sq deck comm a p,
      show (P).map (deck a).hom p = p₀ from ha, atPoint, torsorFiberEquiv_mul, ha]
  have t_eq : t = a⁻¹ * g * a := by
    have h := congrArg (fun z : G => a⁻¹ * z) ((T).injective eq)
    simpa only [← mul_assoc, inv_mul_cancel, one_mul] using h
  refine ⟨t, ?_, ht.symm⟩
  calc
    t^7 = a⁻¹ * g^7 * a := by
      rw [t_eq]
      simpa [MulAut.conj_apply] using (map_pow (MulAut.conj a⁻¹) g 7).symm
    _ = 1 := by rw [period]; group

end General

variable {X : Scheme} {Ω : Type} [Field Ω] [IsSepClosed Ω]
    (ξ : Spec (.of Ω) ⟶ X) (b : X ≅ X) (s : Spec (.of Ω) ≅ Spec (.of Ω))
    (base : ξ ≫ b.hom = s.hom ≫ ξ)
local notation "P" => finiteEtaleGeometricFiber ξ
local instance (n : ℕ) : Fintype (ReeField n) := Fintype.ofFinite _
local instance (n : ℕ) : DecidableEq (ReeField n) := Classical.decEq _

/-- No finite-field model of the geometric cover is needed in this
comparison. The two conjugations follow from the field-point actions. -/
theorem incompatible_at_one {n : ℕ} (Y : FiniteEtaleOver X)
    (S : Y.left ⟶ Y.left) (sq : S ≫ Y.hom = Y.hom ≫ b.hom)
    (deck : ReeMatrixGroup n →* Aut Y) (p : (finiteEtaleGeometricFiber ξ).obj Y)
    (regular : Function.Bijective (fun g : ReeMatrixGroup n => (P).map (deck g).hom p))
    (comm : ∀ g : ReeMatrixGroup n, (deck g).hom.hom.left ≫ S = S ≫ (deck g).hom.hom.left)
    (g₇ : ReeMatrixGroup n) (period : g₇^7 = 1)
    (lift : fiberOperator ξ b s base Y S sq p = (P).map (deck g₇).hom p)
    {X₀ : Scheme} (π : X ⟶ X₀) (overBase : b.hom ≫ π = π)
    {V W : Type*} [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V] [Nontrivial V]
    [AddCommGroup W] [Module ℂ W] (hD : finrank ℂ V = D n)
    (A : Representation ℂ (FiniteEtaleFundamentalGroup (ξ ≫ π)) V)
    (B : Representation ℂ (ReeMatrixGroup n) W)
    (irr : ∀ U : Submodule ℂ V, (∀ g : FiniteEtaleFundamentalGroup ξ, ∀ v ∈ U,
      A (finiteEtaleBaseChangeFundamentalGroupMap π ξ g) v ∈ U) → U = ⊥ ∨ U = ⊤)
    (φ : AddChar (ZMod 3) ℂ) (hp : φ ≠ 0)
    (traceA : LinearMap.trace ℂ V (A (arithmeticElement ξ b s base π overBase)) =
      DefiningField.normalizedTrace n φ (1 : ReeField n))
    (pure : ‖LinearMap.det (A (arithmeticElement ξ b s base π overBase))‖ = 1) :
    ¬ Nonempty (Representation.Equiv (A.comp (finiteEtaleBaseChangeFundamentalGroupMap π ξ))
      (B.comp (torsorFiberMonodromy P Y deck p regular))) := by
  rintro ⟨e⟩
  let ι := finiteEtaleBaseChangeFundamentalGroupMap π ξ
  let f := arithmeticElement ξ b s base π overBase
  let u := weilDeckElement ξ b s base Y S sq deck p regular
  let μ := torsorFiberMonodromy P Y deck p regular
  let α := geometricTwist ξ b s base
  let B' : ReeMatrixGroup n →* End ℂ V := e.toLinearEquiv.symm.conjRingEquiv.toMonoidHom.comp B
  have he (g : FiniteEtaleFundamentalGroup ξ) : A (ι g) = B' (μ g) := by
    apply LinearMap.ext
    intro v
    apply e.toLinearEquiv.injective
    change e (A (ι g) v) = e.toLinearEquiv (e.toLinearEquiv.symm (B (μ g) (e v)))
    rw [e.toLinearEquiv.apply_symm_apply]
    exact LinearMap.congr_fun (e.toIntertwiningMap.isIntertwining' g) v
  have order : u^7 = 1 := by
    rw [show u = g₇⁻¹ from weilDeck_eq_of_lift ξ b s base Y S sq deck p regular g₇ lift,
      inv_pow, period, inv_one]
  apply GrossMarkedPoint.unscaled_frobenius_incompatible n φ hp hD
    (fun g => A (ι g)) α irr (A f) (B' u) traceA pure (by rw [← map_pow, order, map_one])
  · intro g
    exact (map_mul A _ _).symm.trans ((congrArg A (arithmetic_conjugation ξ b s base π overBase g)).trans
      (map_mul A _ _))
  · intro g
    rw [he, he, ← map_mul, ← map_mul]
    exact congrArg B' (weilDeck_conjugation ξ b s base Y S sq deck p regular comm g)

end Ree.MarkedWeil
