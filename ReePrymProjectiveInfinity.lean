/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import ReePrymProperModel
import NormalizedCurveAffineChart
import ResidueDegreeOneLift

/-! The unique infinite place of the smooth affine cubic occurs on its
proper normalization over the origin of the reciprocal chart. This
identifies a point of the compactified scheme for each parameter. -/
noncomputable section
namespace Ree.DefiningField.PrymModel
open CategoryTheory AlgebraicGeometry Ladic Polynomial RationalChartOverlap
open InfinityChart
set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true
set_option maxHeartbeats 700000
variable (k : Type) [Field k] [CharP k 3]
local notation "Q" => RatFunc k
local notation "R" => inverseRing k
local notation "σ" => RationalInversion.coordinateInversion k

def inverseChart : Spec (.of R) ⟶ RationalBase.base (K := k) :=
  (Scheme.Spec.mapIso (RationalInversion.polynomialEquiv k).toRingEquiv.toCommRingCatIso.op).hom ≫
    RationalBase.infinity

instance : IsOpenImmersion (inverseChart k) := by unfold inverseChart; infer_instance

def infinityPoint : RationalBase.base (K := k) :=
  inverseChart k ⟨infinityBaseIdeal k, (infinityBasePlace k).isPrime⟩

def inverseOrigin : R →+* k := (evalRingHom (0:k)).comp (RationalInversion.polynomialEquiv k).symm.toRingHom

private theorem inverseOrigin_onto : Function.Surjective (inverseOrigin k) := by
  intro a
  exact ⟨RationalInversion.polynomialEquiv k (C a), by simp [inverseOrigin]⟩

private theorem inverseOrigin_ker : RingHom.ker (inverseOrigin k) = infinityBaseIdeal k := by
  let e := RationalInversion.polynomialEquiv k
  apply Ideal.ext
  intro x
  obtain ⟨a,rfl⟩ := e.surjective x
  rw [RingHom.mem_ker, Ideal.mem_span_singleton]
  change (e.symm (e a)).eval 0 = 0 ↔ e X ∣ e a
  rw [e.symm_apply_apply, ← coeff_zero_eq_eval_zero, ← X_dvd_iff]
  exact ⟨fun h => e.toRingHom.map_dvd h, fun h => by simpa using e.symm.toRingHom.map_dvd h⟩

private theorem inverseChartMap :
    (algebraMap R Q).comp (RationalInversion.polynomialEquiv k).toRingHom =
      (σ).toRingHom.comp (algebraMap k[X] Q) := by
  apply Polynomial.ringHom_ext
  · intro a
    change ((RationalInversion.polynomialEquiv k (C a) : R) : Q) = σ (algebraMap k[X] Q (C a))
    rw [show algebraMap k[X] Q (C a) = algebraMap k Q a from (IsScalarTower.algebraMap_apply k k[X] Q a).symm]
    exact ((congrArg Subtype.val ((RationalInversion.polynomialEquiv k).commutes a))).trans ((σ).commutes a).symm
  · change (RationalInversion.polynomialEquiv k X : Q) = σ (algebraMap k[X] Q X)
    rw [RatFunc.algebraMap_X, RationalInversion.coordinateInversion_X, RationalInversion.polynomialEquiv_X]

variable (F : Type) [CommRing F] [Algebra (RatFunc k) F]
private abbrev reciprocalMap := (algebraMap Q F).comp (algebraMap R Q)

theorem genericMorphism_inverseChart :
    Spec.map (CommRingCat.ofHom (reciprocalMap k F)) ≫ inverseChart k = genericMorphism k F := by
  have chart : Spec.map (CommRingCat.ofHom (algebraMap R Q)) ≫ inverseChart k = genericPoint k := by
    change Spec.map (CommRingCat.ofHom (algebraMap R Q)) ≫
      Spec.map (CommRingCat.ofHom (RationalInversion.polynomialEquiv k).toRingHom) ≫ RationalBase.infinity = _
    rw [← Category.assoc, ← Spec.map_comp]
    change Spec.map (CommRingCat.ofHom ((algebraMap R Q).comp (RationalInversion.polynomialEquiv k).toRingHom)) ≫ _ = _
    rw [inverseChartMap, genericPoint_reciprocal]
  change Spec.map (CommRingCat.ofHom (algebraMap R Q) ≫ CommRingCat.ofHom (algebraMap Q F)) ≫ _ = _
  rw [Spec.map_comp, Category.assoc, chart]
  rfl

def infinityFibre :
    letI := (reciprocalMap k F).toAlgebra
    (infinityBaseIdeal k).primesOver (integralClosure R F) ≃
      {x : compactCurve k F // cover k F x = infinityPoint k} :=
  Katz.NormalizedCurve.fibre (reciprocalMap k F) (inverseChart k) (genericMorphism k F)
    (genericMorphism_inverseChart k F) ⟨infinityBaseIdeal k, (infinityBasePlace k).isPrime⟩

theorem projectiveInfinity_unique (f : k[X]) (pos : 0 < f.natDegree) (prime : ¬3 ∣ f.natDegree) :
    ∃! x : compactCurve k (prymCubicField f), cover k _ x = infinityPoint k := by
  let F := prymCubicField f
  letI := (reciprocalMap k F).toAlgebra
  let I := (infinityBaseIdeal k).primesOver (integralClosure R F)
  let e := infinityFibre k F
  obtain ⟨P,hp,hov,only,_,_⟩ := primeToDegree_uniqueASInfinity f pos prime
  let z : I := ⟨P,hp,hov⟩
  refine ⟨(e z).val, (e z).property, ?_⟩
  intro x hx
  let w := e.symm ⟨x,hx⟩
  have hw : w = z := Subtype.ext (only w.val w.property.1 w.property.2)
  exact congrArg Subtype.val ((e.apply_symm_apply ⟨x,hx⟩).symm.trans (congrArg e hw))

theorem prym_projectiveInfinitePoints (n : ℕ) (t : k) :
    (∃! x : compactCurve k (prymCubicField (prymPhase n t)), cover k _ x = infinityPoint k) ∧
    (∃! x : compactCurve k (prymCubicField ((prymPhase n t).comp (X^2))), cover k _ x = infinityPoint k) := by
  have h := D_mod_three n
  constructor <;> apply projectiveInfinity_unique <;>
    simp only [natDegree_comp, natDegree_X_pow, prymPhase_degree, Nat.dvd_iff_mod_eq_zero] <;> omega

/-- Over any field of definition, infinity contributes just one
field-valued point. This includes non-algebraically-closed finite fields. -/
theorem projectiveInfinity_uniqueOverField {K : Type} [Field K] (i : k →+* K) (f : k[X]) (pos : 0 < f.natDegree) (prime : ¬3 ∣ f.natDegree) :
    ∃! x : Spec (.of K) ⟶ compactCurve k (prymCubicField f),
      x ≫ cover k _ = Spec.map (CommRingCat.ofHom (i.comp (inverseOrigin k))) ≫ inverseChart k := by
  let F := prymCubicField f
  letI := (reciprocalMap k F).toAlgebra
  let ρ := inverseOrigin k
  obtain ⟨P,hp,hov,only,_,d⟩ := primeToDegree_uniqueASInfinity f pos prime
  letI : P.IsPrime := hp
  have hρ : RingHom.ker ρ = infinityBaseIdeal k := inverseOrigin_ker k
  letI : P.LiesOver (RingHom.ker ρ) := hρ.symm ▸ hov
  obtain ⟨ψ,ext,unique⟩ := Katz.NormalizedCurve.residueDegreeOneLiftTo i ρ (inverseOrigin_onto k) P
    (by rw [hρ]; exact only) (hρ.symm ▸ d)
  let e := Katz.NormalizedCurve.fieldPointLifts (reciprocalMap k F) (inverseChart k) (genericMorphism k F)
    (genericMorphism_inverseChart k F) (i.comp ρ)
  let z := e ⟨ψ,ext⟩
  refine ⟨z.val,z.property,?_⟩
  intro x hx
  let τ := e.symm ⟨x,hx⟩
  have ht : τ = ⟨ψ,ext⟩ := Subtype.ext (unique τ.val τ.property)
  exact congrArg Subtype.val ((e.apply_symm_apply ⟨x,hx⟩).symm.trans (congrArg e ht))

theorem projectiveInfinity_uniqueRational (f : k[X]) (pos : 0 < f.natDegree) (prime : ¬3 ∣ f.natDegree) :
    ∃! x : Spec (.of k) ⟶ compactCurve k (prymCubicField f),
      x ≫ cover k _ = Spec.map (CommRingCat.ofHom (inverseOrigin k)) ≫ inverseChart k := by
  simpa only [RingHom.id_comp] using projectiveInfinity_uniqueOverField k (RingHom.id k) f pos prime

end Ree.DefiningField.PrymModel
