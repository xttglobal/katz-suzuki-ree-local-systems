/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import ReePrymAffineNormalization
import ReePrymProjectiveInfinity
import ReePrymRationalPoints

/-! Field-valued points of the proper cubic consist of its affine
equation and the unique rational point over infinity. -/
noncomputable section
namespace Ree.DefiningField.PrymModel
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry Ladic Polynomial InfinityChart
open scoped LaurentPolynomial
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 650000
variable (k : Type) [Field k] [CharP k 3]

def sectionAtInfinity : Spec (.of k) ⟶ RationalBase.base (K := k) :=
  Spec.map (CommRingCat.ofHom (evalRingHom (0:k))) ≫ RationalBase.infinity

private theorem sectionAtInfinity_inverse :
    Spec.map (CommRingCat.ofHom (inverseOrigin k)) ≫ inverseChart k = sectionAtInfinity k := by
  unfold inverseChart sectionAtInfinity
  rw [← Category.assoc]
  change (Spec.map (CommRingCat.ofHom (inverseOrigin k)) ≫
    Spec.map (CommRingCat.ofHom (RationalInversion.polynomialEquiv k).toRingHom)) ≫ _ = _
  rw [← Spec.map_comp]
  have h : (inverseOrigin k).comp (RationalInversion.polynomialEquiv k).toRingHom = evalRingHom (0:k) :=
    RingHom.ext (fun a => by simp [inverseOrigin])
  exact congrArg (fun m : k[X] →+* k => Spec.map (CommRingCat.ofHom m) ≫ RationalBase.infinity) h

private theorem sectionAtInfinity_over :
    sectionAtInfinity k ≫ RationalBase.structureMap = 𝟙 _ := by
  rw [sectionAtInfinity, Category.assoc, RationalBase.infinity_structure]
  change Spec.map _ ≫ Spec.map (CommRingCat.ofHom (C : k →+* k[X])) = _
  rw [← Spec.map_comp, ← Spec.map_id]
  apply congrArg Spec.map
  ext a
  exact eval_C

variable (K : Type) [Field K] [Algebra k K]
local notation "coeff" => algebraMap k K

def sectionAtInfinityOver : Spec (.of K) ⟶ RationalBase.base (K := k) :=
  Spec.map (CommRingCat.ofHom (eval₂RingHom coeff (0:K))) ≫ RationalBase.infinity

theorem sectionAtInfinityOver_factors : sectionAtInfinityOver k K = Spec.map (CommRingCat.ofHom coeff) ≫ sectionAtInfinity k := by
  rw [sectionAtInfinityOver,sectionAtInfinity,← Category.assoc,← Spec.map_comp]
  congr 1
  apply congrArg Spec.map
  apply CommRingCat.hom_ext
  apply Polynomial.ringHom_ext <;> simp

private theorem sectionAtInfinity_disjoint (a : Spec (.of K) ⟶ Spec (.of k[X])) :
    a ≫ RationalBase.affine ≠ sectionAtInfinityOver k K := by
  intro h
  let b := Spec.map (CommRingCat.ofHom (eval₂RingHom coeff (0:K)))
  let pb := binaryGluing_isPullback (RationalBase.negative (K := k)) RationalBase.positive
  let s := pb.lift a b h
  have hs : s ≫ RationalBase.positive = b := pb.lift_snd _ _ _
  obtain ⟨τ,hτ⟩ := Spec.map_surjective s
  rw [← hτ] at hs
  change Spec.map τ ≫ Spec.map (CommRingCat.ofHom (laurentCoordinate (K := k))) =
    Spec.map (CommRingCat.ofHom (eval₂RingHom coeff (0:K))) at hs
  rw [← Spec.map_comp, Spec.map_inj] at hs
  have hx := ConcreteCategory.congr_hom hs (X : k[X])
  change τ.hom (laurentCoordinate (X : k[X])) = eval₂ coeff (0:K) (X : k[X]) at hx
  simp only [laurentCoordinate, coe_eval₂RingHom, eval₂_X] at hx
  exact ((LaurentPolynomial.isUnit_T (R := k) 1).map τ.hom).ne_zero hx

private theorem affine_or_infinity (a : Spec (.of K) ⟶ RationalBase.base (K := k))
    (hbase : a ≫ RationalBase.structureMap = Spec.map (CommRingCat.ofHom coeff)) :
    (∃ b, b ≫ RationalBase.affine = a) ∨ a = sectionAtInfinityOver k K := by
  rcases fieldPoint_factors_binary RationalBase.affine RationalBase.infinity RationalBase.covered a with ha | ⟨b,hb⟩
  · exact Or.inl ha
  obtain ⟨τ,hτ⟩ := Spec.map_surjective b
  rw [← hτ] at hb
  have hc : τ.hom.comp (C : k →+* k[X]) = coeff := by
    have hs := (congrArg (fun m => m ≫ RationalBase.structureMap) hb).trans hbase
    rw [Category.assoc, RationalBase.infinity_structure] at hs
    change Spec.map τ ≫ Spec.map (CommRingCat.ofHom (C : k →+* k[X])) = _ at hs
    rw [← Spec.map_comp, Spec.map_inj] at hs
    exact congrArg CommRingCat.Hom.hom hs
  by_cases hz : τ.hom X = 0
  · right
    have e : τ.hom = eval₂RingHom coeff (0:K) := Polynomial.ringHom_ext
      (fun c => (RingHom.congr_fun hc c).trans (by simp)) (by simpa using hz)
    exact hb.symm.trans (congrArg (fun m : k[X] →+* K =>
      Spec.map (CommRingCat.ofHom m) ≫ RationalBase.infinity) e)
  · left
    let i := laurentCoordinate (K := k)
    letI := i.toAlgebra
    letI : IsLocalization.Away (X : k[X]) k[T;T⁻¹] := laurentCoordinate_localization
    let γ : k[T;T⁻¹] →+* K := IsLocalization.Away.lift X (isUnit_iff_ne_zero.mpr hz)
    have hγ : γ.comp i = τ.hom := IsLocalization.Away.lift_comp _ _
    let s := Spec.map (CommRingCat.ofHom γ)
    have hs : s ≫ RationalBase.positive = Spec.map τ := by
      change Spec.map _ ≫ Spec.map (CommRingCat.ofHom i) = _
      rw [← Spec.map_comp]
      exact congrArg (fun m : k[X] →+* K => Spec.map (CommRingCat.ofHom m)) hγ
    refine ⟨s ≫ RationalBase.negative, ?_⟩
    have glued : RationalBase.negative (K := k) ≫ RationalBase.affine =
        RationalBase.positive ≫ RationalBase.infinity := pushout.condition
    rw [Category.assoc, glued, ← Category.assoc, hs, hb]

variable (f : k[X]) (pos : 0 < f.natDegree) (prime : ¬3 ∣ f.natDegree)
local notation "F" => prymCubicField f
local notation "A" => PrimeASAlgebra 3 f
abbrev compactPoints :=
  {a : Spec (.of k) ⟶ compactCurve k F // a ≫ (cover k F ≫ RationalBase.structureMap) = 𝟙 _}

private theorem affineCubicChart_structure :
    affineCubicChart f pos prime ≫ (cover k F ≫ RationalBase.structureMap) =
      Spec.map (CommRingCat.ofHom (algebraMap k A)) := by
  rw [← Category.assoc, affineCubicChart_over, Category.assoc, RationalBase.affine_structure]
  change Spec.map _ ≫ Spec.map (CommRingCat.ofHom (C : k →+* k[X])) = _
  rw [← Spec.map_comp]
  exact congrArg (fun m : k →+* A => Spec.map (CommRingCat.ofHom m))
    (IsScalarTower.algebraMap_eq k k[X] A).symm

abbrev relativeCompactPoints :=
  {a : Spec (.of K) ⟶ compactCurve k F //
    a ≫ (cover k F ≫ RationalBase.structureMap) = Spec.map (CommRingCat.ofHom coeff)}

include pos prime in
def relativeCompactPointsEquiv : Option (ASPoints (fun x : K => aeval x f)) ≃ relativeCompactPoints k K f := by
  classical
  let i := affineCubicChart f pos prime
  let e := (asExtensionPointsEquiv (E := K) f).trans (extensionAlgebraPointsAsScheme (K := k) K A)
  have atInf : ∃! a : Spec (.of K) ⟶ compactCurve k F, a ≫ cover k F = sectionAtInfinityOver k K := by
    have eq : Spec.map (CommRingCat.ofHom ((coeff).comp (inverseOrigin k))) ≫ inverseChart k = sectionAtInfinityOver k K := by
      rw [sectionAtInfinityOver_factors,← sectionAtInfinity_inverse]
      change (Spec.map (CommRingCat.ofHom (inverseOrigin k) ≫ CommRingCat.ofHom coeff)) ≫ _ = _
      rw [Spec.map_comp,Category.assoc]
    simpa only [eq] using projectiveInfinity_uniqueOverField k coeff f pos prime
  let s := atInf.exists.choose
  have hs : s ≫ cover k F = sectionAtInfinityOver k K := atInf.exists.choose_spec
  let z : relativeCompactPoints k K f := ⟨s, by rw [← Category.assoc, hs, sectionAtInfinityOver_factors,Category.assoc, sectionAtInfinity_over,Category.comp_id]⟩
  let embed (b : affinePointsOver (K := k) K A) : relativeCompactPoints k K f :=
    ⟨b.val ≫ i, by rw [Category.assoc, show i ≫ (cover k F ≫ RationalBase.structureMap) = _ from
      affineCubicChart_structure k f pos prime]; exact b.property⟩
  have never (b : affinePointsOver (K := k) K A) : embed b ≠ z := by
    intro he
    have h := congrArg (fun a : relativeCompactPoints k K f => a.val ≫ cover k F) he
    change (b.val ≫ i) ≫ cover k F = s ≫ cover k F at h
    rw [hs, Category.assoc, show i ≫ cover k F = _ from affineCubicChart_over f pos prime, ← Category.assoc] at h
    exact sectionAtInfinity_disjoint k K _ h
  refine Equiv.ofBijective (fun p => p.elim z (fun b => embed (e b))) ⟨?_, ?_⟩
  · rintro (_ | a) (_ | b) h
    · rfl
    · exact (never _ h.symm).elim
    · exact (never _ h).elim
    · exact congrArg some (e.injective (Subtype.ext ((cancel_mono i).mp (congrArg Subtype.val h))))
  · intro a
    rcases affine_or_infinity k K (a.val ≫ cover k F) (by simpa only [Category.assoc] using a.property) with ⟨b,hb⟩ | ht
    · have range : Set.range a.val ⊆ Set.range i := by
        rintro _ ⟨x,rfl⟩
        exact (affineCubicChart_range f pos prime _).mpr
          ⟨b x, congrArg (fun g : Spec (.of K) ⟶ RationalBase.base (K := k) => g x) hb⟩
      let l := IsOpenImmersion.lift i a.val range
      have hl : l ≫ i = a.val := IsOpenImmersion.lift_fac i a.val range
      let v : affinePointsOver (K := k) K A := ⟨l, by
        rw [← affineCubicChart_structure k f pos prime, ← Category.assoc, hl]
        exact a.property⟩
      exact ⟨some (e.symm v), by change embed (e (e.symm v)) = a; rw [e.apply_symm_apply]; exact Subtype.ext hl⟩
    · exact ⟨none, Subtype.ext (atInf.unique hs ht)⟩

include pos prime in
def compactPointsEquiv : Option (ASPoints (fun x : k => f.eval x)) ≃ compactPoints k f := by
  have hi : Spec.map (CommRingCat.ofHom (RingHom.id k)) = 𝟙 _ := Spec.map_id _
  simpa only [relativeCompactPoints,compactPoints,aeval_def,Algebra.algebraMap_self,eval₂_id,hi]
    using relativeCompactPointsEquiv k k f pos prime

include pos prime in
theorem compactPoints_card [Finite k] : Nat.card (compactPoints k f) = Nat.card (ASPoints (fun x : k => f.eval x)) + 1 := by
  classical
  letI : Fintype k := Fintype.ofFinite _
  rw [← Nat.card_congr (compactPointsEquiv k f pos prime), Nat.card_eq_fintype_card,
    Nat.card_eq_fintype_card, Fintype.card_option]

/-- The difference of the two projective point counts is exactly the
sum of the two Fourier sums, for every rational parameter over every
finite field of characteristic three. -/
theorem projective_point_difference [Fintype k] [DecidableEq k]
    [Algebra (ZMod 3) k] (n : ℕ) (φ : AddChar (ZMod 3) ℂ) (hp : φ ≠ 0) (t : k) :
    (Nat.card (compactPoints k ((prymPhase n t).comp (X^2))) : ℂ) -
      Nat.card (compactPoints k (prymPhase n t)) =
      katzSum n (lifted φ) t + katzSum n (lifted (-φ)) t := by
  have d := D_mod_three n
  have pos : 0 < (prymPhase n t).natDegree := by rw [prymPhase_degree]; omega
  have prime : ¬3 ∣ (prymPhase n t).natDegree := by rw [prymPhase_degree, Nat.dvd_iff_mod_eq_zero]; omega
  have pos' : 0 < ((prymPhase n t).comp (X^2)).natDegree := by rw [natDegree_comp, natDegree_X_pow]; omega
  have prime' : ¬3 ∣ ((prymPhase n t).comp (X^2)).natDegree := by
    rw [natDegree_comp, natDegree_X_pow, prymPhase_degree, Nat.dvd_iff_mod_eq_zero]; omega
  rw [compactPoints_card k _ pos' prime', compactPoints_card k _ pos prime]
  simp only [Polynomial.eval_comp, eval_pow, prymPhase, eval_add, eval_mul, eval_C, eval_X, Nat.cast_add, Nat.cast_one,
    add_sub_add_right_eq_sub, Nat.card_eq_fintype_card]
  exact prym_affine_point_difference n φ hp t

end Ree.DefiningField.PrymModel
