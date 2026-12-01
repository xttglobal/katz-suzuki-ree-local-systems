/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import ReePrymWeilGeometry
import Ree.RationalBaseClosedChart

/-! The affine Artin–Schreier equation omits exactly one rational
section on its proper normalization, as a statement about the entire
underlying topological space. -/
noncomputable section
namespace Ree.DefiningField.PrymModel
open AlgebraicGeometry CategoryTheory Polynomial Ladic InfinityChart RationalChartOverlap
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 850000
variable (k : Type) [Field k] [CharP k 3]
private def coordinateOrigin : PrimeSpectrum k[X] :=
  ⟨Ideal.span {X}, (PrincipalIdealRing.isMaximal_of_irreducible (irreducible_X (R := k))).isPrime⟩

private theorem infinityPoint_coordinates : infinityPoint k = RationalBase.infinity (coordinateOrigin k) := by
  unfold infinityPoint inverseChart
  apply congrArg (fun y => RationalBase.infinity (K := k) y)
  apply PrimeSpectrum.ext
  apply Ideal.ext
  intro a
  change RationalInversion.polynomialEquiv k a ∈ Ideal.span {inverseCoordinate k} ↔ a ∈ Ideal.span {X}
  rw [Ideal.mem_span_singleton, Ideal.mem_span_singleton]
  exact ⟨fun h => by simpa [inverseCoordinate] using (RationalInversion.polynomialEquiv k).symm.toRingHom.map_dvd h,
    fun h => (RationalInversion.polynomialEquiv k).toRingHom.map_dvd h⟩

private theorem base_affine_range (x : RationalBase.base (K := k)) :
    x ∈ Set.range (RationalBase.affine (K := k)) ↔ x ≠ infinityPoint k := by
  classical
  have localChart (b : PrimeSpectrum k[X]) :
      RationalBase.infinity b ∈ Set.range (RationalBase.affine (K := k)) ↔ b ≠ coordinateOrigin k := by
    rw [RationalBase.infinity_mem_affine_iff]
    change b ∉ Set.range (PrimeSpectrum.comap (Ideal.Quotient.mk (Ideal.span ({X} : Set k[X])))) ↔ _
    rw [_root_.range_comap_of_surjective _ _ Ideal.Quotient.mk_surjective, Ideal.mk_ker]
    apply not_congr
    change Ideal.span {X} ≤ b.asIdeal ↔ b = _
    constructor
    · intro h
      exact PrimeSpectrum.ext ((PrincipalIdealRing.isMaximal_of_irreducible
        (irreducible_X (R := k))).eq_of_le b.isPrime.ne_top h).symm
    · rintro rfl
      exact le_rfl
  have hInf : infinityPoint k ∉ Set.range (RationalBase.affine (K := k)) := by
    rw [infinityPoint_coordinates,localChart]
    exact fun h => h rfl
  constructor
  · intro h hx
    exact hInf (hx ▸ h)
  · intro h
    rcases RationalBase.covered x with h₁ | ⟨b,rfl⟩
    · exact h₁
    · apply (localChart b).mpr
      rintro rfl
      exact h (infinityPoint_coordinates k).symm

private theorem inverse_section_over :
    (Spec.map (CommRingCat.ofHom (inverseOrigin k)) ≫ inverseChart k) ≫ RationalBase.structureMap = 𝟙 _ := by
  unfold inverseChart
  simp only [Category.assoc,RationalBase.infinity_structure]
  change Spec.map (CommRingCat.ofHom (inverseOrigin k)) ≫
    Spec.map (CommRingCat.ofHom (RationalInversion.polynomialEquiv k).toRingHom) ≫
    Spec.map (CommRingCat.ofHom (C : k →+* k[X])) = _
  rw [← Spec.map_comp,← Spec.map_comp,← Spec.map_id]
  apply congrArg Spec.map
  apply CommRingCat.hom_ext
  ext a
  change (inverseOrigin k) (RationalInversion.polynomialEquiv k (C a)) = a
  simp [inverseOrigin]

private theorem inverse_section_image (x : Spec (.of k)) :
    (Spec.map (CommRingCat.ofHom (inverseOrigin k)) ≫ inverseChart k) x = infinityPoint k := by
  apply congrArg (fun a => inverseChart k a)
  apply PrimeSpectrum.ext
  apply Ideal.ext
  intro a
  change inverseOrigin k a ∈ x.asIdeal ↔ a ∈ Ideal.span {inverseCoordinate k}
  have fieldIdeal : x.asIdeal = ⊥ := (Ideal.eq_bot_or_top _).resolve_right x.isPrime.ne_top
  rw [fieldIdeal,Ideal.mem_bot,Ideal.mem_span_singleton]
  let e := RationalInversion.polynomialEquiv k
  obtain ⟨b,rfl⟩ := e.surjective a
  change ((e.symm (e b)).eval 0 = 0) ↔ e X ∣ e b
  rw [e.symm_apply_apply, ← coeff_zero_eq_eval_zero, ← X_dvd_iff]
  exact ⟨e.toRingHom.map_dvd,fun h => by simpa using e.symm.toRingHom.map_dvd h⟩

variable {k} (f : k[X]) (pos : 0 < f.natDegree) (prime : ¬3∣f.natDegree)

theorem cubic_affine_dense : DenseRange (affineCubicChart f pos prime) := by
  let F := prymCubicField f
  let a := Spec.map (CommRingCat.ofHom (primeASBaseChangeHom 3 (B := RatFunc k) f).toRingHom)
  haveI : IsDominant (a ≫ affineCubicChart f pos prime) := by
    rw [show a ≫ _ = _ from affineCubicChart_generic f pos prime]
    infer_instance
  exact (IsDominant.of_comp a (affineCubicChart f pos prime)).denseRange

theorem cubic_affine_over_constants : affineCubicChart f pos prime ≫ cubicStructure f =
    Spec.map (CommRingCat.ofHom (algebraMap k (PrimeASAlgebra 3 f))) := by
  rw [cubicStructure,← Category.assoc,affineCubicChart_over,Category.assoc,RationalBase.affine_structure]
  change Spec.map _ ≫ Spec.map (CommRingCat.ofHom (C : k →+* k[X])) = _
  rw [← Spec.map_comp]
  exact congrArg (fun m : k →+* PrimeASAlgebra 3 f => Spec.map (CommRingCat.ofHom m))
    (IsScalarTower.algebraMap_eq k k[X] (PrimeASAlgebra 3 f)).symm

theorem cubic_affine_boundary :
    ∃ z : Spec (.of k) ⟶ compactCurve k (prymCubicField f), z ≫ cubicStructure f = 𝟙 _ ∧
      Set.range z = (Set.range (affineCubicChart f pos prime))ᶜ := by
  let C := compactCurve k (prymCubicField f)
  let p := cover k (prymCubicField f)
  obtain ⟨z,hz,_⟩ := projectiveInfinity_uniqueRational k f pos prime
  have atInfinity (a : Spec (.of k)) : p (z a) = infinityPoint k :=
    (congrArg (fun g : Spec (.of k) ⟶ RationalBase.base (K := k) => g a) hz).trans
      (inverse_section_image k a)
  refine ⟨z,?_,?_⟩
  · change z ≫ p ≫ RationalBase.structureMap = _
    rw [← Category.assoc,show z ≫ p = _ from hz,inverse_section_over]
  ext x
  change x ∈ Set.range z ↔ ¬ ∃ b, affineCubicChart f pos prime b = x
  rw [affineCubicChart_range]
  change x ∈ Set.range z ↔ ¬ p x ∈ Set.range (RationalBase.affine (K := k))
  rw [base_affine_range,not_not]
  constructor
  · rintro ⟨a,rfl⟩
    exact atInfinity a
  · intro hx
    let a : Spec (.of k) := IsLocalRing.closedPoint k
    exact ⟨a,(projectiveInfinity_unique k f pos prime).unique (atInfinity a) hx⟩

end Ree.DefiningField.PrymModel
