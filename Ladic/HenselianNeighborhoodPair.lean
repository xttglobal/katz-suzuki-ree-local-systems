/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import Ladic.HenselizationMaps
public import Ladic.HenselizationLocal
public import Ladic.IndEtaleMonicStage
public import Ladic.HenselizationQuotient
public import Mathlib.RingTheory.Henselian
public import Mathlib.RingTheory.Etale.StandardEtale

@[expose] public section
open CategoryTheory Polynomial
universe u
namespace Ladic
set_option backward.isDefEq.respectTransparency false
variable (R S : Type u) [CommRing R] [CommRing S] [Algebra R S]

/-- Simple roots lift from any commutative target ring to its étale-neighborhood colimit. -/
theorem etaleNeighborhood_simpleRoot_lift_ring
    (p : (etaleNeighborhoodColimit R S)[X]) (hp : p.Monic) (b : S)
    (hb : p.eval₂ (etaleNeighborhoodEvaluation R S).hom.toRingHom b = 0)
    (hd : IsUnit (p.derivative.eval₂ (etaleNeighborhoodEvaluation R S).hom.toRingHom b)) :
    ∃ a : etaleNeighborhoodColimit R S, p.IsRoot a ∧
      (etaleNeighborhoodEvaluation R S).hom a = b := by
  obtain ⟨A, hA, f, q, hqm, hq⟩ := indEtale_monic_stage R
    (etaleNeighborhoodColimit R S) (etaleNeighborhoodColimit_isIndEtale R S) p hp
  haveI := hA
  let pA : A →ₐ[R] S := (etaleNeighborhoodEvaluation R S).hom.comp f
  letI : Algebra A S := pA.toRingHom.toAlgebra
  haveI : IsScalarTower R A S := .of_algebraMap_eq (fun r => (pA.commutes r).symm)
  let P : StandardEtalePair A :=
    { f := q, monic_f := hqm, g := q.derivative, cond := ⟨1, 0, 1, by simp⟩ }
  have hqb : q.eval₂ pA.toRingHom b = 0 := by
    change q.eval₂ ((etaleNeighborhoodEvaluation R S).hom.toRingHom.comp f.toRingHom) b = 0
    rw [← Polynomial.eval₂_map, hq]
    exact hb
  have hqd : IsUnit (q.derivative.eval₂ pA.toRingHom b) := by
    change IsUnit (q.derivative.eval₂
      ((etaleNeighborhoodEvaluation R S).hom.toRingHom.comp f.toRingHom) b)
    rw [← Polynomial.eval₂_map, ← Polynomial.derivative_map, hq]
    exact hd
  have hP : P.HasMap b := ⟨hqb, hqd⟩
  letI : Algebra R P.Ring := Algebra.compHom P.Ring (algebraMap R A)
  haveI : IsScalarTower R A P.Ring := .of_algebraMap_eq (fun _ => rfl)
  haveI : Algebra.Etale R P.Ring := Algebra.Etale.comp R A P.Ring
  let point : P.Ring →ₐ[R] S := (P.lift b hP).restrictScalars R
  obtain ⟨g, hg⟩ := (etaleNeighborhoodEvaluation_algHom_bijective R S P.Ring).surjective point
  dsimp only at hg
  have hgf : g.comp (IsScalarTower.toAlgHom R A P.Ring) = f := by
    apply (etaleNeighborhoodEvaluation_algHom_bijective R S A).injective
    dsimp only
    rw [← AlgHom.comp_assoc, hg]
    exact AlgHom.ext (fun a => (P.lift b hP).commutes a)
  have hgf' : g.toRingHom.comp (algebraMap A P.Ring) = f.toRingHom :=
    congrArg AlgHom.toRingHom hgf
  refine ⟨g P.X, ?_, ?_⟩
  · have hr : q.eval₂ (algebraMap A P.Ring) P.X = 0 := P.hasMap_X.1
    have ht := congrArg g.toRingHom hr
    rw [Polynomial.hom_eval₂, hgf', map_zero] at ht
    change p.eval (g P.X) = 0
    rw [← hq, Polynomial.eval_map]
    exact ht
  · have ht := DFunLike.congr_fun hg P.X
    simpa only [AlgHom.comp_apply, point, AlgHom.restrictScalars_apply,
      StandardEtalePair.lift_X] using ht

/-- The evaluation kernel is a Jacobson ideal because evaluation reflects units. -/
theorem etaleNeighborhoodEvaluation_kernel_le_jacobson :
    RingHom.ker (etaleNeighborhoodEvaluation R S).hom.toRingHom ≤ Ideal.jacobson ⊥ := by
  intro x hx
  change (etaleNeighborhoodEvaluation R S).hom.toRingHom x = 0 at hx
  apply Ideal.mem_jacobson_bot.mpr
  intro y
  apply IsUnit.of_map (etaleNeighborhoodEvaluation R S).hom.toRingHom
  simpa only [map_add, map_mul, hx, zero_mul, zero_add, map_one] using (isUnit_one : IsUnit (1 : S))

/-- The neighborhood colimit is henselian along its evaluation kernel for every target ring. -/
theorem etaleNeighborhoodColimit_henselianPair :
    HenselianRing (etaleNeighborhoodColimit R S)
      (RingHom.ker (etaleNeighborhoodEvaluation R S).hom.toRingHom) := by
  let ev := (etaleNeighborhoodEvaluation R S).hom.toRingHom
  let K := RingHom.ker ev
  refine ⟨etaleNeighborhoodEvaluation_kernel_le_jacobson R S, ?_⟩
  intro p hp a ha hd
  let q : (etaleNeighborhoodColimit R S) ⧸ K →+* S := Ideal.Quotient.lift K ev (fun _ h => h)
  have hr : p.eval₂ ev (ev a) = 0 := by
    rw [Polynomial.eval₂_at_apply]
    exact ha
  have hu : IsUnit (p.derivative.eval₂ ev (ev a)) := by
    rw [Polynomial.eval₂_at_apply]
    exact hd.map q
  obtain ⟨b, hb, hba⟩ := etaleNeighborhood_simpleRoot_lift_ring R S p hp (ev a) hr hu
  change ev b = ev a at hba
  refine ⟨b, hb, ?_⟩
  change ev (b - a) = 0
  rw [map_sub, hba, sub_self]

/-- For an ind-étale algebra over R/I, the neighborhood colimit is henselian along the extended ideal. -/
theorem etaleNeighborhoodColimit_henselian_extended_ideal (I : Ideal R)
    [Algebra (R ⧸ I) S] [IsScalarTower R (R ⧸ I) S] (hS : IsIndEtale (R ⧸ I) S) :
    HenselianRing (etaleNeighborhoodColimit R S)
      (I.map (algebraMap R (etaleNeighborhoodColimit R S))) := by
  rw [← etaleNeighborhoodEvaluation_kernel R I S hS]
  exact etaleNeighborhoodColimit_henselianPair R S

end Ladic
