/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import Ladic.IndEtaleLocalization
public import Ladic.HenselianNeighborhoodPair

@[expose] public section
open Polynomial
universe u
namespace Ladic
set_option backward.isDefEq.respectTransparency false

/-- Standard étale extensions of ind-étale algebras remain ind-étale over the
original base. Simple-root lifting constructs the presentation. -/
theorem indEtale_isStandardEtale (R B A : Type u) [CommRing R] [CommRing B]
    [CommRing A] [Algebra R B] [Algebra R A] [Algebra B A] [IsScalarTower R B A]
    [Algebra.IsStandardEtale B A] (hB : IsIndEtale R B) : IsIndEtale R A := by
  let U := etaleNeighborhoodColimit R A
  let ev := (etaleNeighborhoodEvaluation R A).hom
  obtain ⟨g, hg⟩ := (indEtaleNeighborhoodEvaluation_algHom_bijective R A B hB).surjective
    (IsScalarTower.toAlgHom R B A)
  letI : Algebra B U := g.toRingHom.toAlgebra
  haveI : IsScalarTower R B U := .of_algebraMap_eq (fun r => (g.commutes r).symm)
  let evB : U →ₐ[B] A :=
    { ev.toRingHom with commutes' := fun b => DFunLike.congr_fun hg b }
  have hcomp : ev.toRingHom.comp g.toRingHom = algebraMap B A := by
    ext b
    exact DFunLike.congr_fun hg b
  let P : StandardEtalePresentation B A := Classical.ofNonempty
  let q := P.f.map g.toRingHom
  have hroot : q.eval₂ ev.toRingHom P.x = 0 := by
    rw [eval₂_map, hcomp]
    exact P.hasMap.1
  have hder : IsUnit (q.derivative.eval₂ ev.toRingHom P.x) := by
    change IsUnit ((P.f.map g.toRingHom).derivative.eval₂ ev.toRingHom P.x)
    rw [derivative_map, eval₂_map, hcomp]
    exact P.hasMap.isUnit_derivative_f
  obtain ⟨y, hy, hey⟩ := etaleNeighborhood_simpleRoot_lift_ring R A q
    (P.monic_f.map g.toRingHom) P.x hroot hder
  have hP : P.P.HasMap y := by
    constructor
    · change P.f.eval₂ (algebraMap B U) y = 0
      exact (Polynomial.eval_map g.toRingHom y).symm.trans hy
    · apply IsUnit.of_map ev.toRingHom
      change IsUnit (evB (aeval y P.g))
      rw [← aeval_algHom_apply]
      change IsUnit (aeval (ev y) P.g)
      rw [hey]
      exact P.hasMap.2
  let k : A →ₐ[B] U := (P.P.lift y hP).comp P.equivRing.toAlgHom
  have hk : evB.comp k = AlgHom.id B A := by
    apply P.hom_ext
    change evB ((P.P.lift y hP) (P.equivRing P.x)) = P.x
    rw [P.equivRing_x, StandardEtalePair.lift_X]
    exact hey
  apply indEtale_of_evaluation_section R A (k.restrictScalars R)
  exact AlgHom.ext (fun a => DFunLike.congr_fun hk a)

end Ladic
