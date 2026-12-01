/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import Ladic.NeighborhoodAbsoluteTarget

@[expose] public section
universe u
namespace Ladic
set_option backward.isDefEq.respectTransparency false

/-- For a target with generalized inverses, the maximal ideals of its
neighborhood ring are exactly the primes containing the evaluation kernel. -/
theorem etaleNeighborhoodEvaluation_isMaximal_iff (R S : Type u)
    [CommRing R] [CommRing S] [Algebra R S]
    (hS : ∀ a : S, ∃ b : S, a * a * b = a)
    (P : Ideal (etaleNeighborhoodColimit R S)) [P.IsPrime] :
    P.IsMaximal ↔ RingHom.ker (etaleNeighborhoodEvaluation R S).hom.toRingHom ≤ P := by
  constructor
  · intro hP
    exact (etaleNeighborhoodEvaluation_kernel_le_jacobson R S).trans
      (sInf_le (show (⊥ : Ideal (etaleNeighborhoodColimit R S)) ≤ P ∧ P.IsMaximal
        from ⟨bot_le, hP⟩))
  · intro hP
    let H := etaleNeighborhoodColimit R S
    let I := RingHom.ker (etaleNeighborhoodEvaluation R S).hom.toRingHom
    let q := Ideal.Quotient.mk I
    haveI : Ring.KrullDimLE 0 (H ⧸ I) := krullDimLE_zero_of_pure_ideals _
      (etaleNeighborhoodEvaluation_quotient_pure R S hS)
    have hk : RingHom.ker q ≤ P := by simpa only [q, Ideal.mk_ker] using hP
    haveI : (P.map q).IsPrime := Ideal.map_isPrime_of_surjective
      Ideal.Quotient.mk_surjective hk
    haveI : (P.map q).IsMaximal := inferInstance
    have hm := Ideal.comap_isMaximal_of_surjective q Ideal.Quotient.mk_surjective
      (K := P.map q)
    have he : (P.map q).comap q = P :=
      (Ideal.comap_map_of_surjective q Ideal.Quotient.mk_surjective P).trans
        (sup_eq_left.mpr hk)
    exact he ▸ hm

/-- A commuting square of neighborhood evaluations preserves maximal
ideals when the source target has generalized inverses. This is the
closed-point condition needed for compatible w-local covers. -/
theorem etaleNeighborhood_map_maximal_of_evaluation_square (R S B T : Type u)
    [CommRing R] [CommRing S] [CommRing B] [CommRing T]
    [Algebra R S] [Algebra B T]
    (hS : ∀ a : S, ∃ b : S, a * a * b = a)
    (f : S →+* T)
    (g : etaleNeighborhoodColimit R S →+* etaleNeighborhoodColimit B T)
    (h : (etaleNeighborhoodEvaluation B T).hom.toRingHom.comp g =
      f.comp (etaleNeighborhoodEvaluation R S).hom.toRingHom)
    (m : Ideal (etaleNeighborhoodColimit B T)) [m.IsMaximal] :
    (m.comap g).IsMaximal := by
  apply (etaleNeighborhoodEvaluation_isMaximal_iff R S hS (m.comap g)).mpr
  intro x hx
  change g x ∈ m
  apply (etaleNeighborhoodEvaluation_kernel_le_jacobson B T).trans
    (sInf_le (show (⊥ : Ideal (etaleNeighborhoodColimit B T)) ≤ m ∧ m.IsMaximal
      from ⟨bot_le, inferInstance⟩))
  change (etaleNeighborhoodEvaluation B T).hom (g x) = 0
  change (etaleNeighborhoodEvaluation R S).hom x = 0 at hx
  have he := DFunLike.congr_fun h x
  change (etaleNeighborhoodEvaluation B T).hom (g x) =
    f ((etaleNeighborhoodEvaluation R S).hom x) at he
  rw [he, hx, map_zero]

end Ladic
