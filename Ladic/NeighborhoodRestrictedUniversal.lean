/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import Ladic.IndEtaleEvaluationSection

@[expose] public section
open scoped TensorProduct
universe u
namespace Ladic
set_option backward.isDefEq.respectTransparency false

/-- The neighborhood universal property after restricting scalars: an
ind-étale R-algebra tests A-neighborhood evaluation uniquely, by base
change to A and the tensor-product adjunction. -/
theorem etaleNeighborhoodEvaluation_restrictScalars_bijective
    (R A T B : Type u) [CommRing R] [CommRing A] [CommRing T] [CommRing B]
    [Algebra R A] [Algebra R T] [Algebra A T] [IsScalarTower R A T]
    [Algebra R B] [Algebra R (etaleNeighborhoodColimit A T)]
    [IsScalarTower R A (etaleNeighborhoodColimit A T)] (hB : IsIndEtale R B) :
    Function.Bijective (fun g : B →ₐ[R] etaleNeighborhoodColimit A T =>
      ((etaleNeighborhoodEvaluation A T).hom.restrictScalars R).comp g) := by
  let H := etaleNeighborhoodColimit A T
  let ev := (etaleNeighborhoodEvaluation A T).hom
  let eH := Algebra.TensorProduct.liftEquivRight R A B H
  let eT := Algebra.TensorProduct.liftEquivRight R A B T
  let k : ((A ⊗[R] B) →ₐ[A] H) → ((A ⊗[R] B) →ₐ[A] T) := fun g => ev.comp g
  have hk : Function.Bijective k :=
    indEtaleNeighborhoodEvaluation_algHom_bijective A T (A ⊗[R] B)
      (indEtale_baseChange R B A hB)
  have he : (fun g : B →ₐ[R] H => (ev.restrictScalars R).comp g) =
      eT.symm ∘ k ∘ eH := by
    funext g
    apply AlgHom.ext
    intro b
    change ev (g b) = ev ((Algebra.TensorProduct.lift (Algebra.ofId A H) g
      (fun _ _ => Commute.all _ _)) (1 ⊗ₜ[R] b))
    rw [Algebra.TensorProduct.lift_tmul, map_one, one_mul]
  change Function.Bijective (fun g : B →ₐ[R] H => (ev.restrictScalars R).comp g)
  rw [he]
  exact eT.symm.bijective.comp (hk.comp eH.bijective)

end Ladic
