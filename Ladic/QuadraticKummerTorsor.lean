/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import Ladic.QuadraticKummerSolution
public import Ladic.QuadraticKummerBaseChange

@[expose] public section

/-! # The quadratic Kummer algebra torsor comparison
Over the covering algebra its unit universal root splits the algebra into
the two sign translates. The tensor/deck formula is checked.
-/
namespace Ladic
open scoped TensorProduct
variable {A : Type*} [CommRing A] [Nontrivial A] [CharP A 3]

omit [Nontrivial A] [CharP A 3] in
theorem quadraticKummerBaseChangeEquiv_tmul_eval {B : Type*} [CommRing B] [Algebra A B]
    {I : Type*} (a : A) (e : QuadraticKummerAlgebra (algebraMap A B a) ≃ₐ[B] (I → B))
    (x : B) (y : QuadraticKummerAlgebra a) (c : I) :
    ((quadraticKummerBaseChangeEquiv a).trans e) (x ⊗ₜ[A] y) c =
      x * ((((Pi.evalAlgHom B (fun _ : I => B) c).comp e.toAlgHom).restrictScalars A).comp
        (quadraticKummerBaseChangeHom a)) y := by
  let ev : QuadraticKummerAlgebra (algebraMap A B a) →ₐ[B] B :=
    (Pi.evalAlgHom B (fun _ : I => B) c).comp e.toAlgHom
  change ev (quadraticKummerTensorForward a (x ⊗ₜ[A] y)) = _
  rw [quadraticKummerTensorForward, AlgHom.liftEquiv_tmul, map_smul]
  rfl

noncomputable def quadraticKummerTorsorComponent (a : Aˣ) (u : ℤˣ) :
    QuadraticKummerAlgebra (a : A) →ₐ[A] QuadraticKummerAlgebra (a : A) :=
  (((Pi.evalAlgHom (QuadraticKummerAlgebra (a : A))
    (fun _ : ℤˣ => QuadraticKummerAlgebra (a : A)) u).comp
      (quadraticKummerSolutionEquiv (algebraMap A (QuadraticKummerAlgebra (a : A)) (a : A))
        (quadraticKummerRootUnit a) (quadraticKummerGenerator_equation (a : A))).toAlgHom).restrictScalars A).comp
    (quadraticKummerBaseChangeHom (a : A))

theorem quadraticKummerTorsorComponent_eq_deck (a : Aˣ) (u : ℤˣ) :
    quadraticKummerTorsorComponent a u = quadraticKummerDeck (a : A) u := by
  apply quadraticKummerAlgebra_hom_ext
  change quadraticKummerSolutionEquiv (algebraMap A (QuadraticKummerAlgebra (a : A)) (a : A))
    (quadraticKummerRootUnit a) (quadraticKummerGenerator_equation (a : A))
      (quadraticKummerBaseChangeHom (a : A) (quadraticKummerGenerator (a : A))) u = _
  rw [quadraticKummerBaseChangeHom_generator, quadraticKummerSolutionEquiv_generator,
    quadraticKummerDeck_generator]
  exact mul_comm _ _

noncomputable def quadraticKummerTorsorEquiv (a : Aˣ) :
    QuadraticKummerAlgebra (a : A) ⊗[A] QuadraticKummerAlgebra (a : A) ≃ₐ[QuadraticKummerAlgebra (a : A)]
      (ℤˣ → QuadraticKummerAlgebra (a : A)) :=
  (quadraticKummerBaseChangeEquiv (a : A)).trans
    (quadraticKummerSolutionEquiv (algebraMap A (QuadraticKummerAlgebra (a : A)) (a : A))
      (quadraticKummerRootUnit a) (quadraticKummerGenerator_equation (a : A)))

theorem quadraticKummerTorsorEquiv_tmul (a : Aˣ) (x y : QuadraticKummerAlgebra (a : A)) (u : ℤˣ) :
    quadraticKummerTorsorEquiv a (x ⊗ₜ[A] y) u = x * quadraticKummerDeckAction (a : A) u y := by
  calc
    _ = x * quadraticKummerTorsorComponent a u y :=
      quadraticKummerBaseChangeEquiv_tmul_eval (a : A)
        (quadraticKummerSolutionEquiv (algebraMap A (QuadraticKummerAlgebra (a : A)) (a : A))
          (quadraticKummerRootUnit a) (quadraticKummerGenerator_equation (a : A))) x y u
    _ = _ := congrArg (fun f : QuadraticKummerAlgebra (a : A) →ₐ[A] QuadraticKummerAlgebra (a : A) => x * f y)
      (quadraticKummerTorsorComponent_eq_deck a u)
end Ladic
