/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import Ladic.QuadraticKummerBaseChange
public import Ladic.QuadraticKummerDeck

@[expose] public section

/-! Tensor base change respects the integer-sign deck action. -/
namespace Ladic
variable {A B : Type*} [CommRing A] [CommRing B] [Algebra A B]

theorem quadraticKummerBaseChangeHom_deck (f : A) (c : ℤˣ) :
    (quadraticKummerBaseChangeHom (B := B) f).comp (quadraticKummerDeck f c) =
      ((quadraticKummerDeck (algebraMap A B f) c).restrictScalars A).comp
        (quadraticKummerBaseChangeHom (B := B) f) := by
  apply quadraticKummerAlgebra_hom_ext
  change quadraticKummerBaseChangeHom f (quadraticKummerDeck f c (quadraticKummerGenerator f)) =
    quadraticKummerDeck (algebraMap A B f) c (quadraticKummerBaseChangeHom f (quadraticKummerGenerator f))
  rw [quadraticKummerDeck_generator, map_mul, map_intCast,
    quadraticKummerBaseChangeHom_generator, quadraticKummerDeck_generator]
end Ladic
