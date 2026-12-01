/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import Ladic.KummerRootAlgebraEtale
public import Mathlib.RingTheory.RootsOfUnity.Basic

@[expose] public noncomputable section
namespace Ladic
variable {R S : Type*} [CommRing R] [CommRing S] [Algebra R S]

/-- The universal nth root of one represents roots of unity over every
R-algebra, including disconnected and nonreduced algebras. -/
def kummerRootHomEquivRootsOfUnity (n : ℕ) (hn : 0 < n) :
    (KummerRootAlgebra n (1 : Rˣ) →ₐ[R] S) ≃ rootsOfUnity n S where
  toFun f := ⟨Units.map f.toRingHom (kummerRootUnit n hn (1 : Rˣ)), by
    rw [mem_rootsOfUnity, ← map_pow, kummerRootUnit_pow]
    simp⟩
  invFun a := kummerRootLift n (1 : Rˣ) (a.val : S)
    (by
      have h := congrArg (fun z : Sˣ => (z : S)) ((mem_rootsOfUnity n a.val).mp a.property)
      simpa using h)
  left_inv f := by
    apply kummerRootAlgebra_hom_ext
    rw [kummerRootLift_generator]
    rfl
  right_inv a := by
    apply Subtype.ext
    apply Units.ext
    exact kummerRootLift_generator n (1 : Rˣ) (a.val : S) (by
      have h := congrArg (fun z : Sˣ => (z : S)) ((mem_rootsOfUnity n a.val).mp a.property)
      simpa using h)

/-- The representing equivalence evaluates at the distinguished root. -/
theorem kummerRootHomEquivRootsOfUnity_apply_val
    (n : ℕ) (hn : 0 < n) (f : KummerRootAlgebra n (1 : Rˣ) →ₐ[R] S) :
    ((kummerRootHomEquivRootsOfUnity n hn f).val : S) =
      f (kummerRootGenerator n (1 : Rˣ)) := rfl

/-- Naturality, expressed on units, without imposing a domain hypothesis
on either section ring. -/
theorem kummerRootHomEquivRootsOfUnity_naturality
    {T : Type*} [CommRing T] [Algebra R T]
    (n : ℕ) (hn : 0 < n) (f : KummerRootAlgebra n (1 : Rˣ) →ₐ[R] S)
    (g : S →ₐ[R] T) :
    (kummerRootHomEquivRootsOfUnity n hn (g.comp f)).val =
      Units.map g.toRingHom (kummerRootHomEquivRootsOfUnity n hn f).val := by
  apply Units.ext
  rfl

end Ladic
