/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import ReeSemilinearTensor
import ReeGaussianResidueActions

/-! Scalar extension commutes with the signed Artin–Schreier transitions
on the two normalized Gaussian sheets. -/

noncomputable section
namespace Ree.LaurentTower
open Ladic Polynomial
open scoped TensorProduct
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 280000
set_option synthInstance.maxHeartbeats 160000

variable {R T : Type} [CommRing R] [CommRing T] [Algebra R T]
    [Nontrivial R] [Nontrivial T] [CharP R 3] [CharP T 3]
local instance : Fact (Nat.Prime 3) := ⟨by decide⟩

variable (f : R) (g : T) (hg : algebraMap R T f = g)

/-- Extend scalars with the specified identification of the phase. -/
def gaussianScalarExtension :
    T ⊗[R] PrimeASAlgebra 3 f ≃ₐ[T] PrimeASAlgebra 3 g :=
  Eq.mp (congrArg (fun α : T => T ⊗[R] PrimeASAlgebra 3 f ≃ₐ[T] PrimeASAlgebra 3 α) hg)
    (primeASBaseChangeEquiv 3 f)

theorem gaussianScalarExtension_root :
    gaussianScalarExtension f g hg ((1 : T) ⊗ₜ[R] primeASGenerator 3 f) =
      primeASGenerator 3 g := by
  subst g
  exact primeASTensorForward_generator 3 f

private theorem gaussianEquiv_coefficient
    (S : T ⊗[R] PrimeASAlgebra 3 f ≃ₐ[T] PrimeASAlgebra 3 g) (x : R) :
    S ((1 : T) ⊗ₜ[R] algebraMap R (PrimeASAlgebra 3 f) x) =
      algebraMap T (PrimeASAlgebra 3 g) (algebraMap R T x) := by
  let i : PrimeASAlgebra 3 f →ₐ[R] T ⊗[R] PrimeASAlgebra 3 f := Algebra.TensorProduct.includeRight
  let j : T →ₐ[R] T ⊗[R] PrimeASAlgebra 3 f := Algebra.TensorProduct.includeLeft
  have h : i (algebraMap R (PrimeASAlgebra 3 f) x) = j (algebraMap R T x) :=
    (i.commutes x).trans (j.commutes x).symm
  exact (congrArg S h).trans (S.commutes (algebraMap R T x))

variable (r : R ≃+* R) (t : T ≃+* T) (hr : r f = f) (ht : t g = g)
variable (d : ZMod 3)
variable (hbase : ∀ x : R, t (algebraMap R T x) = algebraMap R T (r x))
local notation "a" => reeGaussianASAction f r hr d
local notation "aT" => reeGaussianASAction g t ht d

/-- The chosen Gaussian scalar extension preserves both the semilinear
coefficient action and the cubic deck translation. -/
private theorem gaussianEquiv_natural
    (S : T ⊗[R] PrimeASAlgebra 3 f ≃ₐ[T] PrimeASAlgebra 3 g)
    (root : S ((1 : T) ⊗ₜ[R] primeASGenerator 3 f) = primeASGenerator 3 g) :
    (aT).toRingHom.comp (S).toRingHom =
      (S).toRingHom.comp (reeSemilinearTensorEquiv r t a hbase
        (reeGaussianASAction_base f r hr d)).toRingHom := by
  let U := reeSemilinearTensorEquiv r t a hbase (reeGaussianASAction_base f r hr d)
  have ut (x : T) (y : PrimeASAlgebra 3 f) :
      U (x ⊗ₜ[R] y) = t x ⊗ₜ[R] a y :=
    reeSemilinearTensorEquiv_tmul r t a hbase (reeGaussianASAction_base f r hr d) x y
  have fst (x : T) : S (x ⊗ₜ[R] (1 : PrimeASAlgebra 3 f)) =
      algebraMap T (PrimeASAlgebra 3 g) x := (S).commutes x
  have prop (x : T) :
      aT (algebraMap T (PrimeASAlgebra 3 g) x) = algebraMap T (PrimeASAlgebra 3 g) (t x) :=
    reeGaussianASAction_base g t ht d x
  apply Algebra.TensorProduct.ringHom_ext
  · apply RingHom.ext
    intro x
    change aT (S (x ⊗ₜ[R] (1 : PrimeASAlgebra 3 f))) = S (U (x ⊗ₜ[R] 1))
    rw [fst, prop, ut, map_one, fst]
  · apply AdjoinRoot.ringHom_ext
    · apply RingHom.ext
      intro x
      let af := algebraMap R (PrimeASAlgebra 3 f)
      change aT (S ((1 : T) ⊗ₜ[R] af x)) = S (U ((1 : T) ⊗ₜ[R] af x))
      have hx : a (af x) = af (r x) := reeGaussianASAction_base f r hr d x
      rw [ut, t.map_one, hx, gaussianEquiv_coefficient, prop, hbase,
        gaussianEquiv_coefficient]
    · let p := primeASGenerator 3 f
      let q := primeASGenerator 3 g
      let df := primeASConstant 3 (A := R) d
      let dg := primeASConstant 3 (A := T) d
      change aT (S ((1 : T) ⊗ₜ[R] p)) = S (U ((1 : T) ⊗ₜ[R] p))
      have sf : S ((1 : T) ⊗ₜ[R] p) = q := root
      have ap : a p = p + algebraMap R (PrimeASAlgebra 3 f) df :=
        reeGaussianASAction_root f r hr d
      have aq : aT q = q + algebraMap T (PrimeASAlgebra 3 g) dg :=
        reeGaussianASAction_root g t ht d
      have dc : algebraMap R T df = dg := by
        dsimp only [df, dg]
        rw [← ZMod.natCast_zmod_val d]
        simp only [map_natCast]
      rw [sf, aq, ut, t.map_one, ap, TensorProduct.tmul_add, map_add, sf,
        gaussianEquiv_coefficient, dc]

theorem gaussianScalarExtension_natural :
    (aT).toRingHom.comp (gaussianScalarExtension f g hg).toRingHom =
      (gaussianScalarExtension f g hg).toRingHom.comp (reeSemilinearTensorEquiv r t a hbase
        (reeGaussianASAction_base f r hr d)).toRingHom :=
  gaussianEquiv_natural f g r t hr ht d hbase (gaussianScalarExtension f g hg)
    (gaussianScalarExtension_root f g hg)

end Ree.LaurentTower
