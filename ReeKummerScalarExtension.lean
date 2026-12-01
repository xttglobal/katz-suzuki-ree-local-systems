/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import ReeOriginPureAction

/-! Scalar extension of the monic Kummer equation commutes with the
coefficient action and the two choices of sign. -/

noncomputable section
namespace Ree.LaurentTower
open Ladic Polynomial
open scoped TensorProduct
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1200000

variable {R T : Type} [CommRing R] [CommRing T] [Algebra R T]
variable (f : R) (g : T) (hg : algebraMap R T f = g)

/-- The scalar extension of the given Kummer equation. -/
def kummerScalarExtension :
    T ⊗[R] QuadraticKummerAlgebra f ≃ₐ[T] QuadraticKummerAlgebra g :=
  Eq.mp (congrArg (fun α : T => T ⊗[R] QuadraticKummerAlgebra f ≃ₐ[T] QuadraticKummerAlgebra α) hg)
    (quadraticKummerBaseChangeEquiv f)

theorem kummerScalarExtension_root :
    kummerScalarExtension f g hg ((1 : T) ⊗ₜ[R] quadraticKummerGenerator f) =
      quadraticKummerGenerator g := by
  subst g
  exact quadraticKummerTensorForward_generator f

private theorem kummerEquiv_coefficient
    (S : T ⊗[R] QuadraticKummerAlgebra f ≃ₐ[T] QuadraticKummerAlgebra g) (x : R) :
    S ((1 : T) ⊗ₜ[R] algebraMap R (QuadraticKummerAlgebra f) x) =
      algebraMap T (QuadraticKummerAlgebra g) (algebraMap R T x) := by
  let i : QuadraticKummerAlgebra f →ₐ[R] T ⊗[R] QuadraticKummerAlgebra f :=
    Algebra.TensorProduct.includeRight
  let j : T →ₐ[R] T ⊗[R] QuadraticKummerAlgebra f := Algebra.TensorProduct.includeLeft
  have h : i (algebraMap R (QuadraticKummerAlgebra f) x) = j (algebraMap R T x) :=
    (i.commutes x).trans (j.commutes x).symm
  exact (congrArg S h).trans (S.commutes (algebraMap R T x))

variable (r : R ≃+* R) (t : T ≃+* T) (hr : r f = f) (ht : t g = g)
variable (sign : Bool)
variable (hbase : ∀ x : R, t (algebraMap R T x) = algebraMap R T (r x))
local notation "a" => reeGaussianKummerAction f r hr sign
local notation "aT" => reeGaussianKummerAction g t ht sign

private theorem kummerEquiv_natural
    (S : T ⊗[R] QuadraticKummerAlgebra f ≃ₐ[T] QuadraticKummerAlgebra g)
    (root : S ((1 : T) ⊗ₜ[R] quadraticKummerGenerator f) = quadraticKummerGenerator g) :
    (aT).toRingHom.comp S.toRingHom =
      S.toRingHom.comp (reeSemilinearTensorEquiv r t a hbase
        (reeGaussianKummerAction_base f r hr sign)).toRingHom := by
  let U := reeSemilinearTensorEquiv r t a hbase (reeGaussianKummerAction_base f r hr sign)
  have ut (x : T) (y : QuadraticKummerAlgebra f) :
      U (x ⊗ₜ[R] y) = t x ⊗ₜ[R] a y :=
    reeSemilinearTensorEquiv_tmul r t a hbase (reeGaussianKummerAction_base f r hr sign) x y
  have fst (x : T) : S (x ⊗ₜ[R] (1 : QuadraticKummerAlgebra f)) =
      algebraMap T (QuadraticKummerAlgebra g) x := S.commutes x
  have prop (x : T) :
      aT (algebraMap T (QuadraticKummerAlgebra g) x) =
        algebraMap T (QuadraticKummerAlgebra g) (t x) :=
    reeGaussianKummerAction_base g t ht sign x
  apply Algebra.TensorProduct.ringHom_ext
  · apply RingHom.ext
    intro x
    change aT (S (x ⊗ₜ[R] (1 : QuadraticKummerAlgebra f))) = S (U (x ⊗ₜ[R] 1))
    rw [fst, prop, ut, map_one, fst]
  · apply AdjoinRoot.ringHom_ext
    · apply RingHom.ext
      intro x
      let af := algebraMap R (QuadraticKummerAlgebra f)
      change aT (S ((1 : T) ⊗ₜ[R] af x)) = S (U ((1 : T) ⊗ₜ[R] af x))
      have hx : a (af x) = af (r x) := reeGaussianKummerAction_base f r hr sign x
      rw [ut, t.map_one, hx, kummerEquiv_coefficient, prop, hbase, kummerEquiv_coefficient]
    · let p := quadraticKummerGenerator f
      let q := quadraticKummerGenerator g
      change aT (S ((1 : T) ⊗ₜ[R] p)) = S (U ((1 : T) ⊗ₜ[R] p))
      have sf : S ((1 : T) ⊗ₜ[R] p) = q := root
      have ap : a p = if sign then -p else p := reeGaussianKummerAction_root f r hr sign
      have aq : aT q = if sign then -q else q := reeGaussianKummerAction_root g t ht sign
      rw [sf, aq, ut, t.map_one, ap]
      cases sign
      · exact sf.symm
      · simpa only [↓reduceIte, TensorProduct.tmul_neg, map_neg, sf]

/-- The chosen base change is compatible with the sign transition. -/
theorem kummerScalarExtension_natural :
    (aT).toRingHom.comp (kummerScalarExtension f g hg).toRingHom =
      (kummerScalarExtension f g hg).toRingHom.comp (reeSemilinearTensorEquiv r t a hbase
        (reeGaussianKummerAction_base f r hr sign)).toRingHom :=
  kummerEquiv_natural f g r t hr ht sign hbase (kummerScalarExtension f g hg)
    (kummerScalarExtension_root f g hg)

end Ree.LaurentTower
