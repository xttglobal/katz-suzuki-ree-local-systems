/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import ReeGaussianScalarExtension
import ReePairedScalarExtension

/-! Semilinear scalar extension for a pair of copies of a cubic
Artin–Schreier equation. -/
noncomputable section
namespace Ree.LaurentTower
open Ladic Polynomial
open scoped TensorProduct
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 300000

variable {R T : Type} [CommRing R] [CommRing T] [Algebra R T]
    [Nontrivial R] [Nontrivial T] [CharP R 3] [CharP T 3]

variable (f : R) (g : T) (hg : algebraMap R T f = g)
variable (r : R ≃+* R) (t : T ≃+* T) (hr : r f = f) (ht : t g = g)
variable (d : ZMod 3) (swap : Bool)
variable (hbase : ∀ x : R, t (algebraMap R T x) = algebraMap R T (r x))

local notation "a" => reeGaussianASAction f r hr d
local notation "b" => reeGaussianASAction g t ht d
local notation "e" => reePairedScalarExtension (gaussianScalarExtension f g hg)
local notation "U" => reeSemilinearTensorEquiv r t (reePairedAction a swap) hbase
  (reePairedAction_base r a swap (reeGaussianASAction_base f r hr d))

/-- Extend the paired cubic action with or without interchanging the
two roots, along the specified semilinear coefficient square. -/
theorem gaussianPairedScalarExtension_natural :
    (reePairedAction b swap).toRingHom.comp (e).toRingHom =
      (e).toRingHom.comp (U).toRingHom :=
  reePairedScalarExtension_natural_of_square r t a b swap hbase
    (reeGaussianASAction_base f r hr d) (gaussianScalarExtension f g hg)
    (gaussianScalarExtension_natural f g hg r t hr ht d hbase)

end Ree.LaurentTower
