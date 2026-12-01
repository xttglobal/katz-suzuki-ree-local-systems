/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import Ree.OriginalLocalFourierQuadraticLaurentReflection
public import Ree.OriginalLocalFourierLaurentCubicReflection

/-! The original finite cover structure W=x²/s is retained as explicit
ring homomorphisms before any coefficient or Scheme typeclass expansion.
The proper overlap and source Artin–Schreier quotient maps and
reflection squares are constructed. -/

@[expose] public noncomputable section
namespace Ree.InfinityChart
open Polynomial Ladic
open scoped LaurentPolynomial
variable {K : Type} [Field K] [CharP K 3]
set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true

def originalFourierLaurentCubicSourceQuotientRingHom (n : ℕ) (s : Kˣ) :
    LaurentPolynomial K →+*
      PrimeASAlgebra 3 (Polynomial.toLaurent (quadraticLocalCubicPhase n (s : K))) :=
  (algebraMap (LaurentPolynomial K) _).comp (originalLocalFourierQuadraticLaurentMap s)

def originalFourierProperOverlapQuotientRingHom (n : ℕ) (s : Kˣ) :
    LaurentPolynomial K →+* OverlapAlgebra n (s : K) :=
  (algebraMap (LaurentPolynomial K) _).comp
    ((LaurentPolynomial.invert (R := K)).toRingHom.comp
      (originalLocalFourierQuadraticLaurentMap s))

theorem originalFourierLaurentCubicSourceQuotientRingHom_reflection (n : ℕ) (s : Kˣ) :
    (originalFourierLaurentCubicReflection n (s : K)).comp
        (originalFourierLaurentCubicSourceQuotientRingHom n s) =
      originalFourierLaurentCubicSourceQuotientRingHom n s := by
  apply RingHom.ext
  intro p
  change originalFourierLaurentCubicReflection n (s : K)
      (algebraMap (LaurentPolynomial K) _ (originalLocalFourierQuadraticLaurentMap s p)) =
    algebraMap (LaurentPolynomial K) _ (originalLocalFourierQuadraticLaurentMap s p)
  exact (originalFourierLaurentCubicReflection_base n (s : K) _).trans
    (congrArg (algebraMap (LaurentPolynomial K) _)
      (RingHom.congr_fun (originalLocalFourierQuadraticLaurentMap_sign s) p))

theorem originalFourierProperOverlapQuotientRingHom_comparison (n : ℕ) (s : Kˣ) :
    (originalFourierLaurentCubicOpenAlgebraEquiv n (s : K)).toRingHom.comp
        (originalFourierLaurentCubicSourceQuotientRingHom n s) =
      originalFourierProperOverlapQuotientRingHom n s := by
  apply RingHom.ext
  intro p
  exact originalFourierLaurentCubicOpenAlgebraEquiv_base n (s : K)
    (originalLocalFourierQuadraticLaurentMap s p)

theorem originalFourierProperOverlapQuotientRingHom_reflection (n : ℕ) (s : Kˣ) :
    (overlapReflection n (s : K) s.ne_zero).toRingHom.comp
        (originalFourierProperOverlapQuotientRingHom n s) =
      originalFourierProperOverlapQuotientRingHom n s := by
  let e := (originalFourierLaurentCubicOpenAlgebraEquiv n (s : K)).toRingHom
  let a := originalFourierLaurentCubicReflection n (s : K)
  let b := (overlapReflection n (s : K) s.ne_zero).toRingHom
  let q := originalFourierLaurentCubicSourceQuotientRingHom n s
  let r := originalFourierProperOverlapQuotientRingHom n s
  have he : e.comp q = r := originalFourierProperOverlapQuotientRingHom_comparison n s
  have hc : e.comp a = b.comp e :=
    originalFourierLaurentCubicOpenAlgebraEquiv_reflection n (s : K) s.ne_zero
  have ha : a.comp q = q := originalFourierLaurentCubicSourceQuotientRingHom_reflection n s
  change b.comp r = r
  calc
    b.comp r = b.comp (e.comp q) := congrArg b.comp he.symm
    _ = (b.comp e).comp q := (RingHom.comp_assoc _ _ _).symm
    _ = (e.comp a).comp q := congrArg (fun f => f.comp q) hc.symm
    _ = e.comp (a.comp q) := RingHom.comp_assoc _ _ _
    _ = r := (congrArg e.comp ha).trans he

end Ree.InfinityChart
