/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import Ree.IntermediateFiberInertiaCosets
public import Ladic.CosetConjugateStabilizer

/-! At every closed base prime on this normalization chart, the
intermediate index is the full inertia orbit length of gH. No off-marked
or trivial upper-inertia assumption is used. -/

@[expose] public noncomputable section
set_option backward.defeqAttrib.useBackward true
namespace Ree.RationalEquationField
open scoped Pointwise

theorem reeNormalizationBorel_conjugate_inertia (n : ℕ)
    (p : Ideal (reeQuotientPolynomialRing n)) [p.IsMaximal]
    (P : Ideal (reeQuotientNormalization n)) [P.IsPrime] [P.LiesOver p]
    (g : ReeMatrixGroup n) :
    (g⁻¹ • P).inertia (BorelGroup n) =
      Ladic.cosetConjugateComap (matrixGroupBorel n) (P.inertia (ReeMatrixGroup n)) g := by
  letI : (g⁻¹ • P).IsPrime := Ideal.IsPrime.smul (g⁻¹)
  letI : (g⁻¹ • P).LiesOver p := Ideal.LiesOver.smul (g := g⁻¹)
  have h0 := reeQuotientNormalization_inertia_eq_stabilizer n p P
  have h1 := reeQuotientNormalization_inertia_eq_stabilizer n p (g⁻¹ • P)
  have h2 := Ladic.stabilizer_inverse_smul_comap P g
  have h3 := congrArg (fun J : Subgroup (ReeMatrixGroup n) =>
    J.comap (MulAut.conj g).toMonoidHom) h0.symm
  exact (reeNormalizationBorel_inertia_comap n (g⁻¹ • P)).trans
    ((congrArg (fun J : Subgroup (ReeMatrixGroup n) => J.comap (matrixGroupBorel n))
      (h1.trans (h2.trans h3))).trans
        (Subgroup.comap_comap (P.inertia (ReeMatrixGroup n))
          (MulAut.conj g).toMonoidHom (matrixGroupBorel n)))

theorem reeIntermediateFiberRepresentative_ramification (n : ℕ)
    (p : Ideal (reeQuotientPolynomialRing n)) [p.IsMaximal]
    (P : p.primesOver (reeQuotientNormalization n)) (g : ReeMatrixGroup n) :
    ((g⁻¹ • P.1).under (reeIntermediateNormalization n)).ramificationIdx
        (reeQuotientPolynomialRing n) =
      Nat.card (MulAction.orbit (P.1.inertia (ReeMatrixGroup n)) (g : ReeBorelCosets n)) := by
  letI : P.1.IsPrime := P.property.1
  letI : P.1.LiesOver p := P.property.2
  let R : Ideal (reeQuotientNormalization n) := g⁻¹ • P.1
  let Q : Ideal (reeIntermediateNormalization n) := R.under (reeIntermediateNormalization n)
  letI : R.IsPrime := Ideal.IsPrime.smul (g⁻¹)
  letI : R.LiesOver p := Ideal.LiesOver.smul (g := g⁻¹)
  letI : R.LiesOver Q := Ideal.over_under (A := reeIntermediateNormalization n) R
  letI : Q.IsPrime := Ideal.IsPrime.under (reeIntermediateNormalization n) R
  letI : Q.LiesOver p := Ideal.LiesOver.tower_bot R Q p
  let J := Ladic.cosetConjugateComap (matrixGroupBorel n) (P.1.inertia (ReeMatrixGroup n)) g
  let O := MulAction.orbit (P.1.inertia (ReeMatrixGroup n)) (g : ReeBorelCosets n)
  have hc : Nat.card J = R.ramificationIdx (reeIntermediateNormalization n) :=
    (congrArg (fun H : Subgroup (BorelGroup n) => Nat.card H)
      (reeNormalizationBorel_conjugate_inertia n p P.1 g)).symm.trans
        (reeNormalizationBorel_inertia_card n p Q R)
  have ho : Nat.card O * R.ramificationIdx (reeIntermediateNormalization n) =
      Nat.card (P.1.inertia (ReeMatrixGroup n)) :=
    (congrArg (fun m : ℕ => Nat.card O * m) hc).symm.trans
      (Ladic.cosetOrbit_card_mul_comap (matrixGroupBorel n) (matrixGroupBorel_injective n)
        (P.1.inertia (ReeMatrixGroup n)) g)
  have hf : Nat.card (P.1.inertia (ReeMatrixGroup n)) =
      R.ramificationIdx (reeQuotientPolynomialRing n) :=
    (reeQuotientNormalization_inertia_card n p P.1).trans
      (Ideal.ramificationIdx_smul (reeQuotientPolynomialRing n) (q := P.1) g⁻¹).symm
  have hp : 0 < R.ramificationIdx (reeIntermediateNormalization n) :=
    (Nat.card_pos (α := J)).trans_eq hc
  exact (Nat.eq_of_mul_eq_mul_right hp
    (ho.trans (hf.trans (reeNormalizationTower_ramification n R Q)))).symm

theorem reeIntermediateFiberInertiaCosetEquiv_mk_ramification (n : ℕ)
    (p : Ideal (reeQuotientPolynomialRing n)) [p.IsMaximal]
    (P : p.primesOver (reeQuotientNormalization n)) (g : ReeMatrixGroup n) :
    (reeIntermediateFiberInertiaCosetEquiv n p P
      (Quotient.mk _ (g : ReeBorelCosets n))).1.ramificationIdx
        (reeQuotientPolynomialRing n) =
      Nat.card (MulAction.orbit (P.1.inertia (ReeMatrixGroup n)) (g : ReeBorelCosets n)) :=
  (congrArg (fun Q : p.primesOver (reeIntermediateNormalization n) =>
    Q.1.ramificationIdx (reeQuotientPolynomialRing n))
      (reeIntermediateFiberInertiaCosetEquiv_mk n p P g)).trans
        (reeIntermediateFiberRepresentative_ramification n p P g)

end Ree.RationalEquationField
