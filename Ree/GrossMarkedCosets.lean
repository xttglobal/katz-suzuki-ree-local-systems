/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import Ree.GrossTameInertiaDegree

/-! The Borel cosets are the marked geometric orbit, equivariantly. The
Borel has precisely the singleton marked orbit and its transitive
complement on this set. Off-marked geometric inertia acts freely on it.
These are classical permutation properties, not branch classification. -/

@[expose] public noncomputable section
namespace Ree.RationalEquationField
open CategoryTheory AlgebraicGeometry

def reeBorelCosetPoint (n : ℕ) (x : ReeBorelCosets n) : reeMarkedOrbit n :=
  Quotient.liftOn' x
    (fun g => ⟨(matrixCurveAction n g).hom (markedPoint n), g, rfl⟩)
    (by
      intro c d hcd
      obtain ⟨b, hb⟩ := QuotientGroup.leftRel_apply.mp hcd
      have hd : d = c * matrixGroupBorel n b := by rw [hb, mul_inv_cancel_left]
      apply Subtype.ext
      dsimp only
      rw [hd, matrixCurveAction_mul_apply, matrixCurveAction_borel_fixes_markedPoint])

theorem reeBorelCosetPoint_injective (n : ℕ) :
    Function.Injective (reeBorelCosetPoint n) := by
  intro x y he
  induction x using Quotient.inductionOn' with | _ c
  induction y using Quotient.inductionOn' with | _ d
  have hp : (matrixCurveAction n c).hom (markedPoint n) =
      (matrixCurveAction n d).hom (markedPoint n) := congrArg Subtype.val he
  apply QuotientGroup.eq.mpr
  apply (matrixCurveAction_fixes_markedPoint_iff n _).mp
  apply (matrixCurveAction n c).hom.homeomorph.injective
  exact (matrixCurveAction_mul_apply n c (c⁻¹ * d) (markedPoint n)).symm.trans
    ((congrArg (fun g : ReeMatrixGroup n => (matrixCurveAction n g).hom (markedPoint n))
      (mul_inv_cancel_left c d)).trans hp.symm)

def reeBorelCosetOrbitEquiv (n : ℕ) : ReeBorelCosets n ≃ reeMarkedOrbit n :=
  Equiv.ofBijective (reeBorelCosetPoint n)
    ⟨reeBorelCosetPoint_injective n, by
      rintro ⟨x, g, rfl⟩
      exact ⟨(g : ReeBorelCosets n), rfl⟩⟩

theorem reeBorelCosetPoint_smul (n : ℕ) (g : ReeMatrixGroup n) (x : ReeBorelCosets n) :
    (reeBorelCosetPoint n (g • x)).val =
      (matrixCurveAction n g).hom (reeBorelCosetPoint n x).val := by
  induction x using Quotient.inductionOn' with | _ c
  exact matrixCurveAction_mul_apply n g c (markedPoint n)

theorem reeMarkedOrbit_card (n : ℕ) : Nat.card (reeMarkedOrbit n) = q n ^ 3 + 1 :=
  (Nat.card_congr (reeBorelCosetOrbitEquiv n).symm).trans (reeBorelCosets_card n)

theorem reeGeometricStabilizer_markedOrbit_free (n : ℕ) {K : Type} [Field K]
    (p : Spec (.of K) ⟶ gluedScheme n)
    (hx : reeQuotientCurve n (p (IsLocalRing.closedPoint K)) ≠
      reeQuotientCurve n (markedPoint n))
    (g : reeGeometricStabilizer n p) (x : reeMarkedOrbit n)
    (hfix : (matrixCurveAction n g.val).hom x.val = x.val) : g = 1 := by
  let c := (reeBorelCosetOrbitEquiv n).symm x
  have hc : reeBorelCosetPoint n c = x := (reeBorelCosetOrbitEquiv n).apply_symm_apply x
  have he : g • c = c := by
    apply reeBorelCosetPoint_injective n
    apply Subtype.ext
    change (reeBorelCosetPoint n (g.val • c)).val = (reeBorelCosetPoint n c).val
    rw [reeBorelCosetPoint_smul, hc]
    exact hfix
  have hg : g ∈ MulAction.stabilizer (reeGeometricStabilizer n p) c := he
  rw [reeGeometricStabilizer_coset_stabilizer n p hx c] at hg
  exact hg

theorem reeBorel_markedOrbit_orbit_iff (n : ℕ)
    (x y : reeMarkedOrbit n) :
    (∃ b : BorelGroup n, (matrixCurveAction n (matrixGroupBorel n b)).hom x.val = y.val) ↔
      (x.val = markedPoint n ↔ y.val = markedPoint n) := by
  constructor
  · rintro ⟨b, hb⟩
    constructor
    · intro hx
      rw [hx, matrixCurveAction_borel_fixes_markedPoint] at hb
      exact hb.symm
    · intro hy
      apply (matrixCurveAction n (matrixGroupBorel n b)).hom.homeomorph.injective
      exact hb.trans (hy.trans (matrixCurveAction_borel_fixes_markedPoint n b).symm)
  · intro hxy
    by_cases hx : x.val = markedPoint n
    · refine ⟨1, ?_⟩
      rw [hx, matrixCurveAction_borel_fixes_markedPoint, (hxy.mp hx)]
    · have hy : y.val ≠ markedPoint n := fun he => hx (hxy.mpr he)
      have hxm := Set.mem_insert_iff.mp ((Set.ext_iff.mp (reeMarkedOrbit_eq n) x.val).mp x.property)
      have hym := Set.mem_insert_iff.mp ((Set.ext_iff.mp (reeMarkedOrbit_eq n) y.val).mp y.property)
      obtain ⟨u, hu⟩ := hxm.resolve_left hx
      obtain ⟨v, hv⟩ := hym.resolve_left hy
      refine ⟨borelWild n (v * u⁻¹), ?_⟩
      rw [← hu, ← hv]
      change (matrixCurveAction n (reeWildMatrix n (v * u⁻¹))).hom (reeMarkedBigPoint n u) = _
      rw [reeWildMatrix_markedBigPoint, inv_mul_cancel_right]

end Ree.RationalEquationField
