/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import Ree.GrossGeometricInertia
public import Ree.RationalCurveStalks
public import Ladic.TameDvrAction
public import Ladic.SchemeStalkActionFaithful
public import Ladic.SchemeStalkActionResidue

/-! Every field-valued point stabilizer away from the marked quotient point
is cyclic. The faithful local action and trivial residue action are derived
from the scheme action; cyclicity is not an input. This does not yet count
or identify the remaining tame branch orbit. -/

@[expose] public noncomputable section
namespace Ree.RationalEquationField
open CategoryTheory AlgebraicGeometry TopologicalSpace

theorem reeGeometricStabilizer_isCyclic (n : ℕ) {K : Type} [Field K]
    (p : Spec (.of K) ⟶ gluedScheme n)
    (hx : reeQuotientCurve n (p (IsLocalRing.closedPoint K)) ≠
      reeQuotientCurve n (markedPoint n)) :
    IsCyclic (reeGeometricStabilizer n p) := by
  let G := reeGeometricStabilizer n p
  rcases subsingleton_or_nontrivial G with hG | hG
  · letI := hG
    infer_instance
  · letI := hG
    let z : Spec (.of K) := IsLocalRing.closedPoint K
    let x : gluedScheme n := p z
    obtain ⟨g, hg⟩ := exists_ne (1 : G)
    have hg' : (g : ReeMatrixGroup n) ≠ 1 := fun he => hg (Subtype.ext he)
    have hgeneric : x ≠ genericPoint (gluedScheme n) := by
      intro he
      have hmem := reeGeometricStabilizer_mem_fixedLocus n p g z
      rw [show p z = genericPoint (gluedScheme n) from he] at hmem
      exact reeFixedLocus_generic_notMem n (g : ReeMatrixGroup n) hg' hmem
    letI := gluedScheme_nongeneric_discrete n x hgeneric
    let R := (gluedScheme n).presheaf.stalk x
    let E : R →+* embeddedField n := (equationFunctionFieldEquiv n).toRingHom.comp
      (algebraMap R (gluedScheme n).functionField)
    have hE : Function.Injective E := (equationFunctionFieldEquiv n).injective.comp
      (IsFractionRing.injective R (gluedScheme n).functionField)
    letI : CharP R 3 := E.charP hE 3
    let A : G →* Aut (gluedScheme n) := (matrixCurveAction n).comp G.subtype
    have hA : Function.Injective A := (matrixCurveAction_injective n).comp Subtype.val_injective
    have hgeom (g : G) : p ≫ (A g).hom = p := g.property
    have hfix (g : G) : (A g).hom x = x :=
      congrArg (fun f : Spec (.of K) ⟶ gluedScheme n => f z) (hgeom g)
    let ρ : G →* RingAut R := Ladic.schemeStalkAction A x hfix
    exact Ladic.isCyclic_of_primeToChar_dvr_action 3 Nat.prime_three ρ
      (Ladic.schemeStalkAction_injective A hA x hfix)
      (fun g a => Ladic.schemeStalkAction_residue A p hgeom z hfix g a)
      (reeGeometricStabilizer_coprime_three n p hx)

end Ree.RationalEquationField
