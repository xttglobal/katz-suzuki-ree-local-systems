/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import AffinoidRationalMaps

/-! The completion theorem for rational localizations of arbitrary Tate
Huber pairs, specialized to the explicit localization topology and its
two rings of functions. Huber, Math. Z. 217 (1994), pp. 516–517. -/
noncomputable section
namespace Katz.Affinoid.TatePair
open CategoryTheory ValuationSpectrum
set_option backward.isDefEq.respectTransparency false
universe u

def HuberRationalCompletion : Prop :=
  ∀ (A : TatePair.{u}) (d : RationalDomain A.ring),
    IsTateRing d.Functions ∧ IsRingOfIntegralElements (rationalPlus A d)

def rationalObject (completion : HuberRationalCompletion.{u}) (A : TatePair.{u}) (d : RationalDomain A.ring) : TatePair where
  ring := d.Functions
  tate := (completion A d).1
  plus := rationalPlus A d
  integralElements := (completion A d).2

theorem rationalPlus_generator (A : TatePair) (d : RationalDomain A.ring) {x : Localization.Away d.denominator}
    (hx : x ∈ rationalIntegralGenerators A d) : d.completionMap x ∈ rationalPlus A d := by
  apply Subring.le_topologicalClosure
  exact ⟨x,isIntegral_algebraMap (x := (⟨x,hx⟩ : rationalIntegralGenerators A d)),rfl⟩

theorem rationalPlus_contains (A : TatePair) (d : RationalDomain A.ring) (a : A.ring) (ha : a ∈ A.plus) :
    d.restriction a ∈ rationalPlus A d :=
  rationalPlus_generator A d (Subring.subset_closure (Or.inl ⟨a,ha,rfl⟩))

theorem rationalPlus_div (A : TatePair) (d : RationalDomain A.ring) {t : A.ring} (ht : t ∈ d.numerators) :
    d.completionMap (divByS t d.denominator) ∈ rationalPlus A d :=
  rationalPlus_generator A d (Subring.subset_closure (Or.inr ⟨t,ht,rfl⟩))

def rationalRestriction (completion : HuberRationalCompletion.{u}) (A : TatePair.{u}) (d : RationalDomain A.ring) :
    A ⟶ rationalObject completion A d :=
  ⟨d.restriction,d.restriction_continuous,rationalPlus_contains A d⟩

theorem rationalRestriction_rational (completion : HuberRationalCompletion.{u}) (A : TatePair.{u}) (d : RationalDomain A.ring) :
    RationalMap (rationalRestriction completion A d) :=
  ⟨d,RingEquiv.refl _,continuous_id,continuous_id,rfl,Subring.map_id _⟩

end Katz.Affinoid.TatePair
