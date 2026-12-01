/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import AffinoidEtaleSite

/-! The completed rational localization has the universal mapping
property with the integral subrings, as required for a Huber pair. -/
noncomputable section
namespace Katz.Affinoid.TatePair
open ValuationSpectrum CategoryTheory
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 850000
variable {A B : TatePair} (d : RationalDomain A.ring) (f : A ⟶ B)
local notation "Loc" => Localization.Away d.denominator
local notation "j" => algebraMap A.ring Loc

theorem rationalPlus_preserved (g : d.Functions →+* B.ring) (cont : Continuous g)
    (over : g.comp d.restriction = f.map)
    (fractions : ∀ t ∈ d.numerators, g (d.completionMap (divByS t d.denominator)) ∈ B.plus) :
    rationalPlus A d ≤ B.plus.comap g := by
  let h := g.comp d.completionMap
  let base := Subring.closure ((j '' (A.plus : Set A.ring)) ∪
    (fun t => divByS t d.denominator) '' (d.numerators : Set A.ring))
  have raw : base ≤ B.plus.comap h := by
    apply Subring.closure_le.mpr
    rintro x (⟨a,ha,rfl⟩ | ⟨t,ht,rfl⟩)
    · change g (d.restriction a) ∈ B.plus
      rw [show g (d.restriction a) = f.map a from RingHom.congr_fun over a]
      exact f.integral a ha
    · exact fractions t ht
  have algebraic : rationalUncompletedPlus A d ≤ B.plus.comap h := by
    intro x hx
    let e : base →+* B.plus := (h.comp base.subtype).codRestrict B.plus (fun a => raw a.property)
    apply B.integralElements.isIntegrallyClosed
    exact IsIntegral.map_of_comp_eq e h (RingHom.ext fun _ => rfl) hx
  have clo : IsClosed ((B.plus.comap g : Subring d.Functions) : Set d.Functions) :=
    (B.plus.toAddSubgroup.isClosed_of_isOpen B.integralElements.isOpen).preimage cont
  apply Subring.topologicalClosure_minimal _ _ clo
  rintro _ ⟨x,hx,rfl⟩
  exact algebraic hx

theorem rationalLift (unit : IsUnit (f.map d.denominator))
    (fractions : ∀ t ∈ d.numerators,
      IsLocalization.Away.lift (S := Localization.Away d.denominator) d.denominator unit (divByS t d.denominator) ∈ B.plus) :
    ∃! g : d.Functions →+* B.ring, Continuous g ∧ g.comp d.restriction = f.map ∧
      rationalPlus A d ≤ B.plus.comap g := by
  letI : NonarchimedeanRing B.ring := { (inferInstance : IsTopologicalRing B.ring), (inferInstance : NonarchimedeanAddGroup B.ring) with }
  let h : Loc →+* B.ring := IsLocalization.Away.lift _ unit
  obtain ⟨g,⟨c,eq⟩,unique⟩ := d.analyticLift f.map f.cont unit
    (fun t ht => B.integralElements.subset_powerBounded (fractions t ht))
  have same : g.comp d.completionMap = h := by
    apply IsLocalization.ringHom_ext (Submonoid.powers d.denominator)
    exact eq.trans (IsLocalization.Away.lift_comp _ _).symm
  refine ⟨g,⟨c,eq,rationalPlus_preserved d f g c eq ?_⟩,fun a ha => unique a ⟨ha.1,ha.2.1⟩⟩
  intro t ht
  rw [show g (d.completionMap (divByS t d.denominator)) = h (divByS t d.denominator) from RingHom.congr_fun same _]
  exact fractions t ht

end Katz.Affinoid.TatePair
