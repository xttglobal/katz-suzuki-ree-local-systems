/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import AffinoidRationalCompletion

/-! On a complete Tate pair M the condition f(x) ∈ N⁺ is represented by
the Weierstrass rational domain M⟨x⟩. The denominator is one and the
second numerator is one, so the domain meets the unit-ideal condition. -/
noncomputable section
namespace Katz.Affinoid.TatePair
open CategoryTheory ValuationSpectrum
set_option backward.isDefEq.respectTransparency false
set_option quotPrecheck false
set_option maxHeartbeats 900000
universe u

def weierstrassDomain (M : TatePair.{u}) (x : M.ring) : RationalDomain M.ring := by
  classical
  let pair := (inferInstance : IsHuberRing M.ring).exists_pairOfDefinition.some
  refine ⟨pair,{x,1},1,?_,?_⟩
  · exact Ideal.eq_top_of_isUnit_mem _ (Ideal.subset_span (by simp : (1 : M.ring) ∈ ({x,1} : Finset M.ring))) isUnit_one
  · refine ⟨0,fun b _ => ?_⟩
    rw [divByS_eq_algebraMap]
    exact algebraMap_mem_locSubring pair _ _ b.property

variable (completion : HuberRationalCompletion.{u}) (M : TatePair.{u}) (x : M.ring)
local notation "d" => weierstrassDomain M x
local notation "W" => rationalObject completion M d
local notation "i" => rationalRestriction completion M d

theorem weierstrass_has_integral_coordinate : (i).map x ∈ (W).plus := by
  have h := rationalPlus_div M d (t := x) (by classical change x ∈ ({x,1}:Finset M.ring); simp)
  change (d).completionMap (divByS x 1) ∈ rationalPlus M d at h
  rw [divByS_eq_algebraMap] at h
  exact h

theorem weierstrassRestriction_epi : Epi i := by
  constructor
  intro N f g eq
  apply Hom.ext
  letI : NonarchimedeanRing N.ring := { (inferInstance : IsTopologicalRing N.ring), (inferInstance : NonarchimedeanAddGroup N.ring) with }
  have same : f.map.comp (d).restriction = g.map.comp (d).restriction := congrArg Hom.map eq
  obtain ⟨a,_,unique⟩ := (d).analyticLift (g.map.comp (d).restriction) (g.cont.comp (d).restriction_continuous)
    (by change IsUnit ((g.map.comp (d).restriction) 1); simp) (by
      intro t ht
      let h := IsLocalization.Away.lift (S := Localization.Away (1:M.ring)) (1:M.ring)
        (show IsUnit ((g.map.comp (d).restriction) 1) by simp)
      change TopologicalRing.IsPowerBounded (h (divByS t 1))
      rw [divByS_eq_algebraMap]
      have hh : h.comp (algebraMap M.ring (Localization.Away (1:M.ring))) = g.map.comp (d).restriction := IsLocalization.Away.lift_comp _ _
      have legal := rationalPlus_div M d ht
      change (d).completionMap (divByS t 1) ∈ (W).plus at legal
      rw [divByS_eq_algebraMap] at legal
      rw [show h (algebraMap M.ring (Localization.Away 1) t) = g.map ((d).restriction t) from RingHom.congr_fun hh t]
      exact N.integralElements.subset_powerBounded (g.integral _ legal))
  exact (unique f.map ⟨f.cont,same⟩).trans (unique g.map ⟨g.cont,rfl⟩).symm

theorem weierstrass_lift_iff {N : TatePair.{u}} (f : M ⟶ N) :
    (∃! g : W ⟶ N, i ≫ g = f) ↔ f.map x ∈ N.plus := by
  constructor
  · rintro ⟨g,eq,_⟩
    rw [← eq]
    exact g.integral _ (weierstrass_has_integral_coordinate completion M x)
  · intro inside
    have unit : IsUnit (f.map (d).denominator) := by change IsUnit (f.map 1); simp
    let h := IsLocalization.Away.lift (S := Localization.Away (d).denominator) (d).denominator unit
    have hh : h.comp (algebraMap M.ring (Localization.Away (d).denominator)) = f.map := IsLocalization.Away.lift_comp _ _
    have fractions (t : M.ring) (ht : t ∈ (d).numerators) : h (divByS t (d).denominator) ∈ N.plus := by
      change h (divByS t 1) ∈ N.plus
      rw [divByS_eq_algebraMap,show h (algebraMap M.ring (Localization.Away 1) t) = f.map t from RingHom.congr_fun hh t]
      classical
      change t ∈ ({x,1}:Finset M.ring) at ht
      simp only [Finset.mem_insert,Finset.mem_singleton] at ht
      rcases ht with rfl | rfl
      · exact inside
      · simp
    obtain ⟨g,⟨cg,over,integers⟩,_⟩ := rationalLift d f unit fractions
    let l : W ⟶ N := ⟨g,cg,fun _ ha => integers ha⟩
    have hl : i ≫ l = f := Hom.ext over
    letI := weierstrassRestriction_epi completion M x
    exact ⟨l,hl,fun g hg => (cancel_epi i).mp (hg.trans hl.symm)⟩

end Katz.Affinoid.TatePair
