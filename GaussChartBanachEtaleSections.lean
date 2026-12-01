/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import GaussChartBanachEtaleEquiv
import AffinoidRationalCompletion

/-! Sections of finite étale affinoid morphisms are themselves finite
étale. Sections of rational open immersions are inverse isomorphisms.
Both statements include the topology and ring of integral elements of
the given Tate pairs. -/
noncomputable section
namespace Katz.Affinoid.TatePair
open CategoryTheory ValuationSpectrum Topology UniformSpace
set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true
set_option maxHeartbeats 700000
universe u
variable {A B : TatePair.{u}}

/-- Two continuous maps out of a rational algebra that agree on the
original ring agree first on the localization and then on its completion. -/
theorem rationalRestriction_ringHom_ext (d : RationalDomain A.ring) (f g : d.Functions →+* B.ring)
    (cf : Continuous f) (cg : Continuous g) (h : f.comp d.restriction = g.comp d.restriction) : f = g := by
  letI := d.locUniform
  letI := d.locUniformAdd
  letI := d.locTopRing
  have extLoc : f.comp d.completionMap = g.comp d.completionMap := by
    apply IsLocalization.ringHom_ext (Submonoid.powers d.denominator)
    exact h
  apply RingHom.ext
  intro x
  induction x using Completion.induction_on with
  | hp => exact isClosed_eq cf cg
  | ih b => exact RingHom.congr_fun extLoc b

theorem rationalMap_epi {f : A ⟶ B} (hf : RationalMap f) : Epi f := by
  obtain ⟨d,t,ct,_,over,_⟩ := hf
  constructor
  intro Z u v eq
  apply Hom.ext
  have e : u.map.comp t.toRingHom = v.map.comp t.toRingHom := by
    apply rationalRestriction_ringHom_ext d _ _ (u.cont.comp ct) (v.cont.comp ct)
    change u.map.comp (t.toRingHom.comp d.restriction) = v.map.comp (t.toRingHom.comp d.restriction)
    rw [over]
    exact congrArg Hom.map eq
  exact RingHom.ext fun x => by
    obtain ⟨y,rfl⟩ := t.surjective x
    exact RingHom.congr_fun e y

theorem rationalMap_section_finite {f : A ⟶ B} (hf : RationalMap f) (s : B ⟶ A) (split : f ≫ s = 𝟙 _) :
    FiniteEtaleMap s := by
  letI := rationalMap_epi hf
  have other : s ≫ f = 𝟙 B := (cancel_epi f).mp (by rw [← Category.assoc,split,Category.id_comp,Category.comp_id])
  exact pairIso_finiteEtale (show B ≅ A from ⟨s,f,other,split⟩)

theorem finiteEtaleMap_section {f : A ⟶ B} (hf : FiniteEtaleMap f) (s : B ⟶ A) (split : f ≫ s = 𝟙 _) :
    FiniteEtaleMap s := by
  letI := f.map.toAlgebra
  letI := s.map.toAlgebra
  letI := (s.map.comp B.plus.subtype).toAlgebra
  have id : s.map.comp f.map = RingHom.id A.ring := congrArg Hom.map split
  have leftInv : Function.LeftInverse s.map f.map := RingHom.congr_fun id
  have surj : Function.Surjective (Algebra.linearMap B.ring A.ring) := leftInv.surjective
  letI : IsScalarTower A.ring B.ring A.ring := IsScalarTower.of_algebraMap_eq' id.symm
  letI : Algebra.Etale A.ring B.ring := hf.2.1
  refine ⟨Module.Finite.of_surjective (Algebra.linearMap B.ring A.ring) surj,
    Algebra.Etale.of_restrictScalars A.ring B.ring A.ring,⟨?_⟩,?_⟩
  · rw [ModuleTopology.eq_coinduced_of_surjective surj]
    exact (IsQuotientMap.of_inverse f.cont s.cont leftInv).eq_coinduced
  · apply le_antisymm
    · intro z hz
      let g : B.plus →+* A.plus := (s.map.comp B.plus.subtype).codRestrict _ (fun x => s.integral _ x.property)
      exact A.integralElements.isIntegrallyClosed z (IsIntegral.map_of_comp_eq g (RingHom.id A.ring) (RingHom.ext fun _ => rfl) hz)
    · intro z hz
      let a : B.plus := ⟨f.map z,f.integral _ hz⟩
      have eq : algebraMap B.plus A.ring a = z := leftInv z
      rw [← eq]
      exact isIntegral_algebraMap

end Katz.Affinoid.TatePair
