/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import GaussChartBanachPairObject
import GaussChartBanachWeierstrass

/-! Pullback along every affinoid-valued point of the original affine
curve. The first projection is the Weierstrass rational localization
which imposes integrality of the normalized coordinate. This is the
representable rational open-immersion criterion for the functor of
points of the analytification; the surrounding affinoid is arbitrary. -/
noncomputable section
namespace Katz.GaussChartSpecialization
open Ladic Polynomial CategoryTheory ValuationSpectrum Katz.Affinoid Katz.Affinoid.TatePair
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxHeartbeats 170000
set_option maxHeartbeats 1500000
variable {L k A D : Type} [Field L] [Field k] [CommRing A] [Algebra L[X] A] [CommRing D] [Algebra k[X] D]
    [Module.Free k[X] D] [Module.Finite k[X] D] {v : Valuation L NNReal} {c : k →+* L}
    {unit : ∀ s : k, s ≠ 0 → v (c s) = 1} {a : L} {r : Lˣ}
    (red : GaussSectionReduction v c unit) (model : ChartModelEquiv v c a r A D)
    (π : L) (nz : π ≠ 0) (small : v π < 1)
local notation "chart" => canonicalChartModel v c a r A D unit red model
local notation "base" => (algebraMap L[X] A).comp (C : L →+* L[X])
local notation "z" => algebraMap L[X] A (discVariable a r)
local notation "V" => completedChartPair red model π nz small

variable (M : TatePair.{0}) (u : L →+* M.ring)
    (cont : Continuous (fun b : WithAbs (valuationRealAbsoluteValue v) => u b.ofAbs))
    (ground : ∀ b : v.valuationSubring, u b.val ∈ M.plus)
    (e : A →+* M.ring) (over : e.comp ((algebraMap L[X] A).comp (C : L →+* L[X])) = u) (completion : HuberRationalCompletion.{0})
local notation "W" => rationalObject completion M (weierstrassDomain M (e z))
local notation "p" => rationalRestriction completion M (weierstrassDomain M (e z))

include cont ground over in
theorem chart_affinoidPullback :
    ∃ q : V ⟶ W, q.map.comp (chart).restrict = (p).map.comp e ∧
    RationalMap p ∧ ∀ (N : TatePair.{0}) (f : M ⟶ N) (g : V ⟶ N),
      g.map.comp (chart).restrict = f.map.comp e →
      ∃! h : W ⟶ N, p ≫ h = f ∧ q ≫ h = g := by
  let uW := (p).map.comp u
  have contW : Continuous (fun b : WithAbs (valuationRealAbsoluteValue v) => uW b.ofAbs) := (p).cont.comp cont
  have groundW (b : v.valuationSubring) : uW b.val ∈ (W).plus := (p).integral _ (ground b)
  have baseW : ((p).map.comp e).comp base = uW := (congrArg (p).map.comp over)
  have integralW : ((p).map.comp e) z ∈ (W).plus := weierstrass_has_integral_coordinate completion M (e z)
  obtain ⟨q,comm,_⟩ := (chartPair_hom_iff red model π nz small W uW contW groundW ((p).map.comp e) baseW).mpr integralW
  refine ⟨q,comm,rationalRestriction_rational completion M _,?_⟩
  intro N f g square
  have inside : f.map (e z) ∈ N.plus := by
    rw [← show g.map ((chart).restrict z) = f.map (e z) from RingHom.congr_fun square z]
    exact g.integral _ (chartPlus_normalizedVariable red model)
  obtain ⟨h,fac,only⟩ := (weierstrass_lift_iff completion M (e z) f).mpr inside
  have agree : (q ≫ h).map.comp (chart).restrict = g.map.comp (chart).restrict := by
    apply RingHom.ext
    intro b
    change h.map (q.map ((chart).restrict b)) = g.map ((chart).restrict b)
    have left : q.map ((chart).restrict b) = (p).map (e b) := RingHom.congr_fun comm b
    have middle : h.map ((p).map (e b)) = f.map (e b) := RingHom.congr_fun (congrArg Hom.map fac) _
    exact (congrArg h.map left).trans (middle.trans (RingHom.congr_fun square b).symm)
  have lifted : q ≫ h = g := Hom.ext (chart_lifts_unique red model π nz small (q ≫ h).cont g.cont agree)
  exact ⟨h,⟨fac,lifted⟩,fun l hl => only l hl.1⟩

end Katz.GaussChartSpecialization
