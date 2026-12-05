/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import ReePrymRamificationModel
import Full.CurveModel.Extension
import Full.CurveModel.CompactCurveStalks
import Mathlib.RingTheory.DiscreteValuationRing.TFAE

/-! Uniqueness of the smooth proper model (Stacks 0BY1 for our curves).

`smoothProperCurveModelUniqueness_of_normal` proves
`SmoothProperCurveModelUniqueness` from the single standard input
`SmoothOverFieldNormal` (a scheme smooth over a field is normal: Stacks 056S
"smooth over a field implies regular" with Stacks 0567 "a regular ring is
normal"), which is not formalised. This conditional route is not used:
`Full/CurveModel/Final.lean` proves the statement unconditionally.

Route: the identity of `U` extends to `g : X ⟶ P` (valuative criterion at the
Dedekind local rings of `X`), `g` is closed and surjective, so `P` inherits
"every proper generization is generic" from `X`; with normality the local
rings of `P` are valuation rings and the identity extends to `h : P ⟶ X`.
Both composites are the identity on a dense open, hence the identity. -/
noncomputable section
namespace Full.CurveModel
open CategoryTheory AlgebraicGeometry IsLocalRing
universe u

/-- Standard, not formalised; a hypothesis only of
`smoothProperCurveModelUniqueness_of_normal`, which no endpoint uses. A scheme
smooth over a field is normal: all its local rings are integrally closed domains.
Stacks 056S (Lemma 33.25.3: smooth over a field implies regular) and Stacks 0567
(Lemma 10.157.5: a regular ring is normal). -/
def SmoothOverFieldNormal : Prop :=
  ∀ (k : Type) [Field k] (P : Scheme.{0}) (p : P ⟶ Spec (.of k)) [Smooth p] (y : P),
    IsDomain (P.presheaf.stalk y) ∧ IsIntegrallyClosed (P.presheaf.stalk y)

/-- Every proper generization of a point is the generic point. -/
def CurveLike (X : Scheme.{u}) [IrreducibleSpace X] : Prop :=
  ∀ x' x : X, x' ⤳ x → x' ≠ x → x' = genericPoint X

lemma fromSpecStalk_bot {X : Scheme.{u}} [IsIntegral X] (x : X) :
    X.fromSpecStalk x ⟨⊥, Ideal.isPrime_bot⟩ = genericPoint X := by
  have hη : genericPoint X ∈ Set.range (X.fromSpecStalk x) := by
    rw [Scheme.range_fromSpecStalk]; exact (genericPoint_spec X).specializes trivial
  obtain ⟨q, hq⟩ := hη
  have hs : X.fromSpecStalk x ⟨⊥, Ideal.isPrime_bot⟩ ⤳ genericPoint X := by
    rw [← hq]
    exact ((PrimeSpectrum.le_iff_specializes _ q).mp bot_le).map (X.fromSpecStalk x).continuous
  have hgen : IsGenericPoint (X.fromSpecStalk x ⟨⊥, Ideal.isPrime_bot⟩) (⊤ : Set X) := by
    have h1 := (genericPoint_spec X)
    exact le_antisymm (fun _ _ => trivial)
      (h1.def.symm.trans_le (specializes_iff_closure_subset.mp hs))
  exact hgen.eq (genericPoint_spec X)

lemma curveLike_of_stalk {X : Scheme.{u}} [IsIntegral X]
    (h : ∀ (x : X) (q : Ideal (X.presheaf.stalk x)), q.IsPrime → q ≠ ⊥ → q = maximalIdeal _) :
    CurveLike X := by
  intro x' x hs hne
  have : x' ∈ Set.range (X.fromSpecStalk x) := by rw [Scheme.range_fromSpecStalk]; exact hs
  obtain ⟨q, rfl⟩ := this
  by_cases hq : q.asIdeal = ⊥
  · have : q = ⟨⊥, Ideal.isPrime_bot⟩ := PrimeSpectrum.ext hq
    rw [this]; exact fromSpecStalk_bot x
  · have hq' : q = closedPoint _ := PrimeSpectrum.ext (h x q.asIdeal q.isPrime hq)
    exact absurd (by rw [hq']; exact Scheme.fromSpecStalk_closedPoint) hne

lemma stalk_eq_maximalIdeal_of_curveLike {X : Scheme.{u}} [IsIntegral X] (hX : CurveLike X)
    (x : X) (q : Ideal (X.presheaf.stalk x)) (hq : q.IsPrime) (hne : q ≠ ⊥) :
    q = maximalIdeal _ := by
  by_contra hm
  have inj : Function.Injective (X.fromSpecStalk x) := (X.fromSpecStalk x).isEmbedding.injective
  have hs : X.fromSpecStalk x ⟨q, hq⟩ ⤳ x := by
    have : X.fromSpecStalk x ⟨q, hq⟩ ∈ Set.range (X.fromSpecStalk x) := ⟨_, rfl⟩
    rw [Scheme.range_fromSpecStalk] at this; exact this
  have hne' : X.fromSpecStalk x ⟨q, hq⟩ ≠ x := fun e =>
    hm (congrArg PrimeSpectrum.asIdeal (inj (e.trans Scheme.fromSpecStalk_closedPoint.symm)))
  have h2 := hX _ _ hs hne'
  rw [← fromSpecStalk_bot x] at h2
  exact hne (congrArg PrimeSpectrum.asIdeal (inj h2))

lemma curveLike_of_isClosedMap {X P : Scheme.{u}} [IsIntegral X] [IsIntegral P] (g : X ⟶ P)
    (hc : IsClosedMap g) (hs : Function.Surjective g) (hη : g (genericPoint X) = genericPoint P)
    (hX : CurveLike X) : CurveLike P := by
  intro z y hzy hne
  by_contra hz
  obtain ⟨x', rfl⟩ := hs z
  obtain ⟨x, hx'x, hx⟩ := hc.specializingMap hzy
  have hxx : x' ≠ x := fun e => hne (by rw [e, hx])
  exact hz (by rw [hX x' x hx'x hxx, hη])

lemma valuationRing_of_oneDim {R : Type u} [CommRing R] [IsNoetherianRing R] [IsLocalRing R]
    [IsDomain R] [IsIntegrallyClosed R]
    (h : ∀ q : Ideal R, q.IsPrime → q ≠ ⊥ → q = maximalIdeal R) : ValuationRing R :=
  have key : IsIntegrallyClosed R ∧ ∀ P : Ideal R, P ≠ ⊥ → P.IsPrime → P = maximalIdeal R :=
    ⟨inferInstance, fun q hne hq => h q hq hne⟩
  ((tfae_of_isNoetherianRing_of_isLocalRing_of_isDomain (R := R)).out 3 1).mp key

lemma dedekind_oneDim {R : Type u} [CommRing R] [IsLocalRing R] [IsDedekindDomain R]
    (q : Ideal R) (hq : q.IsPrime) (hne : q ≠ ⊥) : q = maximalIdeal R :=
  IsLocalRing.eq_maximalIdeal (hq.isMaximal hne)

theorem smoothProperCurveModelUniqueness_of_normal (normal : SmoothOverFieldNormal) :
    Ree.DefiningField.PrymModel.SmoothProperCurveModelUniqueness := by
  intro k L _ _ _ _ _ _ _ U P i _ j _ p _ _ hi hj hcomm
  let X := Ree.DefiningField.PrymModel.compactCurve k L
  let sX : X ⟶ Spec (.of k) :=
    Ree.DefiningField.PrymModel.cover k L ≫ Ree.InfinityChart.RationalBase.structureMap
  haveI : IsProper sX := Ree.DefiningField.PrymModel.compactCurve_proper k L
  haveI hXI : IsIntegral X := inferInstance
  have hXded (x : X) : IsDedekindDomain (X.presheaf.stalk x) :=
    compactCurve_stalk_isDedekindDomain k L x
  -- U is irreducible and nonempty
  haveI : Nonempty U := hi.nonempty_iff.mpr inferInstance
  haveI : IrreducibleSpace U := by
    refine (irreducibleSpace_def U).mpr ⟨Set.univ_nonempty, ?_⟩
    simpa using (PreirreducibleSpace.isPreirreducible_univ (X := X)).preimage i.isOpenEmbedding
  -- P is integral
  haveI : IrreducibleSpace P := by
    have h1 : IsIrreducible (Set.range j) := by
      rw [← Set.image_univ]
      exact (IrreducibleSpace.isIrreducible_univ U).image j j.continuous.continuousOn
    refine (irreducibleSpace_def P).mpr ?_
    rw [Set.top_eq_univ, ← hj.closure_eq]
    exact h1.closure
  haveI : ∀ y : P, IsDomain (P.presheaf.stalk y) := fun y => (normal k P p y).1
  haveI : IsReduced P := isReduced_of_isReduced_stalk P
  haveI : IsLocallyNoetherian P := LocallyOfFiniteType.isLocallyNoetherian p
  haveI : IsIntegral P := isIntegral_of_irreducibleSpace_of_isReduced P
  -- the extension X ⟶ P
  have exP : ValuativeCriterion.Existence p := by
    have h : (ValuativeCriterion.Existence ⊓ @QuasiCompact) p := by
      rw [← UniversallyClosed.eq_valuativeCriterion]; infer_instance
    exact h.1
  have exX : ValuativeCriterion.Existence sX := by
    have h : (ValuativeCriterion.Existence ⊓ @QuasiCompact) sX := by
      rw [← UniversallyClosed.eq_valuativeCriterion]; infer_instance
    exact h.1
  obtain ⟨g, hVg, hgp⟩ := exists_extension sX p exP i.opensRange
    ⟨i (Classical.arbitrary U), ⟨_, rfl⟩⟩ (i.isoOpensRange.inv ≫ j)
    (by rw [Category.assoc, ← hcomm, ← Category.assoc, Scheme.Hom.isoOpensRange_inv_comp])
    (fun x _ => by
      haveI := hXded x
      exact ((tfae_of_isNoetherianRing_of_isLocalRing_of_isDomain
        (R := X.presheaf.stalk x)).out 2 1).mp (hXded x))
  have hig : i ≫ g = j := by
    calc i ≫ g = i.isoOpensRange.hom ≫ (i.opensRange.ι ≫ g) := by
          rw [← Category.assoc, Scheme.Hom.isoOpensRange_hom_ι]
      _ = j := by rw [hVg, Iso.hom_inv_id_assoc]
  -- g is closed, surjective, and generic
  haveI : UniversallyClosed (g ≫ p) := by rw [hgp]; infer_instance
  haveI : UniversallyClosed g := UniversallyClosed.of_comp_of_isSeparated g p
  have hgc : IsClosedMap g := g.isClosedMap
  have hgs : Function.Surjective g := by
    have hcl : IsClosed (Set.range g) := hgc.isClosed_range
    have hsub : Set.range j ⊆ Set.range g := by
      rintro _ ⟨u, rfl⟩
      exact ⟨i u, by rw [← Scheme.Hom.comp_apply, hig]⟩
    have := (closure_mono hsub).trans hcl.closure_subset
    rw [hj.closure_eq] at this
    exact fun y => this trivial
  have hgη : g (genericPoint X) = genericPoint P := by
    rw [← genericPoint_eq_of_isOpenImmersion i, ← Scheme.Hom.comp_apply, hig,
      genericPoint_eq_of_isOpenImmersion j]
  have hXc : CurveLike X := curveLike_of_stalk fun x q hq hne => by
    haveI := hXded x; exact dedekind_oneDim q hq hne
  have hPc : CurveLike P := curveLike_of_isClosedMap g hgc hgs hgη hXc
  -- the extension P ⟶ X
  obtain ⟨h, hVh, hhX⟩ := exists_extension p sX exX j.opensRange
    ⟨j (Classical.arbitrary U), ⟨_, rfl⟩⟩ (j.isoOpensRange.inv ≫ i)
    (by rw [Category.assoc, hcomm, ← Category.assoc, Scheme.Hom.isoOpensRange_inv_comp])
    (fun y _ => by
      haveI := (normal k P p y).2
      exact valuationRing_of_oneDim (stalk_eq_maximalIdeal_of_curveLike hPc y))
  have hjh : j ≫ h = i := by
    calc j ≫ h = j.isoOpensRange.hom ≫ (j.opensRange.ι ≫ h) := by
          rw [← Category.assoc, Scheme.Hom.isoOpensRange_hom_ι]
      _ = i := by rw [hVh, Iso.hom_inv_id_assoc]
  haveI : IsDominant i := ⟨hi⟩
  haveI : IsDominant j := ⟨hj⟩
  have e1 : g ≫ h = 𝟙 X :=
    ext_of_isDominant_of_isSeparated sX (by rw [Category.assoc, hhX, hgp, Category.id_comp]) i
      (by rw [← Category.assoc, hig, hjh, Category.comp_id])
  have e2 : h ≫ g = 𝟙 P :=
    ext_of_isDominant_of_isSeparated p (by rw [Category.assoc, hgp, hhX, Category.id_comp]) j
      (by rw [← Category.assoc, hjh, hig, Category.comp_id])
  exact ⟨⟨h, g, e2, e1⟩, hjh, hhX⟩

end Full.CurveModel

#print axioms Full.CurveModel.smoothProperCurveModelUniqueness_of_normal
#print axioms Full.CurveModel.exists_extension
#print axioms Full.CurveModel.compactCurve_stalk_isDedekindDomain
