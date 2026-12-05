/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Full.CurveModel.Uniqueness
import Mathlib.RingTheory.RegularLocalRing.Defs

/-! A conditional proof of `SmoothProperCurveModelUniqueness` from "smooth over
a field ⇒ regular" (Stacks 056S), stated with Mathlib's `IsRegularLocalRing`
(Stacks 00KU). It is not used: `Full/CurveModel/Final.lean` proves the statement
unconditionally. The step "regular of dimension ≤ 1 ⇒ domain with principal
maximal ideal" is proved here, and the dimension bound on the local rings of `P`
is derived topologically from `X`. -/
noncomputable section
namespace Full.CurveModel
open CategoryTheory AlgebraicGeometry IsLocalRing
universe u

/-- A regular local ring of Krull dimension at most one is a domain whose
maximal ideal is principal. -/
theorem isDomain_and_isPrincipal_of_regular {R : Type u} [CommRing R] [IsRegularLocalRing R]
    [Ring.KrullDimLE 1 R] : IsDomain R ∧ (maximalIdeal R).IsPrincipal := by
  have hreg := IsRegularLocalRing.spanFinrank_maximalIdeal (R := R)
  have hdim : ringKrullDim R ≤ 1 := Ring.krullDimLE_iff.mp inferInstance
  have hfg : (maximalIdeal R).FG := IsNoetherian.noetherian _
  have hle : (maximalIdeal R).spanFinrank ≤ 1 := by
    have : ((maximalIdeal R).spanFinrank : WithBot ℕ∞) ≤ (1 : ℕ) := by rw [hreg]; exact_mod_cast hdim
    exact_mod_cast this
  by_cases hex : ∃ q : Ideal R, q.IsPrime ∧ q ≠ maximalIdeal R
  · obtain ⟨q, hq, hqm⟩ := hex
    rcases Nat.le_one_iff_eq_zero_or_eq_one.mp hle with h0 | h1
    · exact absurd (le_antisymm (le_maximalIdeal hq.ne_top)
        (((Submodule.spanFinrank_eq_zero_iff_eq_bot hfg).mp h0).le.trans bot_le)) hqm
    obtain ⟨⟨t, ht⟩, -⟩ := (Submodule.spanFinrank_eq_one_iff _).mp h1
    have ht' : maximalIdeal R = Ideal.span {t} := ht
    have htm : t ∈ maximalIdeal R := by rw [ht']; exact Ideal.mem_span_singleton_self t
    have htq : t ∉ q := fun h => hqm (le_antisymm (le_maximalIdeal hq.ne_top)
      (by rw [ht', Ideal.span_le, Set.singleton_subset_iff]; exact h))
    have hsmul : q ≤ maximalIdeal R • q := by
      intro a ha
      have ham : a ∈ maximalIdeal R := le_maximalIdeal hq.ne_top ha
      rw [ht', Ideal.mem_span_singleton'] at ham
      obtain ⟨r, rfl⟩ := ham
      have hr : r ∈ q := (hq.mem_or_mem ha).resolve_right htq
      rw [mul_comm]
      exact Submodule.smul_mem_smul htm hr
    have hq0 : q = ⊥ := Submodule.eq_bot_of_le_smul_of_le_jacobson_bot (maximalIdeal R) q
      (IsNoetherian.noetherian _) hsmul (jacobson_eq_maximalIdeal ⊥ bot_ne_top).ge
    haveI : (⊥ : Ideal R).IsPrime := hq0 ▸ hq
    exact ⟨IsDomain.of_bot_isPrime R, ⟨t, ht⟩⟩
  · push Not at hex
    haveI : Ring.KrullDimLE 0 R := Ring.krullDimLE_zero_iff.mpr fun I hI =>
      (hex I hI) ▸ maximalIdeal.isMaximal R
    have hdim0 : ringKrullDim R ≤ 0 := Ring.krullDimLE_iff.mp inferInstance
    have h0 : (maximalIdeal R).spanFinrank = 0 := by
      have : ((maximalIdeal R).spanFinrank : WithBot ℕ∞) ≤ (0 : ℕ) := by
        rw [hreg]; exact_mod_cast hdim0
      exact Nat.le_zero.mp (by exact_mod_cast this)
    have hm : maximalIdeal R = ⊥ := (Submodule.spanFinrank_eq_zero_iff_eq_bot hfg).mp h0
    haveI : (⊥ : Ideal R).IsPrime := hm ▸ (maximalIdeal.isMaximal R).isPrime
    exact ⟨IsDomain.of_bot_isPrime R, ⟨0, by rw [hm]; simp⟩⟩

lemma eq_genericPoint_of_specializes {X : Scheme.{u}} [IrreducibleSpace X] {a : X}
    (hs : a ⤳ genericPoint X) : a = genericPoint X := by
  have hgen : IsGenericPoint a (⊤ : Set X) :=
    le_antisymm (fun _ _ => trivial)
      ((genericPoint_spec X).def.symm.trans_le (specializes_iff_closure_subset.mp hs))
  exact hgen.eq (genericPoint_spec X)

lemma curveLike_of_isClosedMap' {X P : Scheme.{u}} [IrreducibleSpace X] [IrreducibleSpace P]
    (g : X ⟶ P) (hc : IsClosedMap g) (hs : Function.Surjective g)
    (hη : g (genericPoint X) = genericPoint P) (hX : CurveLike X) : CurveLike P := by
  intro z y hzy hne
  by_contra hz
  obtain ⟨x', rfl⟩ := hs z
  obtain ⟨x, hx'x, hx⟩ := hc.specializingMap hzy
  have hxx : x' ≠ x := fun e => hne (by rw [e, hx])
  exact hz (by rw [hX x' x hx'x hxx, hη])

/-- On a scheme where every proper generization is generic, every local ring
has Krull dimension at most one. -/
lemma krullDimLE_one_of_curveLike {P : Scheme.{u}} [IrreducibleSpace P] (hP : CurveLike P)
    (y : P) : Ring.KrullDimLE 1 (P.presheaf.stalk y) := by
  have inj : Function.Injective (P.fromSpecStalk y) := (P.fromSpecStalk y).isEmbedding.injective
  refine Ring.KrullDimLE.mk₁ fun I hI => ?_
  by_cases hIm : I = maximalIdeal _
  · exact Or.inr (hIm ▸ maximalIdeal.isMaximal _)
  · left
    have hs : P.fromSpecStalk y ⟨I, hI⟩ ⤳ y := by
      have : P.fromSpecStalk y ⟨I, hI⟩ ∈ Set.range (P.fromSpecStalk y) := ⟨_, rfl⟩
      rw [Scheme.range_fromSpecStalk] at this; exact this
    have hne : P.fromSpecStalk y ⟨I, hI⟩ ≠ y := fun e =>
      hIm (congrArg PrimeSpectrum.asIdeal (inj (e.trans Scheme.fromSpecStalk_closedPoint.symm)))
    have hη := hP _ _ hs hne
    refine ⟨⟨hI, bot_le⟩, fun J hJ hJI => ?_⟩
    have hJs : P.fromSpecStalk y ⟨J, hJ.1⟩ ⤳ P.fromSpecStalk y ⟨I, hI⟩ :=
      ((PrimeSpectrum.le_iff_specializes ⟨J, hJ.1⟩ ⟨I, hI⟩).mp hJI).map
        (P.fromSpecStalk y).continuous
    rw [hη] at hJs
    have := eq_genericPoint_of_specializes hJs
    rw [← hη] at this
    exact (congrArg PrimeSpectrum.asIdeal (inj this)).ge

/-- Standard, not formalised; a hypothesis only of
`smoothProperCurveModelUniqueness_of_regular`, which no endpoint uses. A scheme
smooth over a field is regular: every local ring is a regular local ring
(Mathlib's `IsRegularLocalRing`, Stacks 00KU). Stacks 056S (Lemma 33.25.3):
"Let X → Spec(k) be a smooth morphism where k is a field. Then X is a regular
scheme." Stated here only for algebraically closed `k`. -/
def SmoothOverAlgClosedFieldRegular : Prop :=
  ∀ (k : Type) [Field k] [IsAlgClosed k] (P : Scheme.{0}) (p : P ⟶ Spec (.of k)) [Smooth p]
    (y : P), IsRegularLocalRing (P.presheaf.stalk y)

theorem smoothProperCurveModelUniqueness_of_regular (regular : SmoothOverAlgClosedFieldRegular) :
    Ree.DefiningField.PrymModel.SmoothProperCurveModelUniqueness := by
  intro k L _ _ _ _ _ _ _ U P i _ j _ p _ _ hi hj hcomm
  let X := Ree.DefiningField.PrymModel.compactCurve k L
  let sX : X ⟶ Spec (.of k) :=
    Ree.DefiningField.PrymModel.cover k L ≫ Ree.InfinityChart.RationalBase.structureMap
  haveI : IsProper sX := Ree.DefiningField.PrymModel.compactCurve_proper k L
  haveI hXI : IsIntegral X := inferInstance
  have hXded (x : X) : IsDedekindDomain (X.presheaf.stalk x) :=
    compactCurve_stalk_isDedekindDomain k L x
  haveI : Nonempty U := hi.nonempty_iff.mpr inferInstance
  haveI : IrreducibleSpace U := by
    refine (irreducibleSpace_def U).mpr ⟨Set.univ_nonempty, ?_⟩
    simpa using (PreirreducibleSpace.isPreirreducible_univ (X := X)).preimage i.isOpenEmbedding
  haveI : IrreducibleSpace P := by
    have h1 : IsIrreducible (Set.range j) := by
      rw [← Set.image_univ]
      exact (IrreducibleSpace.isIrreducible_univ U).image j j.continuous.continuousOn
    refine (irreducibleSpace_def P).mpr ?_
    rw [Set.top_eq_univ, ← hj.closure_eq]
    exact h1.closure
  have exP : ValuativeCriterion.Existence p := by
    have h : (ValuativeCriterion.Existence ⊓ @QuasiCompact) p := by
      rw [← UniversallyClosed.eq_valuativeCriterion]; infer_instance
    exact h.1
  have exX : ValuativeCriterion.Existence sX := by
    have h : (ValuativeCriterion.Existence ⊓ @QuasiCompact) sX := by
      rw [← UniversallyClosed.eq_valuativeCriterion]; infer_instance
    exact h.1
  -- the extension X ⟶ P (no hypothesis on P beyond properness)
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
  have hPc : CurveLike P := curveLike_of_isClosedMap' g hgc hgs hgη hXc
  -- local rings of P: regular of dimension ≤ 1
  have hPloc (y : P) : IsDomain (P.presheaf.stalk y) ∧
      (maximalIdeal (P.presheaf.stalk y)).IsPrincipal := by
    haveI := regular k P p y
    haveI := krullDimLE_one_of_curveLike hPc y
    exact isDomain_and_isPrincipal_of_regular
  haveI : ∀ y : P, IsDomain (P.presheaf.stalk y) := fun y => (hPloc y).1
  haveI : IsReduced P := isReduced_of_isReduced_stalk P
  haveI : IsIntegral P := isIntegral_of_irreducibleSpace_of_isReduced P
  haveI : IsLocallyNoetherian P := LocallyOfFiniteType.isLocallyNoetherian p
  -- the extension P ⟶ X
  obtain ⟨h, hVh, hhX⟩ := exists_extension p sX exX j.opensRange
    ⟨j (Classical.arbitrary U), ⟨_, rfl⟩⟩ (j.isoOpensRange.inv ≫ i)
    (by rw [Category.assoc, hcomm, ← Category.assoc, Scheme.Hom.isoOpensRange_inv_comp])
    (fun y _ => ((tfae_of_isNoetherianRing_of_isLocalRing_of_isDomain
        (R := P.presheaf.stalk y)).out 4 1).mp (hPloc y).2)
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

#print axioms Full.CurveModel.smoothProperCurveModelUniqueness_of_regular
#print axioms Full.CurveModel.isDomain_and_isPrincipal_of_regular
