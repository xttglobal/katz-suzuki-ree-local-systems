/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Full.CurveModel.RegularCurve
import Full.CurveModel.GenericStalk

/-! Unconditional proof of `SmoothProperCurveModelUniqueness`.

Normality of `P` is not assumed. At each point `y` of `P` the cotangent space
embeds into the fibre of `Ω_{P/k}` (smoothness of `P` and of the residue field
over the perfect field `k`), whose rank equals the rank at the generic point,
where the local ring is `k`-isomorphic to `L` and `Ω_{L/k}` is a line. So the
maximal ideal is principal; since `y` has a proper generization the local ring
is a domain, hence a discrete valuation ring. -/
noncomputable section
namespace Full.CurveModel
open CategoryTheory AlgebraicGeometry IsLocalRing
universe u

/-- A noetherian local ring with principal maximal ideal and a prime other than
the maximal ideal is a domain. -/
theorem isDomain_of_isPrincipal_of_prime_ne {R : Type u} [CommRing R] [IsLocalRing R]
    [IsNoetherianRing R] (hm : (maximalIdeal R).IsPrincipal) (q : Ideal R) (hq : q.IsPrime)
    (hqm : q ≠ maximalIdeal R) : IsDomain R := by
  obtain ⟨t, ht⟩ := hm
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
  exact IsDomain.of_bot_isPrime R

theorem smooth_stalk_free {k : Type u} [Field k] {P : Scheme.{u}} (p : P ⟶ Spec (.of k))
    [Smooth p] (z : P) :
    letI := (stalkRingHom p z).toAlgebra
    Module.Free (P.presheaf.stalk z) Ω[P.presheaf.stalk z⁄k] := by
  obtain ⟨_, ⟨V, hV, rfl⟩, hzV, -⟩ :=
    P.isBasis_affineOpens.exists_subset_of_mem_open (Set.mem_univ z) isOpen_univ
  exact (smooth_stalk_data p V hV z hzV).2.2.1

theorem smoothProperCurveModelUniqueness :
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
  haveI : IsLocallyNoetherian P := LocallyOfFiniteType.isLocallyNoetherian p
  have exP : ValuativeCriterion.Existence p := by
    have h : (ValuativeCriterion.Existence ⊓ @QuasiCompact) p := by
      rw [← UniversallyClosed.eq_valuativeCriterion]; infer_instance
    exact h.1
  have exX : ValuativeCriterion.Existence sX := by
    have h : (ValuativeCriterion.Existence ⊓ @QuasiCompact) sX := by
      rw [← UniversallyClosed.eq_valuativeCriterion]; infer_instance
    exact h.1
  -- the extension X ⟶ P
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
  -- local rings of P
  let η := j (genericPoint U)
  have hηgen : η = genericPoint P := genericPoint_eq_of_isOpenImmersion j
  have hrank : (letI := (stalkRingHom p η).toAlgebra
      Module.finrank (P.presheaf.stalk η) Ω[P.presheaf.stalk η⁄k]) = 1 :=
    generic_finrank_kaehler k L i j p hcomm (smooth_stalk_free p η)
  have hprinc (y : P) : (maximalIdeal (P.presheaf.stalk y)).IsPrincipal := by
    have hs : η ⤳ y := hηgen ▸ (genericPoint_spec P).specializes trivial
    have := finrank_cotangentSpace_le_of_specializes p hs
    rw [hrank] at this
    exact (finrank_cotangentSpace_le_one_iff).mp this
  have hdom (y : P) : IsDomain (P.presheaf.stalk y) := by
    by_cases hy : y = η
    · subst hy
      haveI : IsDomain (X.presheaf.stalk (i (genericPoint U))) := inferInstance
      let e1 := (asIso (j.stalkMap (genericPoint U))).commRingCatIsoToRingEquiv
      let e2 := (asIso (i.stalkMap (genericPoint U))).commRingCatIsoToRingEquiv
      exact Function.Injective.isDomain (e1.trans e2.symm).toRingHom (e1.trans e2.symm).injective
    · have hs : η ⤳ y := hηgen ▸ (genericPoint_spec P).specializes trivial
      have : η ∈ Set.range (P.fromSpecStalk y) := by rw [Scheme.range_fromSpecStalk]; exact hs
      obtain ⟨q, hq⟩ := this
      refine isDomain_of_isPrincipal_of_prime_ne (hprinc y) q.asIdeal q.isPrime fun hqm => hy ?_
      have : q = closedPoint _ := PrimeSpectrum.ext hqm
      rw [← hq, this, Scheme.fromSpecStalk_closedPoint]
  haveI := hdom
  haveI : IsReduced P := isReduced_of_isReduced_stalk P
  haveI : IsIntegral P := isIntegral_of_irreducibleSpace_of_isReduced P
  -- the extension P ⟶ X
  obtain ⟨h, hVh, hhX⟩ := exists_extension p sX exX j.opensRange
    ⟨j (Classical.arbitrary U), ⟨_, rfl⟩⟩ (j.isoOpensRange.inv ≫ i)
    (by rw [Category.assoc, hcomm, ← Category.assoc, Scheme.Hom.isoOpensRange_inv_comp])
    (fun y _ => ((tfae_of_isNoetherianRing_of_isLocalRing_of_isDomain
        (R := P.presheaf.stalk y)).out 4 1).mp (hprinc y))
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

#print axioms Full.CurveModel.smoothProperCurveModelUniqueness
