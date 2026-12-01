/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Ladic.OriginalSuzukiAiryInfinityNativeStalk
import Ladic.NormalizationGlobalFiber
import Mathlib.RingTheory.RamificationInertia.Basic
import Mathlib.RingTheory.Flat.TorsionFree

/-! The inverse-normalization prime belonging to the infinity DVR. The map
is the lift in the original cover's Cartesian square. Its localized ring is
identified with the second DVR through the accepted stalk map, preserving
the original inverse base coordinate. -/
noncomputable section
namespace Suzuki
open Polynomial CategoryTheory CategoryTheory.Limits AlgebraicGeometry
open scoped nonZeroDivisors
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true
variable {K : Type} [Field K] [CharP K 2]

def originalAiryInfinityNormalizationLift (n : ℕ) (a : K) :
    Spec (.of (OriginalAirySecondInfinityLocalRing K n a)) ⟶
      originalAiryNormalInverseScheme n a :=
  (originalAiryNormalGlobalCover_inverse_cartesian n a).lift
    (originalAiryInfinityProperCentre n a)
    (Spec.map (CommRingCat.ofHom (originalAiryInfinityInverseCoordinate n a)))
    (originalAiryInfinityProperCentre_cover n a)

theorem originalAiryInfinityNormalizationLift_global (n : ℕ) (a : K) :
    originalAiryInfinityNormalizationLift n a ≫ originalAiryNormalInverseToGlobal n a =
      originalAiryInfinityProperCentre n a :=
  (originalAiryNormalGlobalCover_inverse_cartesian n a).lift_fst _ _ _

theorem originalAiryInfinityNormalizationLift_base (n : ℕ) (a : K) :
    originalAiryInfinityNormalizationLift n a ≫ originalAiryNormalInverseCoverMap n a =
      Spec.map (CommRingCat.ofHom (originalAiryInfinityInverseCoordinate n a)) :=
  (originalAiryNormalGlobalCover_inverse_cartesian n a).lift_snd _ _ _

def originalAiryInfinityNormalizationHom (n : ℕ) (a : K) :
    OriginalAiryIntrinsicInverseNormalization n a →+*
      OriginalAirySecondInfinityLocalRing K n a :=
  (Spec.preimage (originalAiryInfinityNormalizationLift n a)).hom

theorem originalAiryInfinityNormalizationHom_spec (n : ℕ) (a : K) :
    Spec.map (CommRingCat.ofHom (originalAiryInfinityNormalizationHom n a)) =
      originalAiryInfinityNormalizationLift n a := Spec.map_preimage _

theorem originalAiryInfinityNormalizationHom_base (n : ℕ) (a : K) :
    (originalAiryInfinityNormalizationHom n a).comp
      (algebraMap K[X] (OriginalAiryIntrinsicInverseNormalization n a)) =
      originalAiryInfinityInverseCoordinate n a := by
  have hs := originalAiryInfinityNormalizationLift_base n a
  rw [← originalAiryInfinityNormalizationHom_spec] at hs
  change Spec.map (CommRingCat.ofHom (originalAiryInfinityNormalizationHom n a)) ≫
    Spec.map (CommRingCat.ofHom
      (algebraMap K[X] (OriginalAiryIntrinsicInverseNormalization n a))) = _ at hs
  rw [← Spec.map_comp] at hs
  exact congrArg CommRingCat.Hom.hom (Spec.map_injective hs)

def originalAiryInfinityNormalizationPrime (n : ℕ) (a : K) :
    PrimeSpectrum (OriginalAiryIntrinsicInverseNormalization n a) :=
  Spec.map (CommRingCat.ofHom (originalAiryInfinityNormalizationHom n a))
    (IsLocalRing.closedPoint (OriginalAirySecondInfinityLocalRing K n a))

theorem originalAiryInfinityNormalizationPrime_global (n : ℕ) (a : K) :
    originalAiryNormalInverseToGlobal n a (originalAiryInfinityNormalizationPrime n a) =
      originalAiryInfinityProperCentre n a
        (IsLocalRing.closedPoint (OriginalAirySecondInfinityLocalRing K n a)) := by
  have hh := (congrArg (fun z => z ≫ originalAiryNormalInverseToGlobal n a)
    (originalAiryInfinityNormalizationHom_spec n a)).trans
      (originalAiryInfinityNormalizationLift_global n a)
  exact congrArg (fun f : Spec (.of (OriginalAirySecondInfinityLocalRing K n a)) ⟶
    originalAiryNormalGlobalScheme n a =>
      f (IsLocalRing.closedPoint (OriginalAirySecondInfinityLocalRing K n a))) hh

def originalAiryInfinityNormalizationLocalEquiv (n : ℕ) (a : K) :
    Localization.AtPrime (originalAiryInfinityNormalizationPrime n a).asIdeal ≃+*
      OriginalAirySecondInfinityLocalRing K n a := by
  let N : Type := OriginalAiryIntrinsicInverseNormalization n a
  let R : Type := OriginalAirySecondInfinityLocalRing K n a
  let θ := originalAiryInfinityNormalizationHom n a
  let l : Spec (.of R) ⟶ Spec (.of N) := Spec.map (CommRingCat.ofHom θ)
  let k := originalAiryNormalInverseToGlobal (K := K) n a
  let q : Spec (.of N) := originalAiryInfinityNormalizationPrime n a
  let f := Scheme.stalkClosedPointTo l
  letI : IsOpenImmersion k := originalAiryNormalInverseToGlobal_open n a
  letI : IsIso (k.stalkMap q) := inferInstance
  have hl : l ≫ k = originalAiryInfinityProperCentre n a :=
    (congrArg (fun z => z ≫ k) (originalAiryInfinityNormalizationHom_spec n a)).trans
      (originalAiryInfinityNormalizationLift_global n a)
  haveI : IsIso (Scheme.stalkClosedPointTo (l ≫ k)) := by
    rw [hl]
    exact (ConcreteCategory.isIso_iff_bijective _).mpr
      (originalAiryInfinityNativeStalk_bijective n a)
  haveI : IsIso (k.stalkMap q ≫ f) := by
    exact (Scheme.stalkClosedPointTo_comp l k) ▸
      (inferInstance : IsIso (Scheme.stalkClosedPointTo (l ≫ k)))
  letI : IsIso f := IsIso.of_isIso_comp_left (k.stalkMap q) f
  exact ((Spec.stalkIso (.of N) q).symm ≪≫ asIso f).commRingCatIsoToRingEquiv

theorem originalAiryInfinityNormalizationLocalEquiv_coefficient (n : ℕ) (a : K)
    (z : OriginalAiryIntrinsicInverseNormalization n a) :
    originalAiryInfinityNormalizationLocalEquiv n a
      (algebraMap (OriginalAiryIntrinsicInverseNormalization n a)
        (Localization.AtPrime (originalAiryInfinityNormalizationPrime n a).asIdeal) z) =
      originalAiryInfinityNormalizationHom n a z := by
  let N : Type := OriginalAiryIntrinsicInverseNormalization n a
  let R : Type := OriginalAirySecondInfinityLocalRing K n a
  let θ := originalAiryInfinityNormalizationHom n a
  let q : PrimeSpectrum (.of N : CommRingCat) := originalAiryInfinityNormalizationPrime n a
  have hh : CommRingCat.ofHom (algebraMap N (Localization.AtPrime q.asIdeal)) ≫
      (Spec.stalkIso (.of N) q).inv ≫
        Scheme.stalkClosedPointTo (Spec.map (CommRingCat.ofHom θ)) =
      CommRingCat.ofHom θ := by
    calc
      _ = (Scheme.ΓSpecIso (.of N)).inv ≫
          (Spec (.of N)).presheaf.germ ⊤ q trivial ≫
            Scheme.stalkClosedPointTo (Spec.map (CommRingCat.ofHom θ)) :=
        Spec.algebraMap_stalkIso_inv_assoc q _
      _ = (Scheme.ΓSpecIso (.of N)).inv ≫
          (Scheme.ΓSpecIso (.of N)).hom ≫ CommRingCat.ofHom θ :=
        congrArg (fun h => (Scheme.ΓSpecIso (.of N)).inv ≫ h)
          (Scheme.germ_stalkClosedPointTo_Spec (CommRingCat.ofHom θ))
      _ = _ := Iso.inv_hom_id_assoc _ _
  exact RingHom.congr_fun (congrArg CommRingCat.Hom.hom hh) z

theorem originalAiryInfinityNormalizationLocalEquiv_base (n : ℕ) (a : K) (p : K[X]) :
    originalAiryInfinityNormalizationLocalEquiv n a
      (algebraMap K[X]
        (Localization.AtPrime (originalAiryInfinityNormalizationPrime n a).asIdeal) p) =
      originalAiryInfinityInverseCoordinate n a p := by
  let N : Type := OriginalAiryIntrinsicInverseNormalization n a
  let S : Type := Localization.AtPrime (originalAiryInfinityNormalizationPrime n a).asIdeal
  exact (congrArg (originalAiryInfinityNormalizationLocalEquiv n a)
    (IsScalarTower.algebraMap_apply K[X] N S p)).trans
      ((originalAiryInfinityNormalizationLocalEquiv_coefficient n a (algebraMap K[X] N p)).trans
        (RingHom.congr_fun (originalAiryInfinityNormalizationHom_base n a) p))

theorem originalAiryIntrinsicInverseNormalization_rank (n : ℕ) (a : K) :
    Module.finrank K[X] (OriginalAiryIntrinsicInverseNormalization n a) = 4 := by
  let A : Type := OriginalAiryInverseMonicAlgebra n a
  let F : Type := FractionRing A
  let N : Type := OriginalAiryIntrinsicInverseNormalization n a
  let k : Type := FractionRing K[X]
  letI : Module.Free K[X] A := (originalAiryInverseMonicAlgebra_free_rank n a).1
  letI : Algebra k F := FractionRing.liftAlgebra K[X] F
  letI : FiniteDimensional k F := inferInstance
  letI : IsFractionRing N F := integralClosure.isFractionRing_of_finite_extension k F
  have hA : Module.finrank k F = Module.finrank K[X] A :=
    Algebra.IsAlgebraic.finrank_of_isFractionRing K[X] k A F
  have hN : Module.finrank k F = Module.finrank K[X] N :=
    Algebra.IsAlgebraic.finrank_of_isFractionRing K[X] k N F
  exact hN.symm.trans (hA.trans (originalAiryInverseMonicAlgebra_free_rank n a).2)

theorem originalAiryInfinityNormalizationPrime_under (n : ℕ) (a : K) :
    (originalAiryInfinityNormalizationPrime n a).asIdeal.under K[X] =
      (originalAiryBaseInfinityCoordinatePoint (K := K)).asIdeal := by
  let R : Type := OriginalAirySecondInfinityLocalRing K n a
  let N : Type := OriginalAiryIntrinsicInverseNormalization n a
  let q := originalAiryInfinityNormalizationPrime n a
  have hp : (originalAiryBaseInfinityCoordinatePoint (K := K)).asIdeal.IsMaximal :=
    RingHom.ker_isMaximal_of_surjective (Polynomial.evalRingHom (0 : K))
      (fun c => ⟨C c, Polynomial.eval_C⟩)
  have hX : (X : K[X]) ∈ q.asIdeal.under K[X] := by
    change originalAiryInfinityNormalizationHom n a (algebraMap K[X] N X) ∈
      IsLocalRing.maximalIdeal R
    have he : originalAiryInfinityNormalizationHom n a (algebraMap K[X] N X) =
        originalAiryInfinityInverseCoordinate n a X :=
      RingHom.congr_fun (originalAiryInfinityNormalizationHom_base n a) X
    rw [he]
    change (X : K[X]).eval₂ (algebraMap K R) (originalAirySecondInfinityLocalT n a) ∈ _
    rw [Polynomial.eval₂_X]
    apply (IsLocalRing.mem_maximalIdeal _).mpr
    intro hu
    have hv := IsDiscreteValuationRing.addVal_eq_zero_iff.mpr hu
    rw [originalAirySecondInfinityLocalT_value] at hv
    norm_num at hv
  have hle : (originalAiryBaseInfinityCoordinatePoint (K := K)).asIdeal ≤ q.asIdeal.under K[X] := by
    change RingHom.ker (Polynomial.evalRingHom (0 : K)) ≤ _
    rw [Polynomial.ker_evalRingHom, Polynomial.C_0, sub_zero]
    exact Ideal.span_le.mpr (Set.singleton_subset_iff.mpr hX)
  have hq : (q.asIdeal.under K[X]).IsPrime := inferInstance
  exact (hp.eq_of_le hq.ne_top hle).symm

theorem originalAirySecondInfinityLocalT_span (n : ℕ) (a : K) :
    Ideal.span {originalAirySecondInfinityLocalT n a} =
      IsLocalRing.maximalIdeal (OriginalAirySecondInfinityLocalRing K n a) ^ 4 := by
  let R := OriginalAirySecondInfinityLocalRing K n a
  obtain ⟨π, hπ⟩ := IsDiscreteValuationRing.exists_irreducible R
  have ha : Associated (originalAirySecondInfinityLocalT n a) (π ^ 4) :=
    (IsDiscreteValuationRing.addVal_eq_iff_associated _ _).mp
      ((originalAirySecondInfinityLocalT_value n a).trans (hπ.addVal_pow 4).symm)
  rw [Ideal.span_singleton_eq_span_singleton.mpr ha,
    ← Ideal.span_singleton_pow, hπ.maximalIdeal_eq]

theorem originalAiryInfinityNormalizationPrime_ramification (n : ℕ) (a : K) :
    (originalAiryInfinityNormalizationPrime n a).asIdeal.ramificationIdx K[X] = 4 := by
  let q := originalAiryInfinityNormalizationPrime n a
  let S : Type := Localization.AtPrime q.asIdeal
  let R : Type := OriginalAirySecondInfinityLocalRing K n a
  letI : CommRing S := inferInstanceAs (CommRing (Localization.AtPrime q.asIdeal))
  letI : CommRing R := inferInstanceAs (CommRing (OriginalAirySecondInfinityLocalRing K n a))
  letI : HasQuotient S (Ideal S) := Ideal.instHasQuotient
  letI : HasQuotient R (Ideal R) := Ideal.instHasQuotient
  let p := (originalAiryBaseInfinityCoordinatePoint (K := K)).asIdeal
  let E := originalAiryInfinityNormalizationLocalEquiv (K := K) n a
  letI : Algebra S R := E.toRingHom.toAlgebra
  letI : Module S R := Algebra.toModule
  letI : SMul S R := Algebra.toSMul
  let e : S ≃ₐ[S] R := AlgEquiv.ofBijective (Algebra.ofId S R) E.bijective
  let I : Ideal S := p.map (algebraMap K[X] S)
  let J : Ideal R := Ideal.span {originalAirySecondInfinityLocalT n a}
  have hi : I.map e.toRingHom = J := by
    change ((RingHom.ker (Polynomial.evalRingHom (0 : K))).map (algebraMap K[X] S)).map
      e.toRingHom = J
    rw [Polynomial.ker_evalRingHom, Polynomial.C_0, sub_zero,
      Ideal.map_span, Set.image_singleton, Ideal.map_span, Set.image_singleton]
    apply congrArg (fun z : R => Ideal.span ({z} : Set R))
    exact (originalAiryInfinityNormalizationLocalEquiv_base n a X).trans
      (Polynomial.eval₂_X (algebraMap K R) (originalAirySecondInfinityLocalT n a))
  let Q : (S ⧸ I) ≃ₐ[S] (R ⧸ J) :=
    Ideal.quotientEquivAlg I J e hi.symm
  have hl : Module.length S (S ⧸ I) = Module.length R (R ⧸ J) :=
    Q.toLinearEquiv.length_eq.trans
      (Module.length_eq_of_surjective (S := S) (R := R) (M := R ⧸ J) E.surjective)
  have hJ : J = IsLocalRing.maximalIdeal R ^ 4 := originalAirySecondInfinityLocalT_span n a
  rw [Ideal.ramificationIdx_def]
  change (Module.length S (S ⧸ (q.asIdeal.under K[X]).map (algebraMap K[X] S))).toNat = 4
  rw [originalAiryInfinityNormalizationPrime_under]
  change (Module.length S (S ⧸ I)).toNat = 4
  rw [hl, hJ, IsDiscreteValuationRing.length_quotient_pow_maximalIdeal, ENat.toNat_coe]

theorem originalAiryInfinityNormalization_primesOver_unique (n : ℕ) (a : K)
    (Q : (originalAiryBaseInfinityCoordinatePoint (K := K)).asIdeal.primesOver
      (OriginalAiryIntrinsicInverseNormalization n a)) :
    Q.val = (originalAiryInfinityNormalizationPrime n a).asIdeal := by
  classical
  let N : Type := OriginalAiryIntrinsicInverseNormalization n a
  let p := (originalAiryBaseInfinityCoordinatePoint (K := K)).asIdeal
  let q := originalAiryInfinityNormalizationPrime n a
  letI : p.IsPrime := (originalAiryBaseInfinityCoordinatePoint (K := K)).isPrime
  let A : Type := OriginalAiryInverseMonicAlgebra n a
  letI : Module.Free K[X] A := (originalAiryInverseMonicAlgebra_free_rank n a).1
  letI : Module.IsTorsionFree K[X] (FractionRing A) := inferInstance
  let ι : N →ₗ[K[X]] FractionRing A := (integralClosure K[X] (FractionRing A)).val.toLinearMap
  letI : Module.IsTorsionFree K[X] N := Function.Injective.moduleIsTorsionFree ι Subtype.val_injective
    (fun r z => ι.map_smul r z)
  letI : Module.Flat K[X] N := inferInstance
  letI : Fintype (p.primesOver N) := (Algebra.QuasiFinite.finite_primesOver (S := N) p).fintype
  let q₀ : p.primesOver N := ⟨q.asIdeal, q.isPrime,
    ⟨(originalAiryInfinityNormalizationPrime_under n a).symm⟩⟩
  let w : p.primesOver N → ℕ := fun r => r.val.ramificationIdx K[X] * r.val.inertiaDeg K[X]
  have hsum : ∑ r : p.primesOver N, w r = 4 :=
    (Ideal.sum_ramification_inertia_eq_finrank p N).trans
      (originalAiryIntrinsicInverseNormalization_rank n a)
  have hq : 4 ≤ w q₀ := by
    dsimp only [w, q₀]
    rw [originalAiryInfinityNormalizationPrime_ramification]
    have hi := Ideal.inertiaDeg_pos q.asIdeal K[X]
    omega
  have hpos (r : p.primesOver N) : 0 < w r := by
    letI := r.property.1
    exact Nat.mul_pos (Ideal.ramificationIdx_pos r.val K[X]) (Ideal.inertiaDeg_pos r.val K[X])
  have hQ : Q = q₀ := by
    by_contra hne
    have hpair : w Q + w q₀ ≤ ∑ r : p.primesOver N, w r := by
      have hs : ({Q, q₀} : Finset (p.primesOver N)) ⊆ Finset.univ := Finset.subset_univ _
      have hh := Finset.sum_le_sum_of_subset_of_nonneg hs (fun r _ _ => Nat.zero_le (w r))
      exact (Finset.sum_pair hne).symm.trans_le hh
    have := hpos Q
    omega
  exact congrArg Subtype.val hQ

theorem originalAiryNormalGlobal_infinityFibre_unique (n : ℕ) (a : K)
    (x : originalAiryNormalGlobalScheme n a)
    (hx : originalAiryNormalGlobalCoverMap n a x = originalAiryBaseInfinityPoint (K := K)) :
    x = originalAiryInfinityProperCentre n a
      (IsLocalRing.closedPoint (OriginalAirySecondInfinityLocalRing K n a)) := by
  let f := originalAiryNormalGlobalCoverMap (K := K) n a
  let j := OriginalAiryReciprocalBase.affine (K := K)
  let k := originalAiryNormalInverseToGlobal (K := K) n a
  let hp := originalAiryNormalGlobalCover_inverse_cartesian (K := K) n a
  letI : IsOpenImmersion j := inferInstance
  letI : IsOpenImmersion k := originalAiryNormalInverseToGlobal_open n a
  have hs : k ≫ f = originalAiryNormalInverseCoverMap n a ≫ j := hp.w
  have hr (y : originalAiryNormalGlobalScheme n a) :
      (∃ q, k q = y) ↔ ∃ v, j v = f y := by
    have he : hp.isoPullback.symm.inv ≫ pullback.fst f j = k := hp.isoPullback_hom_fst
    exact he ▸ Ladic.normalizationChart_mem_range f j hp.isoPullback.symm y
  let E := Ladic.normalizationFiberEquiv f j k hs hr
    (originalAiryBaseInfinityCoordinatePoint (K := K))
  let Q := E.symm ⟨x, hx⟩
  have hQ := originalAiryInfinityNormalization_primesOver_unique n a Q
  have hpoint : (⟨Q.val, Q.property.1⟩ : PrimeSpectrum
      (OriginalAiryIntrinsicInverseNormalization n a)) = originalAiryInfinityNormalizationPrime n a :=
    PrimeSpectrum.ext hQ
  have hx' := congrArg Subtype.val (E.apply_symm_apply ⟨x, hx⟩)
  change k ⟨Q.val, Q.property.1⟩ = x at hx'
  exact hx'.symm.trans ((congrArg k hpoint).trans
    (originalAiryInfinityNormalizationPrime_global n a))

theorem originalAiryNormalGlobal_affine_or_infinity (n : ℕ) (a : K)
    (x : originalAiryNormalGlobalScheme n a) :
    (∃ y, originalAiryNormalAffineToGlobal n a y = x) ∨
      x = originalAiryInfinityProperCentre n a
        (IsLocalRing.closedPoint (OriginalAirySecondInfinityLocalRing K n a)) := by
  classical
  let N := OriginalAiryIntrinsicInverseNormalization n a
  let B := OriginalAiryLaurentAlgebra n a
  let f := originalAiryLaurentToNormalInverse (K := K) n a
  let g := originalAiryLaurentToAffine (K := K) n a
  obtain (⟨q, hq⟩ | ⟨y, hy⟩) := Ladic.binaryGluing_jointly_surjective f g x
  · by_cases ht : algebraMap K[X] N X ∈ q.asIdeal
    · right
      apply originalAiryNormalGlobal_infinityFibre_unique
      let p := PrimeSpectrum.comap (algebraMap K[X] N) q
      have hle : (originalAiryBaseInfinityCoordinatePoint (K := K)).asIdeal ≤ p.asIdeal := by
        change RingHom.ker (Polynomial.evalRingHom (0 : K)) ≤ _
        rw [Polynomial.ker_evalRingHom, Polynomial.C_0, sub_zero]
        exact Ideal.span_le.mpr (Set.singleton_subset_iff.mpr ht)
      have hm : (originalAiryBaseInfinityCoordinatePoint (K := K)).asIdeal.IsMaximal :=
        RingHom.ker_isMaximal_of_surjective (Polynomial.evalRingHom (0 : K))
          (fun c => ⟨C c, Polynomial.eval_C⟩)
      have hp : p = originalAiryBaseInfinityCoordinatePoint (K := K) :=
        PrimeSpectrum.ext (hm.eq_of_le p.isPrime.ne_top hle).symm
      have hs := congrArg (fun h : originalAiryNormalInverseScheme n a ⟶
        OriginalAiryReciprocalBase.base => h q)
        (originalAiryNormalGlobalCover_inverse_cartesian n a).w
      change originalAiryNormalGlobalCoverMap n a
        (originalAiryNormalInverseToGlobal n a q) = OriginalAiryReciprocalBase.affine p at hs
      exact (congrArg (originalAiryNormalGlobalCoverMap n a) hq).symm.trans
        (hs.trans (congrArg OriginalAiryReciprocalBase.affine hp))
    · left
      have hr : q ∈ Set.range (PrimeSpectrum.comap (algebraMap N B)) :=
        (PrimeSpectrum.localization_away_comap_range B (algebraMap K[X] N X)).ge ht
      obtain ⟨z, hz⟩ := hr
      refine ⟨g z, ?_⟩
      have hg := congrArg (fun h : originalAiryLaurentScheme n a ⟶
        originalAiryNormalGlobalScheme n a => h z) (pushout.condition (f := f) (g := g))
      change originalAiryNormalInverseToGlobal n a (f z) =
        originalAiryNormalAffineToGlobal n a (g z) at hg
      have hf : f z = q := hz
      exact hg.symm.trans ((congrArg (originalAiryNormalInverseToGlobal n a) hf).trans hq)
  · exact Or.inl ⟨y, hy⟩

end Suzuki
