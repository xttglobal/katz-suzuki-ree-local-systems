/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Ladic.OriginalSuzukiAiryInfinityPolynomialSmoothChart
import Ladic.OriginalSuzukiAiryInfinityFibreLocation
import Mathlib.RingTheory.Ideal.Quotient.Nilpotent
import Mathlib.RingTheory.Smooth.Basic

/-! Direct infinitesimal lifting on the original nested infinity DVR.
This uses the standard-smooth polynomial chart to lift coordinates, and
nilpotent unit reflection to extend through the two localizations. No
origin-localization equivalence or residue-map injectivity is needed. -/
noncomputable section
namespace Suzuki
open Polynomial IsLocalRing IsDiscreteValuationRing
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true
variable {K : Type} [Field K] [CharP K 2]

private theorem lift_localized_nilpotent
    {A B T : Type} [CommRing A] [CommRing B] [CommRing T]
    [Algebra K A] [Algebra K B] [Algebra A B] [IsScalarTower K A B] [Algebra K T]
    (M : Submonoid A) [IsLocalization M B] (I : Ideal T) (hI : IsNilpotent I)
    (g : A →ₐ[K] T) (f : B →ₐ[K] T ⧸ I)
    (hg : (Ideal.Quotient.mkₐ K I).comp g = f.comp (Algebra.algHom K A B)) :
    ∃ gB : B →ₐ[K] T, gB.comp (Algebra.algHom K A B) = g ∧
      (Ideal.Quotient.mkₐ K I).comp gB = f := by
  have hu (s : M) : IsUnit (g s) := by
    apply hI.isUnit_quotient_mk_iff.mp
    have hs := AlgHom.congr_fun hg (s : A)
    change Ideal.Quotient.mk I (g s) = f (algebraMap A B s) at hs
    rw [hs]
    exact (IsLocalization.map_units B s).map f
  let gB : B →ₐ[K] T := IsLocalization.liftAlgHom (M := M) (S := B) (f := g) hu
  have hb (x : A) : gB (algebraMap A B x) = g x := IsLocalization.lift_eq hu x
  refine ⟨gB, AlgHom.ext hb, ?_⟩
  apply IsLocalization.algHom_ext M
  ext x
  change Ideal.Quotient.mk I (gB (algebraMap A B x)) = f (algebraMap A B x)
  rw [hb]
  exact AlgHom.congr_fun hg x

theorem originalAiryInfinityPolynomialJacobian_native_unit (n : ℕ) (a : K) :
    IsUnit (originalAiryInfinityPolynomialChartToNative n a
      (originalAiryInfinityPolynomialJacobian n a)) := by
  let R := OriginalAirySecondInfinityLocalRing K n a
  let κ := ResidueField R
  let ε : R →+* κ := residue R
  let c : K →+* κ := ε.comp (algebraMap K R)
  have hzero (x : R) (hx : addVal R x ≠ 0) : ε x = 0 := by
    apply (residue_eq_zero_iff x).mpr
    apply (mem_maximalIdeal x).mpr
    intro hu
    exact hx (addVal_eq_zero_iff.mpr hu)
  have ht : ε (originalAirySecondInfinityLocalT n a) = 0 :=
    hzero _ (by rw [originalAirySecondInfinityLocalT_value]; norm_num)
  have hu : ε (originalAirySecondInfinityLocalU n a) = 0 :=
    hzero _ (by rw [originalAirySecondInfinityLocalU_value]; norm_num)
  have hz : ε (originalAirySecondInfinityLocalV n a) = 0 :=
    hzero _ (by rw [addVal_uniformizer (originalAirySecondInfinityLocal_uniformizer n a)]; norm_num)
  have hp : ε.comp (originalAiryInfinityPolynomialToNative n a) =
      c.comp (originalAiryInfinityPolynomialOrigin (K := K)) := by
    apply MvPolynomial.ringHom_ext
    · intro b
      change ε (originalAiryInfinityPolynomialToNative n a (MvPolynomial.C b)) =
        c (originalAiryInfinityPolynomialOrigin (MvPolynomial.C b))
      have ho : originalAiryInfinityPolynomialOrigin (MvPolynomial.C b) = b :=
        MvPolynomial.eval₂Hom_C _ _ _
      calc
        _ = ε (algebraMap K R b) := congrArg ε (originalAiryInfinityPolynomialToNative_C n a b)
        _ = c b := rfl
        _ = _ := congrArg c ho.symm
    · intro i
      rw [RingHom.comp_apply, originalAiryInfinityPolynomialToNative_X,
        RingHom.comp_apply, originalAiryInfinityPolynomialOrigin, MvPolynomial.eval₂Hom_X', map_zero]
      change ε (originalAiryInfinityPolynomialNativeCoordinates n a i) = 0
      have hi : i = 0 ∨ i = 1 ∨ i = 2 := by omega
      rcases hi with rfl | rfl | rfl
      · exact ht
      · exact hu
      · exact hz
  have hc : ε.comp (originalAiryInfinityPolynomialChartToNative n a) =
      c.comp (originalAiryInfinityPolynomialChartOrigin n a) := by
    apply Ideal.Quotient.ringHom_ext
    exact hp
  have hδ := DFunLike.congr_fun hc (originalAiryInfinityPolynomialJacobian n a)
  change ε (originalAiryInfinityPolynomialChartToNative n a
    (originalAiryInfinityPolynomialJacobian n a)) = c
      (originalAiryInfinityPolynomialChartOrigin n a (originalAiryInfinityPolynomialJacobian n a)) at hδ
  rw [originalAiryInfinityPolynomialJacobian_origin, map_one] at hδ
  exact (residue_ne_zero_iff_isUnit _).mp (by rw [hδ]; exact one_ne_zero)

def originalAiryInfinityPolynomialChartToNativeAlgHom (n : ℕ) (a : K) :
    OriginalAiryInfinityPolynomialChart n a →ₐ[K] OriginalAirySecondInfinityLocalRing K n a where
  __ := originalAiryInfinityPolynomialChartToNative n a
  commutes' c := by
    change originalAiryInfinityPolynomialToNative n a (MvPolynomial.C c) = _
    exact originalAiryInfinityPolynomialToNative_C n a c

def originalAiryInfinitySmoothChartToNative (n : ℕ) (a : K) :
    OriginalAiryInfinitySmoothChart n a →ₐ[K] OriginalAirySecondInfinityLocalRing K n a :=
  IsLocalization.Away.liftAlgHom (S := OriginalAiryInfinitySmoothChart n a)
    (f := originalAiryInfinityPolynomialChartToNativeAlgHom n a)
    (originalAiryInfinityPolynomialJacobian n a) (originalAiryInfinityPolynomialJacobian_native_unit n a)

theorem originalAiryInfinitySmoothChartToNative_base (n : ℕ) (a : K)
    (x : OriginalAiryInfinityPolynomialChart n a) :
    originalAiryInfinitySmoothChartToNative n a
      (algebraMap (OriginalAiryInfinityPolynomialChart n a) (OriginalAiryInfinitySmoothChart n a) x) =
      originalAiryInfinityPolynomialChartToNative n a x :=
  IsLocalization.Away.lift_eq (S := OriginalAiryInfinitySmoothChart n a)
    (originalAiryInfinityPolynomialJacobian n a)
    (originalAiryInfinityPolynomialJacobian_native_unit n a) x

theorem originalAirySecondInfinityLocalRing_formallySmooth_direct (n : ℕ) (a : K) :
    Algebra.FormallySmooth K (OriginalAirySecondInfinityLocalRing K n a) := by
  apply Algebra.FormallySmooth.iff_comp_surjective.mpr
  intro T _ _ I hI f
  let A₁ := OriginalAiryFirstInfinityAlgebra K n
  let R₁ := OriginalAiryFirstInfinityLocalRing K n
  let A₂ := OriginalAirySecondInfinityAlgebra K n a
  let R₂ := OriginalAirySecondInfinityLocalRing K n a
  let C₀ := OriginalAiryInfinityPolynomialChart n a
  let S := OriginalAiryInfinitySmoothChart n a
  let π : T →ₐ[K] T ⧸ I := Ideal.Quotient.mkₐ K I
  have hnil : IsNilpotent I := ⟨2, hI⟩
  let α : S →ₐ[K] R₂ := originalAiryInfinitySmoothChartToNative n a
  let g : S →ₐ[K] T := Algebra.FormallySmooth.lift I hnil (f.comp α)
  have hg : π.comp g = f.comp α := Algebra.FormallySmooth.comp_lift I hnil (f.comp α)
  let β : C₀ →ₐ[K] T := g.comp (Algebra.algHom K C₀ S)
  let η : MvPolynomial (Fin 3) K →ₐ[K] T :=
    β.comp (Ideal.Quotient.mkₐ K (Ideal.span (Set.range (originalAiryInfinityPolynomialRelation n a))))
  let t : T := η (MvPolynomial.X 0)
  let u : T := η (MvPolynomial.X 1)
  let z : T := η (MvPolynomial.X 2)
  have hβ (x : C₀) : π (β x) = f (originalAiryInfinityPolynomialChartToNative n a x) :=
    (AlgHom.congr_fun hg (algebraMap C₀ S x)).trans
      (congrArg f (originalAiryInfinitySmoothChartToNative_base n a x))
  have hη (x : MvPolynomial (Fin 3) K) : π (η x) = f (originalAiryInfinityPolynomialToNative n a x) :=
    hβ (Ideal.Quotient.mk _ x)
  have ht : π t = f (originalAirySecondInfinityLocalT n a) := by
    have hn : originalAiryInfinityPolynomialToNative n a (MvPolynomial.X 0) =
        originalAirySecondInfinityLocalT n a :=
      (originalAiryInfinityPolynomialToNative_X n a 0).trans rfl
    exact (hη (MvPolynomial.X 0)).trans (congrArg f hn)
  have hu : π u = f (originalAirySecondInfinityLocalU n a) := by
    have hn : originalAiryInfinityPolynomialToNative n a (MvPolynomial.X 1) =
        originalAirySecondInfinityLocalU n a :=
      (originalAiryInfinityPolynomialToNative_X n a 1).trans rfl
    exact (hη (MvPolynomial.X 1)).trans (congrArg f hn)
  have hz : π z = f (originalAirySecondInfinityLocalV n a) := by
    have hn : originalAiryInfinityPolynomialToNative n a (MvPolynomial.X 2) =
        originalAirySecondInfinityLocalV n a :=
      (originalAiryInfinityPolynomialToNative_X n a 2).trans rfl
    exact (hη (MvPolynomial.X 2)).trans (congrArg f hn)
  have hrel (i : Fin 2) : η (originalAiryInfinityPolynomialRelation n a i) = 0 := by
    have hh : Ideal.Quotient.mk (Ideal.span (Set.range (originalAiryInfinityPolynomialRelation n a)))
        (originalAiryInfinityPolynomialRelation n a i) = 0 :=
      Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.subset_span ⟨i, rfl⟩)
    change β (Ideal.Quotient.mk _ _) = 0
    rw [hh, map_zero]
  have hfirst : u ^ 2 + t ^ originalAiryFirstInfinityWeight n * u - t = 0 := by
    have hh := hrel 0
    change η (MvPolynomial.X 1 ^ 2 + MvPolynomial.X 0 ^ originalAiryFirstInfinityWeight n *
      MvPolynomial.X 1 - MvPolynomial.X 0) = 0 at hh
    simpa only [map_sub, map_add, map_mul, map_pow] using hh
  let g₁ : A₁ →ₐ[K] T := AdjoinRoot.liftAlgHom (originalAiryFirstInfinityPolynomial n)
    (aeval t) u (by
      change eval₂ (aeval t).toRingHom u
        (X ^ 2 + C (X ^ originalAiryFirstInfinityWeight n) * X - C X) = 0
      simp only [eval₂_sub, eval₂_add, eval₂_mul, eval₂_pow, eval₂_X, eval₂_C, map_pow]
      change u ^ 2 + (aeval t) X ^ originalAiryFirstInfinityWeight n * u - (aeval t) X = 0
      rw [aeval_X]
      exact hfirst)
  have g₁T : g₁ (originalAiryFirstInfinityT n) = t := by
    change g₁ (AdjoinRoot.of _ X) = t
    rw [AdjoinRoot.liftAlgHom_of, aeval_X]
  have g₁U : g₁ (originalAiryFirstInfinityU n) = u := AdjoinRoot.liftAlgHom_root _ _ _ _
  let f₁ : R₁ →ₐ[K] T ⧸ I := f.comp (Algebra.algHom K R₁ R₂)
  have h₁ : π.comp g₁ = f₁.comp (Algebra.algHom K A₁ R₁) := by
    apply AdjoinRoot.algHom_ext'
    · apply Polynomial.algHom_ext
      change π (g₁ (originalAiryFirstInfinityT n)) =
        f (algebraMap R₁ R₂ (originalAiryFirstInfinityLocalT n))
      rw [g₁T]
      exact ht
    · change π (g₁ (originalAiryFirstInfinityU n)) =
        f (algebraMap R₁ R₂ (originalAiryFirstInfinityLocalU n))
      rw [g₁U]
      have hU : algebraMap R₁ R₂ (originalAiryFirstInfinityLocalU n) =
          originalAirySecondInfinityLocalU n a := IsScalarTower.algebraMap_apply R₁ A₂ R₂ _
      rw [hU]
      exact hu
  obtain ⟨gR₁, hgR₁, hπR₁⟩ := lift_localized_nilpotent
    (originalAiryFirstInfinityIdeal n).primeCompl I hnil g₁ f₁ h₁
  have gR₁T : gR₁ (originalAiryFirstInfinityLocalT n) = t :=
    (AlgHom.congr_fun hgR₁ (originalAiryFirstInfinityT n)).trans g₁T
  have gR₁U : gR₁ (originalAiryFirstInfinityLocalU n) = u :=
    (AlgHom.congr_fun hgR₁ (originalAiryFirstInfinityU n)).trans g₁U
  have gR₁Q : gR₁ (originalAiryFirstInfinityLocalQ n) =
      η (originalAiryInfinityPolynomialQ n) := by
    unfold originalAiryFirstInfinityLocalQ originalAiryFirstInfinityFactor
    simp only [map_sub, map_one, map_mul, map_pow]
    change 1 - gR₁ (originalAiryFirstInfinityLocalT n) ^
      (originalAiryFirstInfinityWeight n - 1) * gR₁ (originalAiryFirstInfinityLocalU n) = _
    rw [gR₁T, gR₁U]
    simp only [originalAiryInfinityPolynomialQ, map_sub, map_one, map_mul, map_pow]
    rfl
  have gR₁c : gR₁ (originalAirySecondInfinityUnit n a) =
      η (originalAiryInfinityPolynomialUnit n a) := by
    have hc : η (MvPolynomial.C a) = algebraMap K T a := η.commutes a
    have hc' : gR₁ (algebraMap K (OriginalAiryFirstInfinityLocalRing K n) a) =
        algebraMap K T a := gR₁.commutes a
    unfold originalAirySecondInfinityUnit originalAiryInfinityPolynomialUnit
    simp only [map_add, map_mul, map_pow, AlgHom.commutes]
    rw [gR₁U, gR₁Q, hc, hc']
  have hsecond : eval₂ gR₁.toRingHom z (originalAirySecondInfinityPolynomial n a) = 0 := by
    have hh := hrel 1
    change η (MvPolynomial.X 2 ^ 2 + MvPolynomial.X 1 ^ originalAirySecondInfinityWeight n *
      MvPolynomial.X 2 - MvPolynomial.X 1 * originalAiryInfinityPolynomialUnit n a) = 0 at hh
    simp only [map_sub, map_add, map_mul, map_pow] at hh
    change eval₂ gR₁.toRingHom z
      (X ^ 2 + C (originalAiryFirstInfinityLocalU n ^ originalAirySecondInfinityWeight n) * X -
        C (originalAiryFirstInfinityLocalU n * originalAirySecondInfinityUnit n a)) = 0
    have hevPow : eval₂ gR₁.toRingHom z
        (C (originalAiryFirstInfinityLocalU n ^ originalAirySecondInfinityWeight n)) =
        u ^ originalAirySecondInfinityWeight n :=
      (eval₂_C gR₁.toRingHom z).trans
        ((gR₁.map_pow _ _).trans (congrArg (fun x : T => x ^ originalAirySecondInfinityWeight n) gR₁U))
    have hevProd : eval₂ gR₁.toRingHom z
        (C (originalAiryFirstInfinityLocalU n * originalAirySecondInfinityUnit n a)) =
        u * η (originalAiryInfinityPolynomialUnit n a) :=
      (eval₂_C gR₁.toRingHom z).trans
        ((gR₁.map_mul _ _).trans (congrArg₂ (fun x y : T => x * y) gR₁U gR₁c))
    simp only [eval₂_sub, eval₂_add, eval₂_mul, eval₂_pow, eval₂_X]
    rw [hevPow, hevProd]
    exact hh
  let g₂ : A₂ →ₐ[K] T := AdjoinRoot.liftAlgHom (originalAirySecondInfinityPolynomial n a) gR₁ z hsecond
  have g₂base (x : R₁) : g₂ (algebraMap R₁ A₂ x) = gR₁ x := by
    rw [AdjoinRoot.algebraMap_eq, AdjoinRoot.liftAlgHom_of]
  have g₂Z : g₂ (originalAirySecondInfinityV n a) = z := AdjoinRoot.liftAlgHom_root _ _ _ _
  have h₂ : π.comp g₂ = f.comp (Algebra.algHom K A₂ R₂) := by
    apply AdjoinRoot.algHom_ext'
    · apply AlgHom.ext
      intro x
      change π (g₂ (algebraMap R₁ A₂ x)) = f (algebraMap A₂ R₂ (algebraMap R₁ A₂ x))
      rw [g₂base, ← IsScalarTower.algebraMap_apply R₁ A₂ R₂]
      exact AlgHom.congr_fun hπR₁ x
    · change π (g₂ (originalAirySecondInfinityV n a)) = f (originalAirySecondInfinityLocalV n a)
      rw [g₂Z]
      exact hz
  obtain ⟨gR₂, _, hπR₂⟩ := lift_localized_nilpotent
    (originalAirySecondInfinityIdeal n a).primeCompl I hnil g₂ f h₂
  exact ⟨gR₂, hπR₂⟩

end Suzuki
