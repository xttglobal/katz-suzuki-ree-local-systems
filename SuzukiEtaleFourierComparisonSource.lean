/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import SuzukiCompactScalingSource
import SuzukiInverseKummerOpen
import SuzukiDescendedLisse
import Ladic.AffineLineCoefficientWeaklyEtaleBaseChange

/-! First compare on the universal unit, where inversion followed by
the odd Kummer power is étale. An arbitrary torus-valued substitution
then pulls back an already established sheaf isomorphism. -/
noncomputable section
namespace Suzuki.GrossMonodromy
open AlgebraicGeometry CategoryTheory Ladic Polynomial Katz
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true
set_option maxHeartbeats 550000

variable (k : Type) [Field k] [CharP k 2] [IsAlgClosed k]
local notation "Lr" => LaurentPolynomial k
local notation "c" => LaurentPolynomial.C (R := k)
local notation "T" => laurentPowerVariableUnit k
local instance : CharP Lr 2 := wittLaurentCharacteristicTwo k

private def etaleWittPullback (ℓ : ℕ) [Fact ℓ.Prime] (a : Lr) (f : W₂ k[X][X])
    [WeaklyEtale (wittLaurentParameter k a)] :
    (largeCoefficientPullback (fourthCoefficientField ℓ) (wittLaurentParameter k a)).obj
      (CoverInclusion.V f ℓ) ≅ compactWittOne ℓ (W₂.map (phasePullback c a) f) := by
  let E := fourthCoefficientField ℓ
  let φ := Polynomial.eval₂RingHom c a
  letI : WeaklyEtale (Spec.map (CommRingCat.ofHom φ)) := inferInstanceAs (WeaklyEtale (wittLaurentParameter k a))
  letI : Algebra k[X][X] Lr[X] := (Polynomial.mapRingHom φ).toAlgebra
  exact (affineLineCoefficientWeaklyEtaleBaseChangeIso E φ 1).app (liftCoefficientModule (wittLadicSheaf ℓ f)) ≪≫
    (affineLineCoefficientCohomologyFunctor Lr E 1).mapIso (wittLadicSheaf_pullbackIso (B := Lr[X]) ℓ f)

omit [CharP k 2] [IsAlgClosed k] in
private theorem universalPowerParameter (n : ℕ) :
    laurentPowerSchemeMap k (e n) ≫ affineInclusion k = wittLaurentParameter k (↑(T ^ e n) : Lr) := by
  change Spec.map _ ≫ Spec.map _ = Spec.map _
  rw [← Spec.map_comp]
  apply congrArg Spec.map
  apply CommRingCat.hom_ext
  apply Polynomial.ringHom_ext
  · intro a
    simp [laurentPowerRingHom]
  · simp [laurentPowerRingHom_variable, laurentPowerVariableUnit]

private def universalFourierIso (n ℓ : ℕ) [Fact ℓ.Prime] :
    (largeCoefficientPullback (fourthCoefficientField ℓ) (wittLaurentParameter k (↑(T ^ e n) : Lr))).obj
      (CoverInclusion.V (DescendedFibre.family (k := k) n) ℓ) ≅
    (largeCoefficientPullback (fourthCoefficientField ℓ) (wittLaurentParameter k (↑T⁻¹ : Lr))).obj
      (CoverInclusion.V (actualAiryFamilyPhase (K := k) n) ℓ) := by
  letI : IsOpenImmersion (affineInclusion k) := IsOpenImmersion.of_isLocalization (X : k[X])
  letI : Etale (laurentPowerSchemeMap k (e n)) := (kummerCover k n).prop.2
  letI : WeaklyEtale (wittLaurentParameter k (↑(T ^ e n) : Lr)) :=
    universalPowerParameter k n ▸ inferInstanceAs (WeaklyEtale (laurentPowerSchemeMap k (e n) ≫ affineInclusion k))
  letI : IsOpenImmersion (wittLaurentParameter k (↑T⁻¹ : Lr)) := inverseKummerAffineInclusion_open k
  let f := DescendedFibre.family (k := k) n
  let g := actualAiryFamilyPhase (K := k) n
  have phase := kummerAiry_globalPhase c T⁻¹ n
  simp only [inv_inv] at phase
  let eχ := scaledWittCharacterIso ℓ T⁻¹ _ _ phase
  let l := etaleWittPullback k ℓ (↑(T ^ e n) : Lr) f
  let r := etaleWittPullback k ℓ (↑T⁻¹ : Lr) g
  exact l ≪≫ (wittCompactScaleInvariance ℓ T⁻¹ _ _ eχ).some ≪≫ r.symm

omit [IsAlgClosed k] in
/-- Descend lissity along the finite étale Kummer power before applying
any relative Frobenius to the parameter. -/
theorem descendedOpenLisseFromEtale (n ℓ : ℕ) [Fact ℓ.Prime] [NeZero (ℓ : k)]
    (std : PointedLisseFunctoriality ℓ (fourthCoefficientField ℓ))
    (lisse : IsLisseOfRank (katzOriginalAirySheaf (k := k) n ℓ) (D n)) :
    IsLisseOfRank ((largeCoefficientPullback (fourthCoefficientField ℓ) (affineInclusion k)).obj
      (CoverInclusion.V (DescendedFibre.family (k := k) n) ℓ)) (D n) := by
  let E := fourthCoefficientField ℓ
  let P := laurentPowerSchemeMap k (e n)
  letI : Etale P := (kummerCover k n).prop.2
  letI : Surjective P := laurentPowerSchemeMap_surjective k _ (e_pos n)
  let A := CoverInclusion.V (DescendedFibre.family (k := k) n) ℓ
  apply std.descendLisse P _ (D n)
  let iso := (largeCoefficientPullbackCompIso E P (affineInclusion k)).app A
  have eq : P ≫ affineInclusion k = wittLaurentParameter k (↑(T ^ e n) : Lr) := universalPowerParameter k n
  let cmp := iso ≪≫ eqToIso (congrArg (fun m => (largeCoefficientPullback E m).obj A) eq) ≪≫
    universalFourierIso k n ℓ
  exact isLisseOfRank_of_iso cmp.symm (std.pullLisse (wittLaurentParameter k (↑T⁻¹ : Lr)) _ (D n) lisse)

private abbrev unitSubstitution (a : Lrˣ) :=
  Spec.map (CommRingCat.ofHom (LaurentPolynomial.eval₂ c a))

omit [CharP k 2] [IsAlgClosed k] in
private theorem substituteParameter (a : Lrˣ) (b : Lr) :
    unitSubstitution k a ≫ wittLaurentParameter k b =
      wittLaurentParameter k (LaurentPolynomial.eval₂ c a b) := by
  change Spec.map _ ≫ Spec.map _ = Spec.map _
  rw [← Spec.map_comp]
  apply congrArg Spec.map
  apply CommRingCat.hom_ext
  apply Polynomial.ringHom_ext
  · intro x
    simp
  · simp

/-- Comparison of the normalized Kummer pullbacks. -/
theorem normalizedKummerFourierIsoFromEtale (n ℓ : ℕ) [Fact ℓ.Prime] (κ : kˣ) :
    ∃ γ : kˣ, Nonempty (NormalizedKummerFourierIsoAt k n ℓ κ γ) := by
  obtain ⟨γ, hγ⟩ := kummerAiry_normalizedParameter k n κ
  refine ⟨γ,?_⟩
  let a : Lrˣ := Units.map (c).toMonoidHom γ * T⁻¹ ^ h n
  let z : Lrˣ := (Units.map (c).toMonoidHom κ⁻¹ * T ^ e n) ^ h n
  let σ := unitSubstitution k a⁻¹
  have t : Units.map (LaurentPolynomial.eval₂ c a⁻¹).toMonoidHom T = a⁻¹ := by
    apply Units.ext
    simp [laurentPowerVariableUnit, LaurentPolynomial.eval₂_T]
  have hz : σ ≫ wittLaurentParameter k (↑(T ^ e n) : Lr) = wittLaurentParameter k (z : Lr) := by
    rw [substituteParameter]
    apply congrArg (wittLaurentParameter k)
    change (↑(Units.map (LaurentPolynomial.eval₂ c a⁻¹).toMonoidHom (T ^ e n)) : Lr) = _
    rw [map_pow,t]
    exact congrArg Units.val hγ
  have ha : σ ≫ wittLaurentParameter k (↑T⁻¹ : Lr) = wittLaurentParameter k (a : Lr) := by
    rw [substituteParameter]
    apply congrArg (wittLaurentParameter k)
    change (↑(Units.map (LaurentPolynomial.eval₂ c a⁻¹).toMonoidHom T⁻¹) : Lr) = _
    rw [map_inv,t,inv_inv]
  let E := fourthCoefficientField ℓ
  let f := CoverInclusion.V (DescendedFibre.family (k := k) n) ℓ
  let g := CoverInclusion.V (actualAiryFamilyPhase (K := k) n) ℓ
  unfold NormalizedKummerFourierIsoAt
  rw [normalizedKummerDescendedMap,normalizedKummerOriginalMap,← hz,← ha]
  exact ⟨((largeCoefficientPullbackCompIso E σ _).app f).symm ≪≫
    (largeCoefficientPullback E σ).mapIso (universalFourierIso k n ℓ) ≪≫
    (largeCoefficientPullbackCompIso E σ _).app g⟩

end Suzuki.GrossMonodromy
