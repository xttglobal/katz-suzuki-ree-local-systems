/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Full.ComponentModel.ReeNuPoints
import Full.ComponentModel.ASProper

/-! # (ν): `ν₀` is finite, surjective and universally injective

`ν₀ : GaussianProper.curve (K := K) ⟶ asModel K 3 (m'+1) (X²) _` (any field `K` of
characteristic 3, `m = m' + 1`):

* `nu0_structure`: `ν₀ ≫ asStructure = GaussianProper.structureMap`;
* proper (`IsProper.of_comp`, the Artin–Schreier model being proper,
  `asStructure_proper`), injective, hence locally quasi-finite, hence finite
  (Mathlib `IsFinite.of_isProper_of_locallyQuasiFinite`, Zariski's main theorem),
  hence integral;
* surjective (`nu0_surjective`);
* universally injective (Stacks 01S4, Mathlib `tfae_universallyInjective`):
  injective on field-valued points. On the affine chart `ν₀` is an open
  immersion; at `∞` a field point is a ring map `Inf_s → K'` killing `u` and
  `g`, determined by its restriction to `K`, which `ν₀` sees.

So `ν₀` is a universal homeomorphism (Stacks 04DF), the input of
`Ree.ChartImage.componentModel_of_geometry`.
-/
noncomputable section
namespace Ree.ComponentModel.Nu
open Polynomial Ladic Katz.ComponentModel CategoryTheory CategoryTheory.Limits AlgebraicGeometry
open scoped LaurentPolynomial
set_option autoImplicit false
set_option linter.unusedSectionVars false

local instance reeNuPropertiesFactThree : Fact (Nat.Prime 3) := ⟨by decide⟩

variable (K : Type) [Field K] [CharP K 3] (m' : ℕ)

/-- `ν₀` is a morphism over `K`. -/
theorem nu0_structure : nu0 K m' ≫ asStructure K 3 (m' + 1) (X ^ 2 : K[X]) (natDegree_sq_le K m') =
    GaussianProper.structureMap := by
  apply (cover K).hom_ext
  rintro (_ | _)
  · change GaussianProper.affineInclusion ≫ _ = GaussianProper.affineInclusion ≫ _
    rw [← Category.assoc, affine_nu0, GaussianProper.affineInclusion_structure, aMap,
      Category.assoc, asAffineChart_structure, asAffineStructure]
    have key : Spec.map (CommRingCat.ofHom
          (GaussianProper.asAffineEquiv (K := K)).toAlgHom.toRingHom) ≫
        Spec.map (CommRingCat.ofHom ((algebraMap K[X] (asAffineRing K 3 (X ^ 2 : K[X]))).comp C)) =
        Spec.map (CommRingCat.ofHom (algebraMap K (GaussianProper.AffineAlgebra K))) := by
      rw [← Spec.map_comp]
      congr 1
      ext a
      exact (GaussianProper.asAffineEquiv (K := K)).commutes a
    exact key
  · change jS K ≫ _ = jS K ≫ _
    rw [← Category.assoc, jS_nu0, bMap, Category.assoc, asInfinityChart_structure, jS,
      Category.assoc]
    have hi : iotaS K ≫ GaussianProper.infinityInclusion ≫ GaussianProper.structureMap =
        iotaS K ≫ Spec.map (CommRingCat.ofHom (algebraMap K (Inf K))) :=
      congrArg (fun f => iotaS K ≫ f) GaussianProper.infinityInclusion_structure
    have key : Spec.map (CommRingCat.ofHom (nuInfinity K m')) ≫
        Spec.map (CommRingCat.ofHom
          ((algebraMap K[X] (asInfinityRing K 3 (m' + 1) (X ^ 2 : K[X]))).comp C)) =
        Spec.map (CommRingCat.ofHom (algebraMap (Inf K) (InfS K))) ≫
          Spec.map (CommRingCat.ofHom (algebraMap K (Inf K))) := by
      rw [← Spec.map_comp, ← Spec.map_comp]
      congr 1
      ext a
      change nuInfinity K m' (algebraMap K[X] _ (C a)) = _
      rw [nuInfinity_of, eval₂_C]
      exact IsScalarTower.algebraMap_apply K (Inf K) (InfS K) a
    exact key.trans hi.symm

instance nu0_isProper : IsProper (nu0 K m') := by
  haveI : IsProper (nu0 K m' ≫
      asStructure K 3 (m' + 1) (X ^ 2 : K[X]) (natDegree_sq_le K m')) := by
    rw [nu0_structure]
    infer_instance
  exact IsProper.of_comp (nu0 K m') (asStructure K 3 (m' + 1) (X ^ 2 : K[X]) (natDegree_sq_le K m'))

instance nu0_locallyQuasiFinite : LocallyQuasiFinite (nu0 K m') :=
  LocallyQuasiFinite.of_injective (nu0_injective K m')

instance nu0_isFinite : IsFinite (nu0 K m') :=
  IsFinite.of_isProper_of_locallyQuasiFinite _

instance nu0_isIntegralHom : IsIntegralHom (nu0 K m') := inferInstance

instance nu0_surjective' : Surjective (nu0 K m') := ⟨nu0_surjective K m'⟩

theorem nu0_universallyInjective : UniversallyInjective (nu0 K m') := by
  refine ((tfae_universallyInjective (nu0 K m')).out 0 1).mpr ?_
  intro K' _ g₁ g₂ hg
  replace hg : g₁ ≫ nu0 K m' = g₂ ≫ nu0 K m' := hg
  have hsub : ∀ z w : Spec (.of K'), z = w := fun z w =>
    PrimeSpectrum.ext ((Ideal.eq_bot_of_prime _).trans (Ideal.eq_bot_of_prime _).symm)
  let pt : Spec (.of K') := IsLocalRing.closedPoint K'
  have hx : g₁ pt = g₂ pt := nu0_injective K m' (by
    rw [← Scheme.Hom.comp_apply, hg, Scheme.Hom.comp_apply])
  have hrange : ∀ (g : Spec (.of K') ⟶ GaussianProper.curve (K := K)) {Y : Scheme.{0}}
      (j : Y ⟶ GaussianProper.curve (K := K)) (y : Y), j y = g pt →
      Set.range g ⊆ Set.range j := by
    rintro g Y j y hy _ ⟨z, rfl⟩
    exact ⟨y, by rw [hy, hsub z pt]⟩
  rcases point_cases K (g₁ pt) with ⟨a, ha⟩ | hinf
  · have r1 := hrange g₁ _ a ha
    have r2 := hrange g₂ _ a (ha.trans hx)
    have e1 := IsOpenImmersion.lift_fac _ _ r1
    have e2 := IsOpenImmersion.lift_fac _ _ r2
    have : IsOpenImmersion.lift _ _ r1 = IsOpenImmersion.lift _ _ r2 := by
      rw [← cancel_mono (aMap K m'), ← affine_nu0, ← Category.assoc, ← Category.assoc, e1, e2, hg]
    rw [← e1, ← e2, this]
  · have r1 := hrange g₁ (jS K) (qInf K) hinf.symm
    have r2 := hrange g₂ (jS K) (qInf K) (hinf.symm.trans hx)
    set l₁ := IsOpenImmersion.lift _ _ r1
    set l₂ := IsOpenImmersion.lift _ _ r2
    have e1 : l₁ ≫ jS K = g₁ := IsOpenImmersion.lift_fac _ _ _
    have e2 : l₂ ≫ jS K = g₂ := IsOpenImmersion.lift_fac _ _ _
    have p1 : l₁ pt = qInf K := (jS K).isOpenEmbedding.injective (by
      rw [← Scheme.Hom.comp_apply, e1, hinf])
    have p2 : l₂ pt = qInf K := (jS K).isOpenEmbedding.injective (by
      rw [← Scheme.Hom.comp_apply, e2, ← hx, hinf])
    have hb : l₁ ≫ bMap K m' = l₂ ≫ bMap K m' := by
      rw [← jS_nu0, ← Category.assoc, ← Category.assoc, e1, e2, hg]
    rw [bMap, ← Category.assoc, ← Category.assoc, cancel_mono] at hb
    rw [← Spec.map_preimage l₁, ← Spec.map_preimage l₂, ← Spec.map_comp, ← Spec.map_comp] at hb
    have hφ := Spec.map_injective hb
    have kill : ∀ φ : CommRingCat.of (InfS K) ⟶ CommRingCat.of K', Spec.map φ pt = qInf K →
        ∀ x ∈ (qInf K).asIdeal, φ.hom x = 0 := by
      intro φ hφpt x hx
      rw [← hφpt] at hx
      have h' : φ.hom x ∈ pt.asIdeal := hx
      rwa [Ideal.eq_bot_of_prime pt.asIdeal, Ideal.mem_bot] at h'
    have k1 := kill (Spec.preimage l₁) (by rw [Spec.map_preimage]; exact p1)
    have k2 := kill (Spec.preimage l₂) (by rw [Spec.map_preimage]; exact p2)
    have heq : Spec.preimage l₁ = Spec.preimage l₂ := by
      apply CommRingCat.hom_ext
      apply IsLocalization.ringHom_ext (Submonoid.powers (sI K))
      apply AdjoinRoot.ringHom_ext
      · apply Polynomial.ringHom_ext
        · intro a
          have h := congrArg (fun φ : CommRingCat.of (asInfinityRing K 3 (m' + 1) (X ^ 2 : K[X])) ⟶
            CommRingCat.of K' => φ.hom (algebraMap K[X] _ (C a))) hφ
          simp only [CommRingCat.hom_comp, RingHom.comp_apply, CommRingCat.hom_ofHom,
            nuInfinity_of, eval₂_C] at h
          have hc : algebraMap (Inf K) (InfS K) (AdjoinRoot.of _ (C a)) =
              algebraMap K (InfS K) a := by
            rw [IsScalarTower.algebraMap_apply K (Inf K) (InfS K),
              IsScalarTower.algebraMap_apply K K[X] (Inf K), Polynomial.algebraMap_eq,
              AdjoinRoot.algebraMap_eq]
          simp only [RingHom.comp_apply]
          rw [hc]
          exact h
        · simp only [RingHom.comp_apply]
          rw [← AdjoinRoot.algebraMap_eq, k1 _ (u_mem_qInf K), k2 _ (u_mem_qInf K)]
      · simp only [RingHom.comp_apply]
        exact (k1 _ (g_mem_qInf K)).trans (k2 _ (g_mem_qInf K)).symm
    rw [← e1, ← e2, ← Spec.map_preimage l₁, ← Spec.map_preimage l₂, heq]

/-- **`ν₀` is a universal homeomorphism** (Stacks 04DF: integral, universally
injective, surjective). -/
theorem nu0_universalHomeomorphism :
    IsIntegralHom (nu0 K m') ∧ UniversallyInjective (nu0 K m') ∧ Surjective (nu0 K m') :=
  ⟨inferInstance, nu0_universallyInjective K m', inferInstance⟩

end Ree.ComponentModel.Nu

#print axioms Ree.ComponentModel.Nu.nu0_structure
#print axioms Ree.ComponentModel.Nu.nu0_universalHomeomorphism
