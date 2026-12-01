/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import ReeFourierGrossKummer

/-! The canonical generic point used for the Gross finite étale fibre has
lifts to the exact signed degree-e Kummer cover. -/
noncomputable section
namespace Ree.RationalEquationField
open CategoryTheory AlgebraicGeometry Ladic Polynomial
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 350000

private theorem laurentPower_lifts {k K : Type} [CommRing k] [Field K] [IsAlgClosed K]
    (m : ℕ) (hm : 0 < m)
    (p : Spec (.of K) ⟶ Spec (.of (LaurentPolynomial k))) :
    ∃ x : Spec (.of K) ⟶ Spec (.of (LaurentPolynomial k)), x ≫ laurentPowerSchemeMap k m = p := by
  let f := (Spec.preimage p).hom
  let t := Units.map f.toMonoidHom (laurentPowerVariableUnit k)
  obtain ⟨a, ha⟩ := IsAlgClosed.exists_pow_nat_eq (t : K) hm
  have ha' : a ≠ 0 := by
    rintro rfl
    rw [zero_pow (Nat.ne_of_gt hm)] at ha
    exact t.ne_zero ha.symm
  let u := Units.mk0 a ha'
  let g := LaurentPolynomial.eval₂ (f.comp LaurentPolynomial.C) u
  have hug : (u : K) ^ m = f (LaurentPolynomial.T 1) := ha
  have hg : g.comp (laurentPowerRingHom k m) = f := by
    apply IsLocalization.ringHom_ext (Submonoid.powers (X : k[X]))
    apply Polynomial.ringHom_ext
    · intro c
      simp only [RingHom.comp_apply, LaurentPolynomial.algebraMap_eq_toLaurent,
        Polynomial.toLaurent_C, laurentPowerRingHom, LaurentPolynomial.eval₂_C, g]
    · simp only [RingHom.comp_apply, LaurentPolynomial.algebraMap_eq_toLaurent,
        Polynomial.toLaurent_X, laurentPowerRingHom_variable, map_pow, g]
      rw [LaurentPolynomial.eval₂_T, zpow_one, hug]
  refine ⟨Spec.map (CommRingCat.ofHom g), ?_⟩
  unfold laurentPowerSchemeMap
  rw [← Spec.map_comp, ← CommRingCat.ofHom_comp, hg]
  exact Spec.map_preimage p

theorem reeMarkedKummer_point_exists {n : ℕ} (hn : 1 ≤ n) :
    ∃ x : Spec (.of (reeGenericClosure n)) ⟶ actualGm n,
      x ≫ reeMarkedKummerToFree hn = reeFreeGroupPoint n := by
  let p := reeFreeGroupPoint n ≫ (originalOrbitBranchGmIso hn).hom
  obtain ⟨x, hx⟩ := laurentPower_lifts (e n) (e_pos n) p
  refine ⟨x, ?_⟩
  unfold reeMarkedKummerToFree
  rw [← Category.assoc]
  change (x ≫ laurentPowerSchemeMap (LaurentTower.Constants n) (e n)) ≫ _ = _
  rw [hx]
  exact (Category.assoc _ _ _).trans ((by simp : _))

end Ree.RationalEquationField
