/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Full.Henselian.FiniteEtaleEquivalence
import ReeChartHenselianReduction

/-!
# Idempotent lifting over adically complete rings

If `B` is `J`-adically complete and `J ≤ I ≤ √J`, idempotents of every finite projective
`B`-algebra lift modulo `I` (`finiteIdempotentLifting_of_isAdicComplete`). No Noetherian
hypothesis: a finite projective module is a retract of `Fin n → B`, which is complete.
-/

open TensorProduct

namespace Katz.Henselian

variable {B : Type} [CommRing B]

section Retract

variable (J : Ideal B) {M F : Type} [AddCommGroup M] [Module B M] [AddCommGroup F] [Module B F]

theorem smodEq_map_pow (f : M →ₗ[B] F) {x y : M} (n : ℕ)
    (h : x ≡ y [SMOD (J ^ n • ⊤ : Submodule B M)]) :
    f x ≡ f y [SMOD (J ^ n • ⊤ : Submodule B F)] := by
  have := h.map f
  refine SModEq.mono ?_ this
  rw [Submodule.map_smul'']
  exact Submodule.smul_mono le_rfl le_top

theorem isAdicComplete_of_retract [IsAdicComplete J M] (i : F →ₗ[B] M) (r : M →ₗ[B] F)
    (hri : ∀ x, r (i x) = x) : IsAdicComplete J F where
  haus' x hx := by
    have h0 : i x = 0 := IsHausdorff.haus (inferInstance : IsHausdorff J M) (i x) fun n => by
      simpa using smodEq_map_pow J i n (hx n)
    rw [← hri x, h0, map_zero]
  prec' f hf := by
    obtain ⟨L, hL⟩ := IsPrecomplete.prec (inferInstance : IsPrecomplete J M)
      (f := fun n => i (f n)) fun {m n} hmn => smodEq_map_pow J i m (hf hmn)
    refine ⟨r L, fun n => ?_⟩
    simpa [hri] using smodEq_map_pow J r n (hL n)

end Retract

section Pi

variable (J : Ideal B) (n : ℕ)

theorem mem_pow_smul_top_pi {x : Fin n → B} {k : ℕ} (hx : ∀ i, x i ∈ J ^ k) :
    x ∈ (J ^ k • ⊤ : Submodule B (Fin n → B)) := by
  have : x = ∑ i, x i • Pi.single i (1 : B) := by
    ext j; simp [Finset.sum_apply, Pi.single_apply]
  rw [this]
  exact Submodule.sum_mem _ fun i _ => Submodule.smul_mem_smul (hx i) Submodule.mem_top

theorem coord_mem_pow {x : Fin n → B} {k : ℕ} (hx : x ∈ (J ^ k • ⊤ : Submodule B (Fin n → B)))
    (i : Fin n) : x i ∈ J ^ k :=
  Submodule.smul_induction_on hx
    (fun r hr m _ => by simpa using (J ^ k).mul_mem_right (m i) hr)
    (fun x y hx hy => by simpa using (J ^ k).add_mem hx hy)

instance isAdicComplete_pi [IsAdicComplete J B] : IsAdicComplete J (Fin n → B) where
  haus' x hx := by
    funext i
    apply IsHausdorff.haus (inferInstance : IsHausdorff J B) (x i)
    intro k
    rw [SModEq.zero, Ideal.smul_top_eq_map]
    simpa using coord_mem_pow J n ((SModEq.zero).mp (hx k)) i
  prec' f hf := by
    have hc : ∀ i : Fin n, ∃ L : B, ∀ k, f k i ≡ L [SMOD (J ^ k • ⊤ : Submodule B B)] := by
      intro i
      apply IsPrecomplete.prec (inferInstance : IsPrecomplete J B)
      intro m k hmk
      have := hf hmk
      rw [SModEq.sub_mem] at this ⊢
      rw [Ideal.smul_top_eq_map]
      simpa using coord_mem_pow J n this i
    choose L hL using hc
    refine ⟨L, fun k => ?_⟩
    rw [SModEq.sub_mem]
    apply mem_pow_smul_top_pi
    intro i
    have := (hL i k)
    rw [SModEq.sub_mem, Ideal.smul_top_eq_map] at this
    simpa using this

end Pi

/-- A finite projective module over a `J`-adically complete ring is `J`-adically complete. -/
theorem isAdicComplete_of_finite_projective (J : Ideal B) [IsAdicComplete J B] (F : Type)
    [AddCommGroup F] [Module B F] [Module.Finite B F] [Module.Projective B F] :
    IsAdicComplete J F := by
  obtain ⟨n, p, hp⟩ := Module.Finite.exists_fin' B F
  obtain ⟨s, hs⟩ := Module.projective_lifting_property p LinearMap.id hp
  exact isAdicComplete_of_retract J (M := Fin n → B) s p fun x => LinearMap.congr_fun hs x

/-- **Idempotent lifting over a complete ring.** If `B` is `J`-adically complete and
`J ≤ I ≤ √J`, idempotents of finite projective `B`-algebras lift modulo `I`. -/
theorem finiteIdempotentLifting_of_isAdicComplete (J I : Ideal B) [IsAdicComplete J B]
    (hJI : J ≤ I) (hIJ : I ≤ J.radical) : FiniteIdempotentLifting B I := by
  intro F _ _ _ _
  haveI hB : IsAdicComplete J F := isAdicComplete_of_finite_projective J F
  haveI : IsAdicComplete (J.map (algebraMap B F)) F :=
    { toIsHausdorff := IsHausdorff.map_algebraMap_iff.mpr hB.toIsHausdorff
      toIsPrecomplete := IsPrecomplete.map_algebraMap_iff.mpr hB.toIsPrecomplete }
  haveI : HenselianRing F (I.map (algebraMap B F)) := by
    apply Katz.GaussChartSpecialization.henselian_between_radical (J.map (algebraMap B F))
    · exact Ideal.map_mono hJI
    · exact (Ideal.map_mono hIJ).trans (Ideal.map_radical_le _)
  exact idempotentsLift_of_henselianRing _

end Katz.Henselian

#print axioms Katz.Henselian.finiteIdempotentLifting_of_isAdicComplete
