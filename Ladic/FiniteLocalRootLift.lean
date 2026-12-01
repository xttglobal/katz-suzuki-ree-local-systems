/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import Ladic.FiniteUnramifiedLocal
public import Mathlib.RingTheory.Etale.StandardEtale
public import Mathlib.RingTheory.Localization.Away.Lemmas
public import Mathlib.RingTheory.Flat.Localization

@[expose] public section
open IsLocalRing Polynomial
universe u
namespace Ladic
set_option backward.isDefEq.respectTransparency false

/-- A simple residue root lifts if its point on the monic polynomial
algebra is supported on a local idempotent factor. This is the root-lifting
step in Stacks 04GG (10) implies (1). -/
theorem simple_root_lift_of_local_factor (R : Type u) [CommRing R] [IsLocalRing R]
    (p : R[X]) (hp : p.Monic) (a₀ : ResidueField R)
    (h₀ : aeval a₀ p = 0) (hd : aeval a₀ p.derivative ≠ 0)
    (e : AdjoinRoot p) (he : IsIdempotentElem e)
    (heφ : AdjoinRoot.liftAlgHom p (Algebra.ofId R (ResidueField R)) a₀ h₀ e ≠ 0)
    [IsLocalRing (AdjoinRoot p ⧸ Ideal.span {1 - e})] :
    ∃ a : R, p.IsRoot a ∧ residue R a = a₀ := by
  let S := AdjoinRoot p
  let J : Ideal S := Ideal.span {1 - e}
  let C := S ⧸ J
  let q : S →ₐ[R] C := Ideal.Quotient.mkₐ R J
  let φ : S →ₐ[R] ResidueField R :=
    AdjoinRoot.liftAlgHom p (Algebra.ofId R (ResidueField R)) a₀ h₀
  have he1 : φ e = 1 := by
    have hn : φ e ≠ 0 := heφ
    apply mul_left_cancel₀ hn
    simpa only [mul_one] using (he.map φ).eq
  have hJ : J ≤ RingHom.ker φ.toRingHom := by
    apply (Ideal.span_singleton_le_iff_mem _).mpr
    change φ (1 - e) = 0
    rw [map_sub, map_one, he1, sub_self]
  let ψ : C →ₐ[R] ResidueField R := Ideal.Quotient.liftₐ J φ hJ
  have hψ : Function.Surjective ψ := by
    intro a
    obtain ⟨a, rfl⟩ := residue_surjective a
    exact ⟨algebraMap R C a, ψ.commutes a⟩
  haveI : IsLocalHom ψ.toRingHom := .of_surjective _ hψ
  let x : C := q (AdjoinRoot.root p)
  have hψx : ψ x = a₀ := by
    change φ (AdjoinRoot.root p) = a₀
    exact AdjoinRoot.liftAlgHom_root p (Algebra.ofId R (ResidueField R)) a₀ h₀
  have hx : aeval x p = 0 := AdjoinRoot.aeval_algHom_eq_zero p q
  have hdx : IsUnit (aeval x p.derivative) := by
    apply IsUnit.of_map ψ.toRingHom
    change IsUnit (ψ (aeval x p.derivative))
    rw [← aeval_algHom_apply, hψx]
    exact isUnit_iff_ne_zero.mpr hd
  let P : StandardEtalePair R :=
    ⟨p, hp, p.derivative, 1, 0, 1, by simp⟩
  let l : P.Ring →ₐ[R] C := P.lift x ⟨hx, hdx⟩
  have hl : Function.Surjective l := by
    intro y
    obtain ⟨s, rfl⟩ := Ideal.Quotient.mk_surjective y
    obtain ⟨f, rfl⟩ := AdjoinRoot.mk_surjective s
    refine ⟨aeval P.X f, ?_⟩
    change l (aeval P.X f) = q (AdjoinRoot.mk p f)
    rw [← aeval_algHom_apply, StandardEtalePair.lift_X]
    change aeval (q (AdjoinRoot.root p)) f = q (AdjoinRoot.mk p f)
    rw [aeval_algHom_apply, AdjoinRoot.aeval_eq]
  haveI : Algebra.FormallyUnramified R C := .of_surjective l hl
  haveI : Module.Finite R S := hp.finite_adjoinRoot
  haveI : Module.Free R S := hp.free_adjoinRoot
  haveI : IsLocalization.Away e C := IsLocalization.Away.quotient_of_isIdempotentElem he
  haveI : Module.Flat S C := IsLocalization.flat C (.powers e)
  haveI : Module.Flat R C := Module.Flat.trans R S C
  let E : R ≃ₐ[R] C := AlgEquiv.ofBijective (Algebra.ofId R C)
    (finite_unramified_flat_local_point_bijective R C ψ)
  let a := E.symm x
  have ha : algebraMap R C a = x := E.apply_symm_apply x
  refine ⟨a, ?_, ?_⟩
  · apply (finite_unramified_flat_local_point_bijective R C ψ).injective
    change algebraMap R C (p.eval a) = algebraMap R C 0
    rw [map_zero]
    change algebraMap R C (aeval a p) = 0
    rw [← aeval_algebraMap_apply, ha, hx]
  · have h := congrArg ψ ha
    simpa only [AlgHom.commutes, ResidueField.algebraMap_eq, hψx] using h

end Ladic
