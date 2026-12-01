/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import Ladic.FiniteLocalRootLift
public import Ladic.HenselianFiniteProduct

@[expose] public section
open IsLocalRing Polynomial
universe u v
namespace Ladic
set_option backward.isDefEq.respectTransparency false

/-- Finite local algebras over henselian local rings are henselian.
This is the local assertion of Stacks 04GH. -/
theorem henselian_finite_local_extension (R : Type u) (B : Type v)
    [CommRing R] [HenselianLocalRing R] [CommRing B] [IsLocalRing B]
    [Algebra R B] [Module.Finite R B] : HenselianLocalRing B := by
  apply ((HenselianLocalRing.TFAE B).out 1 0).mp
  intro p hp a₀ h₀ hd
  let S := AdjoinRoot p
  haveI : Module.Finite B S := hp.finite_adjoinRoot
  haveI : Module.Finite R S := Module.Finite.trans B S
  let φ : S →ₐ[B] ResidueField B :=
    AdjoinRoot.liftAlgHom p (Algebra.ofId B (ResidueField B)) a₀ h₀
  have hφ : Function.Surjective φ := by
    intro a
    obtain ⟨a, rfl⟩ := residue_surjective a
    exact ⟨algebraMap B S a, φ.commutes a⟩
  let M := RingHom.ker φ.toRingHom
  haveI : M.IsMaximal := RingHom.ker_isMaximal_of_surjective φ.toRingHom hφ
  obtain ⟨e, he, heM, hlocal, -, -⟩ := henselian_finite_local_factor R S M
  haveI := hlocal
  exact simple_root_lift_of_local_factor B p hp a₀ h₀ hd e he heM

/-- Stacks 04GH (1): a finite algebra over a henselian local ring is a finite
product of henselian local algebras, each finite over the base. -/
theorem henselian_finite_product_henselian (R : Type u) (S : Type v)
    [CommRing R] [HenselianLocalRing R] [CommRing S] [Algebra R S] [Module.Finite R S] :
    ∃ (_ : Fintype (MaximalSpectrum S)) (e : MaximalSpectrum S → S),
      (∀ M, HenselianLocalRing (S ⧸ Ideal.span {1 - e M})) ∧
      (∀ M, Module.Finite R (S ⧸ Ideal.span {1 - e M})) ∧
      Nonempty (S ≃ₐ[R] ∀ M, S ⧸ Ideal.span {1 - e M}) := by
  obtain ⟨hfin, e, hlocal, hfinite, hprod⟩ := henselian_finite_product_local R S
  refine ⟨hfin, e, ?_, hfinite, hprod⟩
  intro M
  haveI := hlocal M
  haveI := hfinite M
  exact henselian_finite_local_extension R _

end Ladic
