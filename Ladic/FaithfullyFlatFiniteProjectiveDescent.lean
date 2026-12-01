/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Mathlib.Algebra.Module.FinitePresentation
public import Mathlib.RingTheory.Finiteness.Descent
public import Mathlib.RingTheory.Flat.Equalizer
public import Mathlib.RingTheory.Flat.EquationalCriterion

/-!
# Descent of finite presentation and finite projectivity for modules

These are algebraic descent statements for the scalar extension `S ⊗[R] M`.
They are needed after constructing the module underlying an affine descent
datum. They do not assert that an arbitrary structural site module is already
the sheaf associated to an algebraic module.
-/

@[expose] public noncomputable section

namespace Ladic

open TensorProduct

variable (R S M : Type*) [CommRing R] [CommRing S] [Algebra R S]
  [AddCommGroup M] [Module R M] [Module.FaithfullyFlat R S]

/-- Finite presentation of modules descends along faithfully flat scalar
extension. The relations of a finite free presentation descend because flat
base change preserves its kernel and finite generation descends. -/
theorem finitePresentation_of_faithfullyFlat_baseChange
    [Module.FinitePresentation S (S ⊗[R] M)] :
    Module.FinitePresentation R M := by
  haveI : Module.Finite R M :=
    Module.Finite.of_finite_tensorProduct_of_faithfullyFlat S
  obtain ⟨n, f, hf⟩ := Module.Finite.exists_fin' R M
  let fS : S ⊗[R] (Fin n → R) →ₗ[S] S ⊗[R] M :=
    AlgebraTensorModule.lTensor S S f
  have hfS : Function.Surjective fS := LinearMap.lTensor_surjective S hf
  haveI : Module.Finite S (LinearMap.ker fS) :=
    Module.Finite.of_fg (Module.FinitePresentation.fg_ker fS hfS)
  haveI : Module.Finite S (S ⊗[R] LinearMap.ker f) :=
    Module.Finite.equiv (LinearMap.tensorKerEquiv S S f).symm
  haveI : Module.Finite R (LinearMap.ker f) :=
    Module.Finite.of_finite_tensorProduct_of_faithfullyFlat S
  exact Module.finitePresentation_of_free_of_surjective f hf
    (Module.Finite.iff_fg.mp inferInstance)

/-- Finite projectivity descends along faithfully flat scalar extension.
Flatness descends, and the preceding relation-kernel argument supplies the
finite presentation needed to recover projectivity. -/
theorem finiteProjective_of_faithfullyFlat_baseChange
    [Module.Finite S (S ⊗[R] M)] [Module.Projective S (S ⊗[R] M)] :
    Module.Finite R M ∧ Module.Projective R M := by
  haveI : Module.FinitePresentation S (S ⊗[R] M) :=
    Module.finitePresentation_of_projective S (S ⊗[R] M)
  haveI : Module.FinitePresentation R M :=
    finitePresentation_of_faithfullyFlat_baseChange R S M
  haveI : Module.Flat R M := Module.Flat.of_flat_tensorProduct R M S
  exact ⟨inferInstance, Module.Flat.projective_of_finitePresentation⟩

/-- In particular, an algebraic module which becomes a free line over a
faithfully flat algebra is finite projective over the original ring. -/
theorem finiteProjective_of_faithfullyFlat_line
    (e : S ⊗[R] M ≃ₗ[S] S) :
    Module.Finite R M ∧ Module.Projective R M := by
  haveI : Module.Finite S (S ⊗[R] M) := Module.Finite.equiv e.symm
  haveI : Module.Projective S (S ⊗[R] M) := Module.Projective.of_equiv e.symm
  exact finiteProjective_of_faithfullyFlat_baseChange R S M

end Ladic
