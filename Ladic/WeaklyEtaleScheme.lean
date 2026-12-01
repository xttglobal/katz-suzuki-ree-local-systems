/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import Ladic.WeaklyEtaleAlgebra
public import Mathlib.AlgebraicGeometry.Morphisms.WeaklyEtale

@[expose] public section
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry
universe u
namespace Ladic
set_option backward.isDefEq.respectTransparency false

/-- On affine schemes the geometric flat-diagonal condition implies the algebraic one. -/
theorem weaklyEtale_algebra_of_spec {R S : CommRingCat.{u}} (φ : R ⟶ S)
    [WeaklyEtale (Spec.map φ)] :
    letI := φ.hom.toAlgebra
    Algebra.WeaklyEtale R S := by
  algebraize [φ.hom]
  constructor
  · exact (RingHom.flat_algebraMap_iff).mp
      ((HasRingHomProperty.Spec_iff (P := @Flat)).mp inferInstance)
  · have hd : Flat (Spec.map (CommRingCat.ofHom
        (Algebra.TensorProduct.lmul' R (S := S)).toRingHom)) := by
      rw [← MorphismProperty.cancel_right_of_respectsIso (P := @Flat) _
        (pullbackSpecIso R S S).inv, ← AlgebraicGeometry.diagonal_SpecMap R S]
      exact inferInstanceAs (Flat (pullback.diagonal (Spec.map φ)))
    exact (HasRingHomProperty.Spec_iff (P := @Flat)).mp hd

/-- Every weakly étale scheme morphism is formally unramified. -/
theorem weaklyEtale_scheme_formallyUnramified {X Y : Scheme.{u}} (f : X ⟶ Y)
    [WeaklyEtale f] : FormallyUnramified f := by
  wlog hY : ∃ R, Y = Spec R generalizing X Y
  · rw [IsZariskiLocalAtTarget.iff_of_openCover (P := @FormallyUnramified) Y.affineCover]
    intro i
    exact this (pullback.snd f (Y.affineCover.f i)) ⟨_, rfl⟩
  obtain ⟨R, rfl⟩ := hY
  wlog hX : ∃ S, X = Spec S generalizing X
  · rw [IsZariskiLocalAtSource.iff_of_openCover (P := @FormallyUnramified) X.affineCover]
    intro i
    exact this (X.affineCover.f i ≫ f) ⟨_, rfl⟩
  obtain ⟨S, rfl⟩ := hX
  obtain ⟨φ, rfl : Spec.map φ = f⟩ := Spec.homEquiv.symm.surjective f
  rw [HasRingHomProperty.Spec_iff (P := @FormallyUnramified)]
  have h := weaklyEtale_algebra_of_spec φ
  algebraize [φ.hom]
  haveI : Algebra.WeaklyEtale R S := h
  exact weaklyEtale_formallyUnramified R S

/-- A weakly étale morphism locally of finite presentation is étale. -/
theorem weaklyEtale_scheme_etale_of_locallyOfFinitePresentation
    {X Y : Scheme.{u}} (f : X ⟶ Y) [WeaklyEtale f] [LocallyOfFinitePresentation f] :
    Etale f := by
  haveI := weaklyEtale_scheme_formallyUnramified f
  exact Etale.of_formallyUnramified_of_flat f

theorem scheme_etale_iff_weaklyEtale_and_locallyOfFinitePresentation
    {X Y : Scheme.{u}} (f : X ⟶ Y) :
    Etale f ↔ WeaklyEtale f ∧ LocallyOfFinitePresentation f := by
  constructor
  · intro h
    exact ⟨inferInstance, inferInstance⟩
  · rintro ⟨h, hp⟩
    exact weaklyEtale_scheme_etale_of_locallyOfFinitePresentation f

end Ladic
