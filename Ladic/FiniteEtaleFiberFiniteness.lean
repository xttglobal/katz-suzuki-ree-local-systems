/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import Ladic.FiniteEtaleGeometricFiber
public import Mathlib.AlgebraicGeometry.AlgClosed.Basic
public import Mathlib.AlgebraicGeometry.Morphisms.QuasiFinite

/-! Every geometric fiber of a finite-etale scheme is finite over an
algebraically closed geometric point. The proof takes the scheme
pullback to the field. Its point set is finite by finite morphism
fibers, and its field sections inject into its closed points by the
residue-field point theorem. -/

@[expose] public noncomputable section
namespace Ladic
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry
universe u
set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true

theorem finiteOverField_points_finite {Ω : Type u} [Field Ω]
    {Z : Scheme.{u}} (f : Z ⟶ Spec (.of Ω)) [IsFinite f] : Finite Z := by
  have h := f.finite_preimage_singleton (IsLocalRing.closedPoint Ω)
  have he : f ⁻¹' {IsLocalRing.closedPoint Ω} = Set.univ := by
    ext z
    simp only [Set.mem_preimage, Set.mem_singleton_iff, Set.mem_univ, iff_true]
    exact Subsingleton.elim _ _
  rw [he] at h
  exact Set.finite_univ_iff.mp h

theorem finiteEtaleGeometricFiber_finite {X : Scheme.{u}} {Ω : Type u}
    [Field Ω] [IsAlgClosed Ω] (ξ : Spec (.of Ω) ⟶ X) (Y : FiniteEtaleOver X) :
    Finite ((finiteEtaleGeometricFiber ξ).obj Y) := by
  letI : IsFinite Y.hom := Y.prop.1
  let f := pullback.snd Y.hom ξ
  letI : Finite ↥(pullback Y.hom ξ : Scheme.{u}) := finiteOverField_points_finite f
  let a (p : (finiteEtaleGeometricFiber ξ).obj Y) :
      Spec (.of Ω) ⟶ pullback Y.hom ξ :=
    pullback.lift p.val (𝟙 _) (by simpa using p.property)
  apply Finite.of_injective (fun p => a p (IsLocalRing.closedPoint Ω))
  intro p q hpq
  have ha : a p = a q := ext_of_apply_closedPoint_eq f
    (by simp [a, f]) (by simp [a, f]) hpq
  apply Subtype.ext
  have hv := congrArg (fun h => h ≫ pullback.fst Y.hom ξ) ha
  simpa [a] using hv

instance finiteEtaleGeometricFiber_finite_instance {X : Scheme.{u}} {Ω : Type u}
    [Field Ω] [IsAlgClosed Ω] (ξ : Spec (.of Ω) ⟶ X) (Y : FiniteEtaleOver X) :
    Finite ((finiteEtaleGeometricFiber ξ).obj Y) :=
  finiteEtaleGeometricFiber_finite ξ Y

end Ladic
