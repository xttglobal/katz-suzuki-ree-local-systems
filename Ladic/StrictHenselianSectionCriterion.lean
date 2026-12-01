/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import Ladic.StrictHenselianEtaleSection
public import Ladic.HenselianWStrictComparison
public import Mathlib.Algebra.Polynomial.FieldDivision

@[expose] public section
open IsLocalRing Polynomial
open scoped TensorProduct IntermediateField
universe u
namespace Ladic
set_option backward.isDefEq.respectTransparency false

/-- Retractions of all faithfully flat étale algebras force a local ring
to be henselian. A standard étale neighborhood isolates the specified simple root. -/
theorem henselianLocal_of_etale_retractions (R : Type u) [CommRing R] [IsLocalRing R]
    (h : ∀ (A : Type u) [CommRing A] [Algebra R A] [Algebra.Etale R A]
      [Module.FaithfullyFlat R A], Nonempty (A →ₐ[R] R)) : HenselianLocalRing R := by
  constructor
  intro f hf a₀ hroot hder
  let g := f /ₘ (X - C a₀)
  have hg : g.eval a₀ = f.derivative.eval a₀ := by
    simpa [g] using congrArg (eval a₀)
      (divByMonic_add_X_sub_C_mul_derivative_divByMonic_eq_derivative f a₀)
  let P : StandardEtalePair R :=
    { f := f, monic_f := hf, g := f.derivative * g,
      cond := ⟨g, 0, 1, by simp⟩ }
  have hv (p : R[X]) : aeval (residue R a₀) p = residue R (p.eval a₀) :=
    eval₂_at_apply _ _
  have hp : P.HasMap (residue R a₀) := by
    refine ⟨(hv f).trans (Ideal.Quotient.eq_zero_iff_mem.mpr hroot), ?_⟩
    change IsUnit (aeval (residue R a₀) (f.derivative * g))
    rw [hv, eval_mul, hg]
    exact (hder.mul hder).map (residue R)
  have hj : maximalIdeal R ≤ Ideal.jacobson ⊥ := by
    rw [jacobson_eq_maximalIdeal (⊥ : Ideal R) bot_ne_top]
  haveI : Module.FaithfullyFlat R P.Ring :=
    faithfullyFlat_of_map_to_jacobson_quotient R P.Ring (R ⧸ maximalIdeal R)
      (maximalIdeal R) hj (P.lift (residue R a₀) hp)
  obtain ⟨s⟩ := h P.Ring
  have hs := P.hasMap_X.map s
  have hsroot : f.eval (s P.X) = 0 := by
    simpa only [aeval_def, Algebra.algebraMap_self, eval₂_id] using hs.1
  have hsg : IsUnit (g.eval (s P.X)) := by
    have hu : IsUnit (f.derivative.eval (s P.X) * g.eval (s P.X)) := by
      simpa only [P, aeval_def, Algebra.algebraMap_self, eval₂_id, eval_mul] using hs.2
    exact isUnit_of_mul_isUnit_right hu
  refine ⟨s P.X, hsroot, ?_⟩
  have he : (s P.X - a₀) * g.eval (s P.X) = -f.eval a₀ := by
    simpa [g, modByMonic_X_sub_C_eq_C_eval, hsroot] using
      congrArg (eval (s P.X)) (X_sub_C_mul_divByMonic_eq_sub_modByMonic f a₀)
  have hm : (s P.X - a₀) * g.eval (s P.X) ∈ maximalIdeal R :=
    he.symm ▸ (maximalIdeal R).neg_mem hroot
  exact (Ideal.IsPrime.mem_or_mem (inferInstance : (maximalIdeal R).IsPrime) hm).resolve_right
    ((maximalIdeal R).notMem_of_isUnit hsg)

/-- If every faithfully flat étale algebra over a field has a retraction,
the field is separably closed. Finite simple separable extensions suffice. -/
theorem sepClosed_of_etale_retractions (K : Type u) [Field K]
    (h : ∀ (A : Type u) [CommRing A] [Algebra K A] [Algebra.Etale K A]
      [Module.FaithfullyFlat K A], Nonempty (A →ₐ[K] K)) : IsSepClosed K := by
  classical
  apply IsSepClosed.of_exists_root K
  intro p _ hirr hsep
  obtain ⟨x, hx⟩ := IsSepClosed.exists_aeval_eq_zero (SeparableClosure K) p
    (degree_pos_of_irreducible hirr).ne' hsep
  let L := K⟮x⟯
  haveI : FiniteDimensional K L := IntermediateField.adjoin.finiteDimensional
    (Algebra.IsSeparable.isIntegral K x)
  haveI : Algebra.FormallyEtale K L := Algebra.FormallyEtale.of_isSeparable K L
  haveI : Algebra.Etale K L := ⟨inferInstance,
    Algebra.FinitePresentation.of_finiteType.mp inferInstance⟩
  obtain ⟨s⟩ := h L
  let y : L := ⟨x, IntermediateField.subset_adjoin K {x} (by simp)⟩
  have hy : aeval y p = 0 := by
    apply (IntermediateField.val L).injective
    change (IntermediateField.val L) (aeval y p) = 0
    rw [← aeval_algHom_apply]
    exact hx
  refine ⟨s y, ?_⟩
  change aeval (s y) p = 0
  rw [aeval_algHom_apply, hy, map_zero]

/-- The étale retraction criterion for a strictly henselian local ring.
Both henselianity and separable closedness are recovered from the retractions. -/
theorem strictHenselianLocal_iff_etale_retractions (R : Type u)
    [CommRing R] [IsLocalRing R] :
    StrictHenselianLocalRing R ↔
      ∀ (A : Type u) [CommRing A] [Algebra R A] [Algebra.Etale R A]
        [Module.FaithfullyFlat R A], Nonempty (A →ₐ[R] R) := by
  constructor
  · intro h
    haveI := h
    exact fun A _ _ _ _ => strictHenselianLocal_etale_nonempty_retraction R A
  · intro h
    haveI := henselianLocal_of_etale_retractions R h
    refine { residue_isSepClosed := ?_ }
    letI : Field (R ⧸ maximalIdeal R) := Ideal.Quotient.field _
    change IsSepClosed (R ⧸ maximalIdeal R)
    apply sepClosed_of_etale_retractions (R ⧸ maximalIdeal R)
    intro B _ _ _ _
    have hj : maximalIdeal R ≤ Ideal.jacobson ⊥ := by
      rw [jacobson_eq_maximalIdeal (⊥ : Ideal R) bot_ne_top]
    obtain ⟨A, hA, hRA, hE, hF, ⟨e⟩⟩ :=
      faithfullyFlat_etale_lift_jacobson R B (maximalIdeal R) hj
    letI := hA
    letI := hRA
    haveI := hE
    haveI := hF
    obtain ⟨g⟩ := h A
    let G : ((R ⧸ maximalIdeal R) ⊗[R] A) →ₐ[R ⧸ maximalIdeal R] R ⧸ maximalIdeal R :=
      Algebra.TensorProduct.lift (Algebra.ofId _ _)
        ((Ideal.Quotient.mkₐ R (maximalIdeal R)).comp g) (fun _ _ => Commute.all _ _)
    exact ⟨G.comp e.symm.toAlgHom⟩

end Ladic
