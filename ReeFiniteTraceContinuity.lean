/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import ReeKatzArithmeticApplication

/-! Closedness of the comparison with a finite representation. Continuous
entries need only be defined in the original coefficient field. The
conjugating matrix may be defined in its abstract algebraic closure. -/
noncomputable section
namespace Ree.RationalEquationField
open Representation Module
set_option autoImplicit false

private theorem closed_injected_fiber {Γ K L : Type*} [TopologicalSpace Γ] [TopologicalSpace K]
    [T1Space K] (f : Γ → K) (cont : Continuous f) (i : K → L) (inj : Function.Injective i) (z : L) :
    IsClosed {g : Γ | i (f g) = z} := by
  classical
  by_cases h : ∃ a, i a = z
  · obtain ⟨a, rfl⟩ := h
    have eq : {g : Γ | i (f g) = i a} = f ⁻¹' {a} := by ext g; simp [inj.eq_iff]
    rw [eq]
    exact isClosed_singleton.preimage cont
  · have empty : {g : Γ | i (f g) = z} = ∅ := Set.eq_empty_iff_forall_notMem.mpr fun g eq => h ⟨f g, eq⟩
    rw [empty]
    exact isClosed_empty

/-- The full equalizer is a finite union, over the deck group, of an
intersection of closed coefficient fibers. -/
theorem closed_finite_matrix_equalizer {Γ K L H : Type*} [TopologicalSpace Γ] [TopologicalSpace K]
    [T1Space K] [Field L] [Finite H] {d : ℕ}
    (i : K → L) (inj : Function.Injective i)
    (A : Γ → End L (Fin d → L)) (B : Γ → H) (R : H → End L (Fin d → L))
    (entry : Γ → Fin d → Fin d → K)
    (coefficient : ∀ g r c, A g ((Pi.basisFun L (Fin d)) c) r = i (entry g r c))
    (cont : ∀ r c, Continuous fun g => entry g r c)
    (finiteFibers : ∀ h, IsClosed {g : Γ | B g = h}) :
    IsClosed {g : Γ | A g = R (B g)} := by
  classical
  have fixed (h : H) : IsClosed {g : Γ | A g = R h} := by
    have eq : {g : Γ | A g = R h} = ⋂ (r : Fin d) (c : Fin d),
        {g : Γ | i (entry g r c) = R h ((Pi.basisFun L (Fin d)) c) r} := by
      ext g
      simp only [Set.mem_setOf_eq, Set.mem_iInter, ← coefficient]
      refine ⟨fun e r c => by rw [e], fun e => ?_⟩
      apply (Pi.basisFun L (Fin d)).ext
      intro c
      exact funext fun r => e r c
    rw [eq]
    exact isClosed_iInter fun r => isClosed_iInter fun c =>
      closed_injected_fiber _ (cont r c) i inj _
  have eq : {g : Γ | A g = R (B g)} = ⋃ h : H, {g : Γ | B g = h} ∩ {g : Γ | A g = R h} := by
    ext g
    simp
  rw [eq]
  exact isClosed_iUnion_of_finite fun h => (finiteFibers h).inter (fixed h)

/-- Matrix entries in the extended basis are the images of the entries.
No topology on the algebraic closure is needed. -/
theorem scalarExtension_entry {T E V Γ : Type*} [Field T] [Field E] [Algebra T E]
    [AddCommGroup V] [Module T V] [Group Γ] {d : ℕ} (b : Basis (Fin d) T V)
    (A : Representation T Γ V) (g : Γ) (r c : Fin d) :
    Suzuki.GrossMonodromy.scalarExtension E b A g ((Pi.basisFun E (Fin d)) c) r =
      algebraMap T E (b.repr (A g (b c)) r) := by
  let w := Algebra.TensorProduct.basis E b
  have ec : w.equivFun.symm (Pi.basisFun E (Fin d) c) = w c := by
    apply w.equivFun.injective
    rw [w.equivFun.apply_symm_apply]
    funext j
    simp [Basis.equivFun_self, Pi.basisFun_apply, Pi.single_apply, eq_comm]
  change w.equivFun ((A g).baseChange E (w.equivFun.symm (Pi.basisFun E (Fin d) c))) r = _
  rw [ec, Basis.equivFun_apply]
  simpa only [LinearMap.toMatrix_apply, Matrix.map_apply, w] using
    congrFun (congrFun (LinearMap.toMatrix_baseChange E (A g) b b) r) c

end Ree.RationalEquationField
