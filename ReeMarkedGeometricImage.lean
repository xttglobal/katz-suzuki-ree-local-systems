/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import ReeKatzAffineGrossEquivalence

noncomputable section
namespace Ree.RationalEquationField
open AlgebraicGeometry CategoryTheory Ladic Katz Module
set_option autoImplicit false
local instance (n : ℕ) : Fintype (ReeField n) := Fintype.ofFinite _

/-- The pointed pullback of the free Gross cover along the Kummer
coordinate still maps onto the full Ree matrix group. -/
theorem reeMarkedKummerGross_surjective {n : ℕ} (hn : 1 ≤ n)
    (x : Spec (.of (reeGenericClosure n)) ⟶ actualGm n)
    (hx : x ≫ reeMarkedKummerToFree hn = reeFreeGroupPoint n)
    (subgroup : PointedPowerCoverSubgroup) :
    Function.Surjective ((reeFreeGeometricMonodromy n).comp (reeMarkedKummerFundamentalMap hn x hx)) := by
  obtain ⟨d, _, ran⟩ := reeMarkedKummer_subgroup hn x hx subgroup
  intro g
  obtain ⟨s, hs⟩ := grossMonodromyUpstairs_surjective n hn d g
  have mem : (s : reeFreeGeometricFundamentalGroup n) ∈ (reeMarkedKummerFundamentalMap hn x hx).range := by
    rw [ran]
    exact s.property
  obtain ⟨t, ht⟩ := mem
  exact ⟨t, (congrArg (reeFreeGeometricMonodromy n) ht).trans hs⟩

/-- Transfer the irreducibility of the explicitly constructed finite Ree
representation through the geometric comparison. -/
theorem reeArithmeticGeometricIrreducibility {n : ℕ} (hn : 1 ≤ n)
    {E V : Type} {G : Type*} [Field E] [CharZero E] [IsAlgClosed E] [Group G]
    [AddCommGroup V] [Module E V] (N : Subgroup G)
    (A : Representation E G V) (B : G →* ReeMatrixGroup n)
    (e : V ≃ₗ[E] (Fin (D n) → E))
    (full : ∀ g, ∃ s ∈ N, B s = g)
    (equalOnN : ∀ s ∈ N, A s = e.symm.conj (matrixRepresentation (matrixDegreeDRep (E := E) n) (B s))) :
    ∀ U : Submodule E V, (∀ s ∈ N, ∀ x ∈ U, A s x ∈ U) → U = ⊥ ∨ U = ⊤ := by
  intro U stable
  have h := matrixDegreeDRep_isIrreducible (E := E) n hn (U.map e.toLinearMap) (by
    intro g y hy
    obtain ⟨s, hs, rfl⟩ := full g
    obtain ⟨x, hx, rfl⟩ := hy
    refine ⟨A s x, stable s hs x hx, ?_⟩
    rw [equalOnN s hs]
    exact e.apply_symm_apply _)
  simpa using h

end Ree.RationalEquationField
