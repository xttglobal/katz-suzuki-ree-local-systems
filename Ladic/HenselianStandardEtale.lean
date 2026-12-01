/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import Ladic.UnramifiedJacobson
public import Mathlib.RingTheory.Henselian
public import Mathlib.RingTheory.Etale.StandardEtale

@[expose] public section
open Polynomial
universe u
namespace Ladic
set_option backward.isDefEq.respectTransparency false
variable (R : Type u) [CommRing R] (I : Ideal R) [HenselianRing R I]

/-- A root defining a standard étale point over R/I lifts over a henselian pair. -/
theorem henselian_standardEtale_hasMap (P : StandardEtalePair R) (x : R ⧸ I)
    (hx : P.HasMap x) : ∃ a : R, P.HasMap a ∧ Ideal.Quotient.mk I a = x := by
  letI : IsLocalHom (Ideal.Quotient.mk I) := isLocalHom_of_le_jacobson_bot I HenselianRing.jac
  obtain ⟨a₀, rfl⟩ := Ideal.Quotient.mk_surjective x
  have hval (f : R[X]) (a : R) : aeval (Ideal.Quotient.mk I a) f =
      Ideal.Quotient.mk I (f.eval a) := by
    exact Polynomial.eval₂_at_apply _ _
  have hroot : P.f.eval a₀ ∈ I := Ideal.Quotient.eq_zero_iff_mem.mp ((hval _ _).symm.trans hx.1)
  have hder : IsUnit (Ideal.Quotient.mk I (P.f.derivative.eval a₀)) :=
    (hval _ _) ▸ hx.isUnit_derivative_f
  obtain ⟨a, ha, haI⟩ := HenselianRing.is_henselian P.f P.monic_f a₀ hroot hder
  have hax : Ideal.Quotient.mk I a = Ideal.Quotient.mk I a₀ := Ideal.Quotient.eq.mpr haI
  refine ⟨a, ⟨?_, ?_⟩, hax⟩
  · simpa only [Polynomial.IsRoot, aeval_def, Algebra.algebraMap_self, eval₂_id] using ha
  · apply (isUnit_map_iff (Ideal.Quotient.mk I) _).mp
    change IsUnit (Ideal.Quotient.mk I (aeval a P.g))
    simpa only [aeval_def, Algebra.algebraMap_self, eval₂_id, ← hval, hax] using hx.2

/-- Reduction of maps from a standard étale presentation is bijective over a henselian pair. -/
theorem henselian_standardEtale_comp_bijective (P : StandardEtalePair R) :
    Function.Bijective (fun f : P.Ring →ₐ[R] R => (Ideal.Quotient.mkₐ R I).comp f) := by
  refine ⟨unramified_comp_quotient_injective R P.Ring R I HenselianRing.jac, ?_⟩
  intro f
  obtain ⟨a, ha, hax⟩ := henselian_standardEtale_hasMap R I P (f P.X) (P.hasMap_X.map f)
  refine ⟨P.lift a ha, ?_⟩
  apply P.hom_ext
  simpa only [AlgHom.comp_apply, StandardEtalePair.lift_X, Ideal.Quotient.mkₐ_eq_mk] using hax

/-- The lifting property is invariant under the algebra equivalence in a standard presentation. -/
theorem henselian_isStandardEtale_comp_bijective (A : Type u) [CommRing A] [Algebra R A]
    [Algebra.IsStandardEtale R A] :
    Function.Bijective (fun f : A →ₐ[R] R => (Ideal.Quotient.mkₐ R I).comp f) := by
  refine ⟨unramified_comp_quotient_injective R A R I HenselianRing.jac, ?_⟩
  intro f
  let P : StandardEtalePresentation R A := Classical.ofNonempty
  obtain ⟨g, hg⟩ := (henselian_standardEtale_comp_bijective R I P.P).surjective
    (f.comp P.equivRing.symm.toAlgHom)
  refine ⟨g.comp P.equivRing.toAlgHom, ?_⟩
  ext a
  simpa only [AlgHom.comp_apply, AlgEquiv.coe_toAlgHom, AlgEquiv.symm_apply_apply] using
    DFunLike.congr_fun hg (P.equivRing a)

end Ladic
