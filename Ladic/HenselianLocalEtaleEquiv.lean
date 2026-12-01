/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import Ladic.HenselianEtaleCriterion

@[expose] public section
open IsLocalRing
universe u
namespace Ladic
set_option backward.isDefEq.respectTransparency false

/-- A local étale algebra over a henselian local ring, equipped with a
base residue-field point, is the base algebra itself. -/
theorem henselianLocal_etale_nonempty_algEquiv (R A : Type u) [CommRing R] [CommRing A]
    [HenselianLocalRing R] [IsLocalRing A] [Algebra R A] [Algebra.Etale R A]
    (f : A →ₐ[R] R ⧸ maximalIdeal R) : Nonempty (R ≃ₐ[R] A) := by
  letI : Field (R ⧸ maximalIdeal R) := Ideal.Quotient.field (maximalIdeal R)
  obtain ⟨g, hg⟩ := (henselianLocal_etale_comp_bijective R A).surjective f
  have hf : Function.Surjective f := by
    intro b
    obtain ⟨r, hr⟩ := Ideal.Quotient.mk_surjective b
    exact ⟨algebraMap R A r, (f.commutes r).trans hr⟩
  have hker : RingHom.ker f.toRingHom ≤ Ideal.jacobson ⊥ := by
    rw [ker_eq_maximalIdeal f.toRingHom hf]
    exact maximalIdeal_le_jacobson ⊥
  have hfg : (Algebra.ofId R A).comp g = AlgHom.id R A := by
    apply unramified_comp_quotient_injective R A A (RingHom.ker f.toRingHom) hker
    ext a
    apply Ideal.Quotient.eq.mpr
    change f (algebraMap R A (g a) - a) = 0
    rw [map_sub, f.commutes, sub_eq_zero]
    exact DFunLike.congr_fun hg a
  have hgf : g.comp (Algebra.ofId R A) = AlgHom.id R R := by
    exact AlgHom.ext (fun r => g.commutes r)
  exact ⟨AlgEquiv.ofAlgHom (Algebra.ofId R A) g hfg hgf⟩

end Ladic
