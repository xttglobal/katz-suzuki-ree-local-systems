/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import Ladic.HenselianLocalEtale
public import Mathlib.RingTheory.Polynomial.UniversalFactorizationRing

@[expose] public section
open Polynomial IsLocalRing
universe u
namespace Ladic
set_option backward.isDefEq.respectTransparency false

/-- Monic coprime factorizations lift over a henselian local ring.
This is Stacks 04GG (1) implies (4), using the étale representing ring of 00UH. -/
theorem henselianLocal_coprime_factor_lift (R : Type u) [CommRing R] [HenselianLocalRing R]
    (p : R[X]) (hp : p.Monic) (f g : (ResidueField R)[X])
    (hf : f.Monic) (hg : g.Monic) (hfac : p.map (residue R) = f * g)
    (hcop : IsCoprime f g) :
    ∃ F G : R[X], F.Monic ∧ G.Monic ∧ p = F * G ∧ IsCoprime F G ∧
      F.map (residue R) = f ∧ G.map (residue R) = g := by
  have hn : p.natDegree = f.natDegree + g.natDegree := by
    simpa [hp.natDegree_map, hf.natDegree_mul hg] using congrArg natDegree hfac
  let P : MonicDegreeEq R p.natDegree := .mk p hp rfl
  let U := UniversalCoprimeFactorizationRing f.natDegree g.natDegree hn P
  let eb := UniversalCoprimeFactorizationRing.homEquiv (ResidueField R)
    f.natDegree g.natDegree hn P
  let er := UniversalCoprimeFactorizationRing.homEquiv R
    f.natDegree g.natDegree hn P
  let φ : U →ₐ[R] ResidueField R := eb.symm
    ⟨(.mk f hf rfl, .mk g hg rfl), hfac.symm, hcop⟩
  obtain ⟨ψ, hψ⟩ := (henselianLocal_etale_comp_bijective R U).surjective φ
  refine ⟨(er ψ).1.1.1, (er ψ).1.2.1, (er ψ).1.1.monic,
    (er ψ).1.2.monic, ?_, (er ψ).2.2, ?_, ?_⟩
  · simpa [P, Algebra.algebraMap_self] using (er ψ).2.1.symm
  · have he := congrArg (fun v : U →ₐ[R] ResidueField R => (eb v).1.1) hψ
    rw [UniversalCoprimeFactorizationRing.homEquiv_comp_fst] at he
    exact congrArg (fun q => q.1) (he.trans (congrArg (fun q => q.1.1)
      (eb.apply_symm_apply ⟨(.mk f hf rfl, .mk g hg rfl), hfac.symm, hcop⟩)))
  · have he := congrArg (fun v : U →ₐ[R] ResidueField R => (eb v).1.2) hψ
    rw [UniversalCoprimeFactorizationRing.homEquiv_comp_snd] at he
    exact congrArg (fun q => q.1) (he.trans (congrArg (fun q => q.1.2)
      (eb.apply_symm_apply ⟨(.mk f hf rfl, .mk g hg rfl), hfac.symm, hcop⟩)))

end Ladic
