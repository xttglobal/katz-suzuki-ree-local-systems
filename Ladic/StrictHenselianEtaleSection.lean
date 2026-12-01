/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import Ladic.StrictHenselianLocal
public import Mathlib.RingTheory.Etale.Field
public import Mathlib.RingTheory.Flat.FaithfullyFlat.Algebra

@[expose] public section
open IsLocalRing
open scoped TensorProduct
universe u
namespace Ladic
set_option backward.isDefEq.respectTransparency false

/-- A nonzero étale algebra over a separably closed field has a rational point.
This uses mathlib's product decomposition of étale field algebras. -/
theorem sepClosed_etale_nonempty_algHom (K A : Type u) [Field K] [IsSepClosed K]
    [CommRing A] [Nontrivial A] [Algebra K A] [Algebra.Etale K A] :
    Nonempty (A →ₐ[K] K) := by
  classical
  let p : PrimeSpectrum A := Classical.choice inferInstance
  exact ⟨(Pi.evalAlgHom K (fun _ : PrimeSpectrum A => K) p).comp
    (Algebra.FormallyEtale.equivPiOfIsSepClosed K A).toAlgHom⟩

/-- Faithfully flat étale algebras over a local ring with separably closed
residue field have a point over that residue field. -/
theorem faithfullyFlat_etale_nonempty_residuePoint (R A : Type u) [CommRing R] [CommRing A]
    [IsLocalRing R] [IsSepClosed (ResidueField R)] [Algebra R A]
    [Algebra.Etale R A] [Module.FaithfullyFlat R A] :
    Nonempty (A →ₐ[R] R ⧸ maximalIdeal R) := by
  obtain ⟨f⟩ := sepClosed_etale_nonempty_algHom (ResidueField R) (ResidueField R ⊗[R] A)
  exact ⟨(f.restrictScalars R).comp Algebra.TensorProduct.includeRight⟩

/-- Every faithfully flat étale algebra over a strictly henselian local ring
has a retraction to the base. -/
theorem strictHenselianLocal_etale_nonempty_retraction (R A : Type u)
    [CommRing R] [CommRing A] [StrictHenselianLocalRing R] [Algebra R A]
    [Algebra.Etale R A] [Module.FaithfullyFlat R A] : Nonempty (A →ₐ[R] R) := by
  obtain ⟨f⟩ := faithfullyFlat_etale_nonempty_residuePoint R A
  obtain ⟨g, _⟩ := (henselianLocal_etale_comp_bijective R A).surjective f
  exact ⟨g⟩

end Ladic
