/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import Ladic.HenselianSurjective
public import Ladic.StrictHenselianEtaleSection
public import Ladic.WeaklyEtaleAlgebra

@[expose] public section
open IsLocalRing
universe u
namespace Ladic
set_option backward.isDefEq.respectTransparency false

/-- Separably closed fields are strictly henselian local rings. -/
instance sepClosed_strictHenselianLocal (K : Type u) [Field K] [IsSepClosed K] :
    StrictHenselianLocalRing K where
  residue_isSepClosed := isSepClosed_of_ringEquiv K (ResidueField K)
    (RingEquiv.ofBijective (residue K) ⟨(residue K).injective, residue_surjective⟩)

/-- Every nonzero quotient of a strictly henselian local ring is strictly henselian. -/
theorem strictHenselianLocal_quotient (R : Type u) [CommRing R]
    [StrictHenselianLocalRing R] (I : Ideal R) [Nontrivial (R ⧸ I)] :
    StrictHenselianLocalRing (R ⧸ I) := by
  haveI : IsLocalRing (R ⧸ I) := .of_surjective' (Ideal.Quotient.mk I)
    Ideal.Quotient.mk_surjective
  exact strictHenselianLocal_of_surjective R (R ⧸ I) (Ideal.Quotient.mk I)
    Ideal.Quotient.mk_surjective

/-- The finite-presentation case of local weakly étale triviality.
This does not establish Olivier's theorem without the finiteness assumption. -/
theorem strictHenselianLocal_weaklyEtale_nonempty_algEquiv (R A : Type u)
    [CommRing R] [CommRing A] [StrictHenselianLocalRing R] [IsLocalRing A]
    [Algebra R A] [IsLocalHom (algebraMap R A)] [Algebra.WeaklyEtale R A]
    [Algebra.FinitePresentation R A] : Nonempty (R ≃ₐ[R] A) := by
  haveI := weaklyEtale_etale_of_finitePresentation R A
  exact strictHenselianLocal_etale_nonempty_algEquiv R A

end Ladic
