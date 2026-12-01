/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import ReeStandardInfinityRigiditySource
import ReePolynomialFourierTheorems
import ReeFiniteRigiditySource

/-! Physical rigidity of the quadratic-twisted polynomial Fourier transform.

Katz, Rojas-León and Tiep, *Rigid local systems with monodromy group the
Conway group Co₃*, §1, p. 2, apply Fourier rigidity to the rank-one
Artin–Schreier tensor nontrivial Kummer sheaf. The middle extension of
that rank-one input has rigidity index two because its endomorphism
sheaf is constant. Katz, *Rigid Local Systems*, Theorem 3.0.2 preserves
this index under Fourier transform for irreducible nonpunctual input and
output. Here the output is lisse irreducible of rank deg f on the affine
line. Theorem 5.0.2 then gives physical rigidity from an isomorphism on
the full inertia at infinity. Finite continuous competitors are lisse
and the theorem does not require an irreducibility assumption on them.

The proposition below is the published theorem in the library's pointed
continuous-coefficient realization. It applies to arbitrary polynomials
of degree at least three prime to three, arbitrary geometric points, and
arbitrary finite continuous linear competitors. The group and local
coordinate from the Gross cover do not occur in it.

https://web.math.princeton.edu/~nmk/krlt26.pdf#page=2
https://web.math.princeton.edu/~nmk/wholebookRLScorr.pdf
-/
noncomputable section
namespace Katz.PolynomialFourier
open CategoryTheory AlgebraicGeometry Ladic Polynomial Representation
open Suzuki.GrossMonodromy
set_option autoImplicit false
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
local notation "Coeff" ℓ => primeCoefficientField 3 ℓ

/-- Physical rigidity for the pointed realization of a general
quadratic-twisted polynomial Fourier sheaf and any finite competitor. -/
def QuadraticPolynomialPhysicalRigidity : Prop :=
  ∀ {k K L : Type} [Field k] [CharP k 3] [IsAlgClosed k]
    [Field K] [IsAlgClosed K] [Field L] [IsAlgClosed L] [Algebra k L]
    (ℓ : ℕ) [Fact ℓ.Prime], ℓ≠3 →
    ∀ (f : Polynomial k) (d : ℕ), f.natDegree=d → 3≤d → ¬3∣d →
    ∀ (x : Spec (.of K) ⟶ Spec (.of (Polynomial k)))
      (i : CommRingCat.of K ⟶ CommRingCat.of L) (C : InfinityChart x i)
      (std : PointedLisseFunctoriality ℓ (Coeff ℓ))
      (A : SheafOfModules (largeCoefficientRing (Spec (.of (Polynomial k))) (Coeff ℓ))),
      A=twistedPolynomialSheaf ℓ f → ∀ (unit : IsUnit (ℓ : Polynomial k)) (lisse : IsLisseOfRank A d)
      {G : Type} [Group G] [Finite G] [TopologicalSpace G] [DiscreteTopology G]
      (g : FiniteEtaleFundamentalGroup x →* G), Continuous g →
      ∀ (ρ : Representation (AlgebraicClosure (Coeff ℓ)) G (Fin d → AlgebraicClosure (Coeff ℓ))),
      let r := std.realization x A d unit lisse
      let V := scalarExtension (AlgebraicClosure (Coeff ℓ)) r.basis r.action
      (∃ e : (Fin d → AlgebraicClosure (Coeff ℓ)) ≃ₗ[AlgebraicClosure (Coeff ℓ)] (Fin d → AlgebraicClosure (Coeff ℓ)),
        ∀ s v,e (V (C.loop s) v)=(ρ.comp g) (C.loop s) (e v)) → Nonempty (Representation.Equiv V (ρ.comp g))

end Katz.PolynomialFourier
