/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import SuzukiWittAirySource
import SuzukiInfinityRigiditySource
import SuzukiGrossMonodromyCoefficients

/-! Physical rigidity of the Fourier transform of a rank-one Witt sheaf.
In Šuch, *Monodromy of Airy and Kloosterman sheaves*, Proposition 7.4
gives local irreducibility. For input Swan conductor d+1>2, Proposition
7.5(3),(6) gives vanishing of inertia invariants and of compactly
supported cohomology of the trace-zero endomorphism sheaf. The proof
on p. 422 identifies this as rigidity. Thus the middle-extension
endomorphism sheaf has index two. Katz, *Rigid Local Systems*, Theorem
5.0.2 gives physical rigidity against every lisse competitor on the
affine line. Its hypothesis compares full inertia at infinity.

AKNOT, *Local systems and Suzuki groups*, introduction and §1 give the
rank-one Artin–Schreier–Witt input and d+1=(q₀+1)(q+1−2q₀) for the
original candidate. Their §5 studies induction and primitivity.
Katz, *Exponential sums, Ree groups and Suzuki groups*, also states
rigidity of the original affine Fourier sheaf in §4.

The proposition below supplies the published theorem in the library's
pointed continuous-coefficient sheaf model. Its input is a general pair
of Witt polynomials over the algebraic closure of F₂, with odd leading
degree in the second coordinate. The geometric constant twist of AKNOT
acts trivially on the geometric fundamental group.

https://doi.org/10.1215/S0012-7094-00-10332-8
https://web.math.princeton.edu/~nmk/wholebookRLScorr.pdf
https://people.math.harvard.edu/~alpoge/papers/local%20systems%20and%20suzuki%20groups.pdf
https://web.math.princeton.edu/~nmk/suzuki19.pdf
-/
noncomputable section
namespace Katz.WittAiry
open CategoryTheory AlgebraicGeometry Ladic Polynomial Suzuki Suzuki.GrossMonodromy
open Katz.PolynomialFourier
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
local notation "k" => GeometricConstants
local notation "T" ℓ => fourthCoefficientField ℓ

def WittAiryPhysicalRigidity : Prop :=
  ∀ {L Ω : Type} [Field L] [IsAlgClosed L] [Field Ω] [IsAlgClosed Ω] [Algebra k L]
    (ℓ : ℕ) [Fact ℓ.Prime] [NeZero (ℓ : k)], ℓ ≠ 2 →
    ∀ (a b : k[X]) (d : ℕ), 2 ≤ d → ReducedLeadingDegree a b (d+1) →
    ∀ (x : Spec (.of Ω) ⟶ Spec (.of k[X])) (i : CommRingCat.of L ⟶ CommRingCat.of Ω)
      (D : ExtendedInfinityChart x i) (std : PointedLisseFunctoriality ℓ (T ℓ))
      (S : SheafOfModules (largeCoefficientRing (Spec (.of k[X])) (T ℓ))),
      S = fourierSheaf ℓ a b → ∀ (unit : IsUnit (ℓ : k[X])) (lisse : IsLisseOfRank S d)
      (basis : Module.Basis (Fin d) (T ℓ) ((pointSections (T ℓ) x).obj S))
      {G : Type} [Group G] [Finite G] [TopologicalSpace G] [DiscreteTopology G]
      (g : FiniteEtaleFundamentalGroup x →* G), Continuous g →
      ∀ (ρ : Representation (AlgebraicClosure (T ℓ)) G (Fin d → AlgebraicClosure (T ℓ))),
        let p := std.realization x S d unit lisse
        let R := scalarExtension (AlgebraicClosure (T ℓ)) basis p.action
        (∃ e : (Fin d → AlgebraicClosure (T ℓ)) ≃ₗ[AlgebraicClosure (T ℓ)] (Fin d → AlgebraicClosure (T ℓ)),
          ∀ s v,e (R (D.loop s) v) = (ρ.comp g) (D.loop s) (e v)) →
          Nonempty (Representation.Equiv R (ρ.comp g))

end Katz.WittAiry
