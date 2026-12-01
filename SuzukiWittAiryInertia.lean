/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import SuzukiWittAirySource
import SuzukiInfinityRigiditySource
import SuzukiIrreducibleScalarDescent

/-! The local Fourier transform of a length-two Witt character of Swan
conductor m+1 has pure break (m+1)/m. Swan conductors of subobjects
are integral. Since m is coprime to m+1, no proper nonzero subspace
of its rank-m stalk is stable under full inertia. -/
noncomputable section
namespace Katz.WittAiry
open AlgebraicGeometry CategoryTheory Ladic Polynomial Katz.PolynomialFourier Module
open Suzuki Suzuki.GrossMonodromy
set_option autoImplicit false
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 450000
local notation "Coeff" => fourthCoefficientField

/-- The numerical form of the pure-break theorem and integrality of Swan.
It applies to every polynomial Witt character with the indicated reduced
highest pole, and to every choice of coordinates on its Fourier stalk.
See Alpöge et al., *Local systems and Suzuki groups*, introduction and §1,
and Laumon's local Fourier transform. -/
def WittAirySwan : Prop :=
  ∀ {k L Ω : Type} [Field k] [IsAlgClosed k] [CharP k 2] [Field L] [IsAlgClosed L]
    [Field Ω] [IsAlgClosed Ω] [Algebra k L] (ℓ : ℕ) [Fact ℓ.Prime] [NeZero (ℓ : k)],
    ℓ ≠ 2 → ∀ (a b : k[X]) (m : ℕ), 0 < m → ReducedLeadingDegree a b (m+1) →
    ∀ (x : Spec (.of Ω) ⟶ Spec (.of k[X])) (i : CommRingCat.of L ⟶ CommRingCat.of Ω)
      (chart : ExtendedInfinityChart x i) (std : PointedLisseFunctoriality ℓ (Coeff ℓ))
      (A : SheafOfModules (largeCoefficientRing (Spec (.of k[X])) (Coeff ℓ))),
      A = fourierSheaf ℓ a b → ∀ (unit : IsUnit (ℓ : k[X])) (lisse : IsLisseOfRank A m)
      (basis : Basis (Fin m) (Coeff ℓ) ((pointSections (Coeff ℓ) x).obj A)),
      let r := scalarExtension (AlgebraicClosure (Coeff ℓ)) basis (std.realization x A m unit lisse).action
      ∀ U : Submodule (AlgebraicClosure (Coeff ℓ)) (Fin m → AlgebraicClosure (Coeff ℓ)),
        (∀ g u, u ∈ U → r (chart.loop g) u ∈ U) →
          ∃ swan : ℕ, m * swan = (m+1) * finrank (AlgebraicClosure (Coeff ℓ)) U

theorem subspace_of_integralSwan {E : Type*} [Field E] {d : ℕ}
    (U : Submodule E (Fin d → E)) (hs : ∃ sw : ℕ, d*sw = (d+1)*finrank E U) :
    U = ⊥ ∨ U = ⊤ := by
  obtain ⟨s,hs⟩ := hs
  have dv : d ∣ finrank E U := by
    have div : d ∣ (d+1)*finrank E U := ⟨s,hs.symm⟩
    rwa [Nat.add_mul, Nat.one_mul, Nat.dvd_add_right (Nat.dvd_mul_right d _)] at div
  by_cases z : finrank E U = 0
  · exact Or.inl (Submodule.finrank_eq_zero.mp z)
  · apply Or.inr
    apply Submodule.eq_top_of_finrank_eq
    rw [Module.finrank_fin_fun]
    exact le_antisymm (by simpa using U.finrank_le) (Nat.le_of_dvd (Nat.pos_of_ne_zero z) dv)

theorem irreducible_of_fullInertia {E H Γ : Type*} [Field E] [Group H] [Group Γ] {d : ℕ}
    (hd : 0 < d) (r : Representation E Γ (Fin d → E)) (i : H →* Γ)
    {S : Type*} (loop : S → Γ) (full : Set.range loop = i.range)
    (hs : ∀ U : Submodule E (Fin d → E), (∀ g u, u ∈ U → r (loop g) u ∈ U) →
      ∃ swan : ℕ, d*swan = (d+1)*finrank E U) :
    Representation.IsIrreducible (r.comp i) := by
  letI : Nonempty (Fin d) := ⟨⟨0,hd⟩⟩
  letI : Nontrivial (Subrepresentation (r.comp i)) :=
    ⟨⟨⊥, ⊤, fun h => absurd (congrArg Subrepresentation.toSubmodule h) bot_ne_top⟩⟩
  refine ⟨fun U => ?_⟩
  have sw := hs U.toSubmodule (fun g u hu => by
    have he := Set.mem_range_self (f := loop) g
    rw [full] at he
    obtain ⟨h,hh⟩ := he
    rw [← hh]
    exact U.apply_mem_toSubmodule h hu)
  rcases subspace_of_integralSwan U.toSubmodule sw with e | e
  · exact Or.inl (Subrepresentation.toSubmodule_injective e)
  · exact Or.inr (Subrepresentation.toSubmodule_injective e)

end Katz.WittAiry
