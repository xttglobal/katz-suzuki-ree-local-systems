/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import Ladic.OlivierStrictLocal
public import Ladic.StrictHenselianConsequences
public import Ladic.WeaklyEtaleLocalization

@[expose] public section
universe u
namespace Ladic

/-- A nonzero weakly étale algebra over a separably closed field has a point.
Localizing at a prime reduces this to the strict-local Olivier theorem. -/
theorem sepClosed_weaklyEtale_nonempty_algHom (K A : Type u)
    [Field K] [IsSepClosed K] [CommRing A] [Nontrivial A]
    [Algebra K A] [Algebra.WeaklyEtale K A] : Nonempty (A →ₐ[K] K) := by
  let q : PrimeSpectrum A := Classical.choice inferInstance
  haveI : Algebra.WeaklyEtale A (Localization.AtPrime q.asIdeal) :=
    indEtale_weaklyEtale A _ (localization_isIndEtale q.asIdeal.primeCompl)
  haveI : Algebra.WeaklyEtale K (Localization.AtPrime q.asIdeal) :=
    Algebra.WeaklyEtale.trans K A _
  exact ⟨(strictLocal_weaklyEtale_equiv K (Localization.AtPrime q.asIdeal)).symm.toAlgHom.comp
    (IsScalarTower.toAlgHom K A (Localization.AtPrime q.asIdeal))⟩

end Ladic
