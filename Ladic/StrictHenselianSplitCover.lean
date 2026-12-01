/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import Ladic.SplitCoverStability
public import Ladic.HenselianFiniteExtension
public import Ladic.StrictHenselianIntegralExtension

@[expose] public section
open IsLocalRing
open scoped TensorProduct
universe u
namespace Ladic
set_option backward.isDefEq.respectTransparency false

/-- A strictly henselian local ring splits every faithfully flat weakly étale
algebra cover. Choose a prime over the closed point and apply Olivier's theorem. -/
theorem strictHenselianLocal_splitCovers (R : Type u) [CommRing R]
    [StrictHenselianLocalRing R] : HasSplitWeaklyEtaleCovers R := by
  intro B _ _ _ _
  obtain ⟨q, hq⟩ := PrimeSpectrum.comap_surjective_of_faithfullyFlat
    (A := R) (B := B) ⟨maximalIdeal R, inferInstance⟩
  have hqm : q.asIdeal.comap (algebraMap R B) = maximalIdeal R :=
    congrArg PrimeSpectrum.asIdeal hq
  haveI : Algebra.WeaklyEtale B (Localization.AtPrime q.asIdeal) :=
    indEtale_weaklyEtale B _ (localization_isIndEtale q.asIdeal.primeCompl)
  haveI : Algebra.WeaklyEtale R (Localization.AtPrime q.asIdeal) :=
    Algebra.WeaklyEtale.trans R B _
  haveI : IsLocalHom (algebraMap R (Localization.AtPrime q.asIdeal)) := by
    refine ⟨fun x hx => notMem_maximalIdeal.mp ?_⟩
    have hx' : IsUnit (algebraMap B (Localization.AtPrime q.asIdeal)
        (algebraMap R B x)) := by
      simpa only [← IsScalarTower.algebraMap_apply R B (Localization.AtPrime q.asIdeal)]
        using hx
    have hn := (IsLocalization.AtPrime.isUnit_to_map_iff
      (Localization.AtPrime q.asIdeal) q.asIdeal (algebraMap R B x)).mp hx'
    change algebraMap R B x ∉ q.asIdeal at hn
    simpa only [← hqm, Ideal.mem_comap] using hn
  exact ⟨(strictLocal_weaklyEtale_equiv R (Localization.AtPrime q.asIdeal)).symm.toAlgHom.comp
    (IsScalarTower.toAlgHom R B (Localization.AtPrime q.asIdeal))⟩

/-- A finite local algebra over a strictly henselian local ring is strictly
henselian, including ramified and nonreduced finite algebras. -/
theorem strictHenselian_finite_local_extension (R B : Type u)
    [CommRing R] [StrictHenselianLocalRing R] [CommRing B] [IsLocalRing B]
    [Algebra R B] [Module.Finite R B] : StrictHenselianLocalRing B := by
  haveI : HenselianLocalRing B := henselian_finite_local_extension R B
  haveI : IsLocalHom (algebraMap R B) := integral_domain_local_map R B
  haveI := integral_local_residue_isIntegral R B
  exact { residue_isSepClosed := Algebra.IsAlgebraic.isSepClosed (F := ResidueField R) }

/-- Finite-product decomposition into strictly henselian local rings. This
supplies the local algebra part of Stacks 61.11.6 (tag 0986). -/
theorem strictHenselian_finite_product (R S : Type u)
    [CommRing R] [StrictHenselianLocalRing R] [CommRing S]
    [Algebra R S] [Module.Finite R S] :
    ∃ (_ : Fintype (MaximalSpectrum S)) (e : MaximalSpectrum S → S),
      (∀ M, StrictHenselianLocalRing (S ⧸ Ideal.span {1 - e M})) ∧
      Nonempty (S ≃ₐ[R] ∀ M, S ⧸ Ideal.span {1 - e M}) := by
  obtain ⟨hfin, e, hlocal, hfinite, hprod⟩ := henselian_finite_product_local R S
  refine ⟨hfin, e, ?_, hprod⟩
  intro M
  haveI := hlocal M
  haveI := hfinite M
  exact strictHenselian_finite_local_extension R _

/-- Every finite algebra over a strictly henselian local ring splits arbitrary
faithfully flat weakly étale covers. No étaleness or reducedness is required of
the finite algebra itself. -/
theorem finite_strictHenselian_splitCovers (R S : Type u)
    [CommRing R] [StrictHenselianLocalRing R] [CommRing S]
    [Algebra R S] [Module.Finite R S] : HasSplitWeaklyEtaleCovers S := by
  classical
  obtain ⟨hfin, e, hlocal, ⟨E⟩⟩ := strictHenselian_finite_product R S
  let F (M : MaximalSpectrum S) := S ⧸ Ideal.span {1 - e M}
  letI (M : MaximalSpectrum S) : StrictHenselianLocalRing (F M) := hlocal M
  exact splitWeaklyEtaleCovers_of_ringEquiv E.symm.toRingEquiv
    (splitWeaklyEtaleCovers_pi F (fun M => strictHenselianLocal_splitCovers (F M)))

end Ladic
