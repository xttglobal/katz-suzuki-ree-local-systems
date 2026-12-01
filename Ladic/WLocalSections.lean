/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import Ladic.LocalizationPointSpread
public import Ladic.HenselianWStrictAscent
public import Ladic.StrictHenselianEtaleSection

@[expose] public section
open scoped TensorProduct
universe u
namespace Ladic
set_option backward.isDefEq.respectTransparency false

/-- Over a ring with split open covers, local points at every maximal ideal
of a finitely presented algebra combine into a global algebra section. -/
theorem algHom_of_localized_maximal (R A : Type u) [CommRing R] [CommRing A]
    [Algebra R A] [Algebra.FinitePresentation R A]
    (hR : HasSplitOpenCovers (PrimeSpectrum R))
    (h : ∀ (m : Ideal R) [m.IsMaximal], Nonempty (A →ₐ[R] Localization.AtPrime m)) :
    Nonempty (A →ₐ[R] R) := by
  classical
  let ι := {s : R // Nonempty (A →ₐ[R] Localization.Away s)}
  let U (s : ι) : Set (PrimeSpectrum R) := PrimeSpectrum.basicOpen s.1
  have hc (x : PrimeSpectrum R) : ∃ s, x ∈ U s := by
    obtain ⟨m, hm, hxm⟩ := Ideal.exists_le_maximal x.asIdeal x.isPrime.ne_top
    haveI := hm
    obtain ⟨f⟩ := h m
    obtain ⟨s, hs, g, _⟩ := finitePresentation_localization_point_spread R A m.primeCompl f
    exact ⟨⟨s, ⟨g⟩⟩, fun hx => hs (hxm hx)⟩
  obtain ⟨t, e, he, hsub⟩ := splitCover_idempotent_refinement R hR U
    (fun s => (PrimeSpectrum.basicOpen s.1).isOpen) hc
  let S (i : t) := R ⧸ Ideal.span {1 - e i}
  let q (i : t) : R →ₐ[R] S i := Ideal.Quotient.mkₐ R (Ideal.span {1 - e i})
  have hu (i : t) : IsUnit (q i i.1.1) :=
    isUnit_quotient_one_sub_of_basicOpen_le R (e i) i.1.1 (hsub i)
  let g (i : t) : A →ₐ[R] S i :=
    (IsLocalization.Away.liftAlgHom i.1.1 (f := q i) (hu i)).comp i.1.2.some
  exact ⟨(completeOrthogonal_factorAlgEquiv R e he).symm.toAlgHom.comp (AlgHom.pi g)⟩

/-- Global sections of finitely presented algebras over a w-local ring
exist exactly when they exist in every maximal localization. -/
theorem wLocal_algHom_iff_localized_maximal (R A : Type u) [CommRing R] [CommRing A]
    [Algebra R A] [Algebra.FinitePresentation R A] (hR : IsWLocalRing R) :
    Nonempty (A →ₐ[R] R) ↔
      ∀ (m : Ideal R) [m.IsMaximal], Nonempty (A →ₐ[R] Localization.AtPrime m) := by
  refine ⟨?_, algHom_of_localized_maximal R A hR.2⟩
  rintro ⟨f⟩ m _
  exact ⟨(Algebra.ofId R (Localization.AtPrime m)).comp f⟩

/-- The local-to-global direction of Bhatt–Scholze Lemma 2.2.9:
a w-local ring with strictly henselian local rings at closed points is w-strictly local. -/
theorem wStrictLocal_of_strictHenselian_maximal (R : Type u) [CommRing R]
    (hR : IsWLocalRing R)
    (h : ∀ (m : Ideal R) [m.IsMaximal], StrictHenselianLocalRing (Localization.AtPrime m)) :
    IsWStrictLocalRing R := by
  refine ⟨hR, ?_⟩
  intro A _ _ _ _
  apply algHom_of_localized_maximal R A hR.2
  intro m hm
  haveI := h m
  obtain ⟨f⟩ := strictHenselianLocal_etale_nonempty_retraction
    (Localization.AtPrime m) (Localization.AtPrime m ⊗[R] A)
  exact ⟨(f.restrictScalars R).comp Algebra.TensorProduct.includeRight⟩

end Ladic
