/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Full.CurveModel.Cotangent
import Mathlib.AlgebraicGeometry.Morphisms.Smooth
import Mathlib.RingTheory.Etale.Kaehler
import Mathlib.RingTheory.Spectrum.Prime.FreeLocus
import Mathlib.RingTheory.Kaehler.Basic

/-! Local rings of a scheme smooth over a field `k`: formally smooth,
essentially of finite type, with free Kähler differentials whose rank is read
off the differentials of an affine chart. -/
noncomputable section
namespace Full.CurveModel
open CategoryTheory AlgebraicGeometry IsLocalRing KaehlerDifferential
universe u

variable {k : Type u} [Field k] {P : Scheme.{u}} (p : P ⟶ Spec (.of k))

/-- The `k`-algebra structure on a stalk of a `k`-scheme. -/
def stalkRingHom (y : P) : k →+* P.presheaf.stalk y :=
  (P.presheaf.germ ⊤ y trivial).hom.comp (p.appTop.hom.comp (Scheme.ΓSpecIso (.of k)).inv.hom)

/-- The `k`-algebra structure on the sections over an open. -/
def sectionRingHom (V : P.Opens) : k →+* Γ(P, V) :=
  (p.appLE ⊤ V le_top).hom.comp (Scheme.ΓSpecIso (.of k)).inv.hom

theorem germ_comp_sectionRingHom (V : P.Opens) (z : P) (hz : z ∈ V) :
    (P.presheaf.germ V z hz).hom.comp (sectionRingHom p V) = stalkRingHom p z := by
  ext a
  simp only [sectionRingHom, stalkRingHom, RingHom.comp_apply, Scheme.Hom.appLE]
  change (P.presheaf.germ V z hz) ((P.presheaf.map (homOfLE _).op) _) = _
  rw [← CommRingCat.comp_apply, TopCat.Presheaf.germ_res]
  rfl

set_option backward.isDefEq.respectTransparency false in
theorem smooth_stalk_data [Smooth p] (V : P.Opens) (hV : IsAffineOpen V) (z : P) (hz : z ∈ V) :
    letI := (stalkRingHom p z).toAlgebra
    letI := (sectionRingHom p V).toAlgebra
    Algebra.FormallySmooth k (P.presheaf.stalk z) ∧ Algebra.EssFiniteType k (P.presheaf.stalk z) ∧
      Module.Free (P.presheaf.stalk z) Ω[P.presheaf.stalk z⁄k] ∧
      Module.Finite (P.presheaf.stalk z) Ω[P.presheaf.stalk z⁄k] ∧
      Module.finrank (P.presheaf.stalk z) Ω[P.presheaf.stalk z⁄k] =
        Module.rankAtStalk (R := Γ(P, V)) Ω[Γ(P, V)⁄k] (hV.primeIdealOf ⟨z, hz⟩) ∧
      Module.Finite Γ(P, V) Ω[Γ(P, V)⁄k] ∧ Module.Flat Γ(P, V) Ω[Γ(P, V)⁄k] := by
  letI : Algebra k (P.presheaf.stalk z) := (stalkRingHom p z).toAlgebra
  letI : Algebra k Γ(P, V) := (sectionRingHom p V).toAlgebra
  letI : Algebra Γ(P, V) (P.presheaf.stalk z) := (P.presheaf.germ V z hz).hom.toAlgebra
  haveI : IsScalarTower k Γ(P, V) (P.presheaf.stalk z) :=
    IsScalarTower.of_algebraMap_eq' (germ_comp_sectionRingHom p V z hz).symm
  -- the chart is smooth over `k`
  have hsm : (p.appLE ⊤ V le_top).hom.Smooth :=
    HasRingHomProperty.appLE @Smooth p ‹_› ⟨⊤, isAffineOpen_top _⟩ ⟨V, hV⟩ le_top
  have hsmk : (sectionRingHom p V).Smooth :=
    RingHom.Smooth.comp (RingHom.Smooth.of_bijective
      (ConcreteCategory.bijective_of_isIso (Scheme.ΓSpecIso (.of k)).inv)) hsm
  haveI : Algebra.Smooth k Γ(P, V) := hsmk
  haveI : IsLocalization.AtPrime (P.presheaf.stalk z) (hV.primeIdealOf ⟨z, hz⟩).asIdeal :=
    hV.isLocalization_stalk ⟨z, hz⟩
  haveI : Algebra.FormallyEtale Γ(P, V) (P.presheaf.stalk z) :=
    Algebra.FormallyEtale.of_isLocalization (hV.primeIdealOf ⟨z, hz⟩).asIdeal.primeCompl
  haveI : Algebra.FormallySmooth k (P.presheaf.stalk z) :=
    Algebra.FormallySmooth.comp k Γ(P, V) _
  haveI : Algebra.EssFiniteType Γ(P, V) (P.presheaf.stalk z) :=
    Algebra.EssFiniteType.of_isLocalization _ (hV.primeIdealOf ⟨z, hz⟩).asIdeal.primeCompl
  haveI : Algebra.EssFiniteType k (P.presheaf.stalk z) :=
    Algebra.EssFiniteType.comp k Γ(P, V) _
  haveI : Module.Free (P.presheaf.stalk z) Ω[P.presheaf.stalk z⁄k] :=
    Module.free_of_flat_of_isLocalRing
  refine ⟨inferInstance, inferInstance, inferInstance, inferInstance, ?_, inferInstance,
    inferInstance⟩
  have hbc := KaehlerDifferential.isBaseChange_of_formallyEtale k Γ(P, V) (P.presheaf.stalk z)
  exact (congrFun (Module.rankAtStalk_eq_finrank_of_free (R := P.presheaf.stalk z)
      (M := Ω[P.presheaf.stalk z⁄k])) (closedPoint _)).symm.trans
      ((Module.rankAtStalk_isBaseChange hbc (closedPoint _)).trans (by
        rw [hV.primeIdealOf_eq_map_closedPoint]; rfl))

set_option backward.isDefEq.respectTransparency false in
/-- On a scheme smooth over a perfect field, the cotangent space at `y` has
dimension at most the rank of the differentials at any generization `η` of `y`. -/
theorem finrank_cotangentSpace_le_of_specializes {k : Type u} [Field k] [PerfectField k]
    {P : Scheme.{u}} (p : P ⟶ Spec (.of k)) [Smooth p] {η y : P} (h : η ⤳ y) :
    letI := (stalkRingHom p η).toAlgebra
    Module.finrank (ResidueField (P.presheaf.stalk y)) (CotangentSpace (P.presheaf.stalk y)) ≤
      Module.finrank (P.presheaf.stalk η) Ω[P.presheaf.stalk η⁄k] := by
  obtain ⟨_, ⟨V, hV, rfl⟩, hyV, -⟩ :=
    P.isBasis_affineOpens.exists_subset_of_mem_open (Set.mem_univ y) isOpen_univ
  have hηV : η ∈ V := h.mem_open V.2 hyV
  obtain ⟨hfs, hess, hfree, hfin, hrank, hfinB, hflatB⟩ := smooth_stalk_data p V hV y hyV
  obtain ⟨-, -, -, -, hrankη, -, -⟩ := smooth_stalk_data p V hV η hηV
  letI : Algebra k (P.presheaf.stalk y) := (stalkRingHom p y).toAlgebra
  letI : Algebra k (P.presheaf.stalk η) := (stalkRingHom p η).toAlgebra
  letI : Algebra k Γ(P, V) := (sectionRingHom p V).toAlgebra
  haveI := hfs; haveI := hess; haveI := hfree; haveI := hfin; haveI := hfinB; haveI := hflatB
  haveI : Algebra.EssFiniteType k (ResidueField (P.presheaf.stalk y)) :=
    Algebra.EssFiniteType.of_surjective (IsScalarTower.toAlgHom k (P.presheaf.stalk y) _)
      Ideal.Quotient.mk_surjective
  haveI : Algebra.FormallySmooth k (ResidueField (P.presheaf.stalk y)) := inferInstance
  have hle : hV.primeIdealOf ⟨η, hηV⟩ ≤ hV.primeIdealOf ⟨y, hyV⟩ := by
    have hs : (⟨η, hηV⟩ : V) ⤳ ⟨y, hyV⟩ := Topology.IsInducing.subtypeVal.specializes_iff.mp h
    exact (PrimeSpectrum.le_iff_specializes _ _).mpr (hs.map hV.isoSpec.hom.continuous)
  calc Module.finrank (ResidueField (P.presheaf.stalk y)) (CotangentSpace (P.presheaf.stalk y))
      ≤ Module.finrank (P.presheaf.stalk y) Ω[P.presheaf.stalk y⁄k] :=
        finrank_cotangentSpace_le (R := k)
    _ = _ := by
      rw [hrank, hrankη]
      exact (Module.rankAtStalk_eq_of_le_of_finite_of_flat _ hle).symm

end Full.CurveModel
