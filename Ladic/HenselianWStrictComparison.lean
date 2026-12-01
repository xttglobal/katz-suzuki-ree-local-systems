/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import Ladic.HenselianWStrictAscent
public import Ladic.EtaleSurjectiveLift
public import Mathlib.RingTheory.Flat.FaithfullyFlat.Algebra

@[expose] public section
open scoped TensorProduct
universe u
namespace Ladic
set_option backward.isDefEq.respectTransparency false

/-- A flat algebra mapping to a faithfully flat algebra over a Jacobson quotient is faithfully flat. -/
theorem faithfullyFlat_of_map_to_jacobson_quotient (R A B : Type u)
    [CommRing R] [CommRing A] [CommRing B] [Algebra R A] [Module.Flat R A]
    (I : Ideal R) (hI : I ≤ Ideal.jacobson ⊥)
    [Algebra (R ⧸ I) B] [Algebra R B] [IsScalarTower R (R ⧸ I) B]
    [Module.FaithfullyFlat (R ⧸ I) B] (f : A →ₐ[R] B) : Module.FaithfullyFlat R A := by
  constructor
  intro m hm
  haveI : m.IsMaximal := hm
  have hIm : I ≤ m := hI.trans (sInf_le (show (⊥ : Ideal R) ≤ m ∧ m.IsMaximal from
    ⟨bot_le, hm⟩))
  have hk : RingHom.ker (Ideal.Quotient.mk I) ≤ m := by simpa using hIm
  haveI : (m.map (Ideal.Quotient.mk I)).IsMaximal :=
    Ideal.IsMaximal.map_of_surjective_of_ker_le Ideal.Quotient.mk_surjective hk
  intro htop
  rw [Ideal.smul_top_eq_map, Submodule.restrictScalars_eq_top_iff] at htop
  have hB : m.map (algebraMap R B) = ⊤ := by
    rw [← f.comp_algebraMap, ← Ideal.map_map, htop, Ideal.map_top]
  have hquot : (m.map (Ideal.Quotient.mk I)).map (algebraMap (R ⧸ I) B) = ⊤ := by
    rw [Ideal.map_map]
    change m.map ((algebraMap (R ⧸ I) B).comp (algebraMap R (R ⧸ I))) = ⊤
    rw [← IsScalarTower.algebraMap_eq R (R ⧸ I) B]
    exact hB
  have heq : m.map (Ideal.Quotient.mk I) = ⊤ := by
    rw [← Ideal.comap_map_eq_self_of_faithfullyFlat (B := B) (m.map (Ideal.Quotient.mk I)),
      hquot, Ideal.comap_top]
  exact (show (m.map (Ideal.Quotient.mk I)).IsMaximal from inferInstance).ne_top heq

/-- Faithfully flat étale algebras lift across a quotient by a Jacobson ideal. -/
theorem faithfullyFlat_etale_lift_jacobson (R B : Type u) [CommRing R] [CommRing B]
    (I : Ideal R) (hI : I ≤ Ideal.jacobson ⊥) [Algebra (R ⧸ I) B]
    [Algebra.Etale (R ⧸ I) B] [Module.FaithfullyFlat (R ⧸ I) B] :
    ∃ (A : Type u) (_ : CommRing A) (_ : Algebra R A), Algebra.Etale R A ∧
      Module.FaithfullyFlat R A ∧ Nonempty ((R ⧸ I) ⊗[R] A ≃ₐ[R ⧸ I] B) := by
  letI : Algebra R B := Algebra.compHom B (Ideal.Quotient.mk I)
  haveI : IsScalarTower R (R ⧸ I) B := .of_algebraMap_eq (fun _ => rfl)
  obtain ⟨A, hA, hRA, hE, ⟨e⟩⟩ := etale_exists_lift_of_surjective R (R ⧸ I) B
    Ideal.Quotient.mk_surjective
  letI := hA
  letI := hRA
  haveI := hE
  let f : A →ₐ[R] B := (e.toAlgHom.restrictScalars R).comp Algebra.TensorProduct.includeRight
  exact ⟨A, hA, hRA, hE, faithfullyFlat_of_map_to_jacobson_quotient R A B I hI f, ⟨e⟩⟩

/-- W-strict locality descends through a henselian quotient, BS Lemma 2.2.13, converse direction. -/
theorem henselianPair_wStrictLocal_quotient (R : Type u) [CommRing R]
    (I : Ideal R) [HenselianRing R I] (h : IsWStrictLocalRing R) :
    IsWStrictLocalRing (R ⧸ I) := by
  refine ⟨(henselianPair_wLocal_iff_quotient R I).mp h.1, ?_⟩
  intro B _ _ _ _
  obtain ⟨A, hA, hRA, hE, hF, ⟨e⟩⟩ :=
    faithfullyFlat_etale_lift_jacobson R B I HenselianRing.jac
  letI := hA
  letI := hRA
  haveI := hE
  haveI := hF
  obtain ⟨g⟩ := h.2 A
  let G : (R ⧸ I) ⊗[R] A →ₐ[R ⧸ I] R ⧸ I :=
    Algebra.TensorProduct.lift (Algebra.ofId (R ⧸ I) (R ⧸ I))
      ((Ideal.Quotient.mkₐ R I).comp g) (fun _ _ => Commute.all _ _)
  exact ⟨G.comp e.symm.toAlgHom⟩

/-- W-strict locality is invariant under henselian quotients, Bhatt–Scholze Lemma 2.2.13. -/
theorem henselianPair_wStrictLocal_iff_quotient (R : Type u) [CommRing R]
    (I : Ideal R) [HenselianRing R I] :
    IsWStrictLocalRing R ↔ IsWStrictLocalRing (R ⧸ I) :=
  ⟨henselianPair_wStrictLocal_quotient R I, henselianPair_wStrictLocal_of_quotient R I⟩

end Ladic
