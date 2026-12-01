/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import Ladic.HenselianWLocalEtale
public import Mathlib.RingTheory.Flat.FaithfullyFlat.Basic

@[expose] public section
open scoped TensorProduct
universe u
namespace Ladic
set_option backward.isDefEq.respectTransparency false

/-- W-strict locality: w-locality and splitting of every faithfully flat étale algebra,
as in Bhatt–Scholze Definition 2.2.1(2). -/
def IsWStrictLocalRing (R : Type u) [CommRing R] : Prop :=
  IsWLocalRing R ∧ ∀ (A : Type u) [CommRing A] [Algebra R A]
    [Algebra.Etale R A] [Module.FaithfullyFlat R A], Nonempty (A →ₐ[R] R)

/-- W-strict locality ascends through a henselian quotient, BS Lemma 2.2.13, ascent direction. -/
theorem henselianPair_wStrictLocal_of_quotient (R : Type u) [CommRing R]
    (I : Ideal R) [HenselianRing R I] (h : IsWStrictLocalRing (R ⧸ I)) :
    IsWStrictLocalRing R := by
  refine ⟨henselianPair_wLocal_of_quotient R I h.1, ?_⟩
  intro A _ _ _ _
  obtain ⟨f⟩ := h.2 ((R ⧸ I) ⊗[R] A)
  let f' : A →ₐ[R] R ⧸ I := (f.restrictScalars R).comp Algebra.TensorProduct.includeRight
  obtain ⟨g, _⟩ := (henselianPair_wLocal_etale_comp_bijective R A I h.1).surjective f'
  exact ⟨g⟩

end Ladic
