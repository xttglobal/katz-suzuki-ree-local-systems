/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import Ladic.HenselianPairIdempotents
public import Mathlib.RingTheory.Idempotents

@[expose] public section
universe u v
namespace Ladic
set_option backward.isDefEq.respectTransparency false

/-- Every finite complete orthogonal family lifts uniquely through a henselian ideal. -/
theorem henselianPair_completeOrthogonal_lift (R : Type u) [CommRing R]
    (I : Ideal R) [HenselianRing R I] {ι : Type v} [Fintype ι]
    (e : ι → R ⧸ I) (he : CompleteOrthogonalIdempotents e) :
    ∃! d : ι → R, CompleteOrthogonalIdempotents d ∧
      ∀ i, Ideal.Quotient.mk I (d i) = e i := by
  classical
  let E := henselianPairIdempotentsOrderIso R I
  let d (i : ι) : R := (E.symm ⟨e i, he.idem i⟩).1
  have hd (i : ι) : IsIdempotentElem (d i) := (E.symm ⟨e i, he.idem i⟩).2
  have hmap (i : ι) : Ideal.Quotient.mk I (d i) = e i :=
    congrArg Subtype.val (E.apply_symm_apply ⟨e i, he.idem i⟩)
  have hi {a b : R} (ha : IsIdempotentElem a) (hb : IsIdempotentElem b)
      (h : Ideal.Quotient.mk I a = Ideal.Quotient.mk I b) : a = b :=
    congrArg Subtype.val ((henselianPair_idempotents_bijective R I).injective
      (a₁ := ⟨a, ha⟩) (a₂ := ⟨b, hb⟩) (Subtype.ext h))
  have ho : OrthogonalIdempotents d := ⟨hd, by
    intro i j hij
    apply hi ((hd i).mul (hd j)) .zero
    rw [map_mul, hmap, hmap, he.ortho hij, map_zero]⟩
  have hc : CompleteOrthogonalIdempotents d := ⟨ho, by
    apply hi ho.isIdempotentElem_sum .one
    rw [map_sum, map_one]
    simpa only [hmap] using he.complete⟩
  refine ⟨d, ⟨hc, hmap⟩, ?_⟩
  intro d' hd'
  funext i
  exact hi (hd'.1.idem i) (hd i) ((hd'.2 i).trans (hmap i).symm)

/-- A finite quotient decomposition lifts to a product decomposition of the ring. -/
theorem henselianPair_product_decomposition (R : Type u) [CommRing R]
    (I : Ideal R) [HenselianRing R I] {ι : Type v} [Fintype ι]
    (e : ι → R ⧸ I) (he : CompleteOrthogonalIdempotents e) :
    ∃ d : ι → R, CompleteOrthogonalIdempotents d ∧
      (∀ i, Ideal.Quotient.mk I (d i) = e i) ∧
      Nonempty (R ≃+* ∀ i, R ⧸ Ideal.span {1 - d i}) := by
  obtain ⟨d, ⟨hd, hmap⟩, _⟩ := henselianPair_completeOrthogonal_lift R I e he
  exact ⟨d, hd, hmap, ⟨RingEquiv.ofBijective _ hd.bijective_pi⟩⟩

end Ladic
