/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import Ladic.IndEtaleProductSections
public import Ladic.EtaleCoverEnvelope
public import Ladic.EtaleFamilyFiniteCover

@[expose] public section
open CategoryTheory Opposite AlgebraicGeometry AlgebraicGeometry.Scheme
universe u v
namespace Ladic
set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true

/-- The small proetale object supplied by the etale envelope. -/
noncomputable def etaleEnvelopeProetale (R : Type u) [CommRing R] : (Spec (.of R)).ProEt :=
  (indEtaleAlgebraSpec R).obj (.op
    ⟨etaleCoverEnvelope R, (etaleCoverEnvelope_isIndEtale_faithfullyFlat R).1⟩)

/-- This single object is a covering object of the small site. -/
theorem etaleEnvelopeProetale_coversTop (R : Type u) [CommRing R] :
    (ProEt.topology (Spec (.of R))).CoversTop (fun _ : Unit => etaleEnvelopeProetale R) := by
  haveI : QuasiCompact (etaleEnvelopeProetale R).hom :=
    inferInstanceAs (QuasiCompact (Spec.map (CommRingCat.ofHom
      (algebraMap R (etaleCoverEnvelope R)))))
  haveI : Surjective (etaleEnvelopeProetale R).hom :=
    ((flat_and_surjective_SpecMap_iff (CommRingCat.ofHom
      (algebraMap R (etaleCoverEnvelope R)))).mpr
      (RingHom.faithfullyFlat_algebraMap_iff.mpr
        (etaleCoverEnvelope_isIndEtale_faithfullyFlat R).2)).2
  exact proetale_quasiCompact_surjective_coversTop _

/-- Any sheaf with sections on a finite affine etale cover has a section
on the same envelope, by product gluing followed by restriction. -/
theorem etaleEnvelope_section_of_finite_cover (R : Type u) [CommRing R]
    (F : Sheaf (ProEt.topology (Spec (.of R))) (Type v))
    {n : ℕ} (B : Fin n → EtaleAlgebra R)
    (hs : ∀ x : PrimeSpectrum R, ∃ k,
      x ∈ Set.range (PrimeSpectrum.comap (algebraMap R (B k).obj)))
    (ht : ∀ k, Nonempty (F.obj.obj
      (op ((indEtaleAlgebraSpec R).obj (.op
        ⟨(B k).obj, etale_isIndEtale R (B k).obj⟩))))) :
    Nonempty (F.obj.obj (op (etaleEnvelopeProetale R))) := by
  classical
  let D (k : ULift.{u} (Fin n)) : IndEtaleAlgebra R :=
    ⟨(B k.down).obj, etale_isIndEtale R (B k.down).obj⟩
  haveI (k : ULift.{u} (Fin n)) : Algebra.Etale R (D k).obj := (B k.down).property
  have hs' : ∀ x : PrimeSpectrum R, ∃ k : ULift.{u} (Fin n),
      x ∈ Set.range (PrimeSpectrum.comap (algebraMap R (D k).obj)) := by
    intro x
    obtain ⟨k, hk⟩ := hs x
    exact ⟨⟨k⟩, hk⟩
  haveI := etaleFamily_pi_faithfullyFlat R (fun k => (D k).obj) hs'
  obtain ⟨t, _, _⟩ := indEtaleProductSheaf_glue R D F
    (fun k => Classical.choice (ht k.down))
  let E : IndEtaleAlgebra R :=
    ⟨etaleCoverEnvelope R, (etaleCoverEnvelope_isIndEtale_faithfullyFlat R).1⟩
  let q : indEtaleAlgebraPi R D ⟶ E := ObjectProperty.homMk
    (CommAlgCat.ofHom (etaleCoverEnvelope_map R (∀ k, (D k).obj)))
  exact ⟨F.obj.map ((indEtaleAlgebraSpec R).map q.op).op t⟩

end Ladic
