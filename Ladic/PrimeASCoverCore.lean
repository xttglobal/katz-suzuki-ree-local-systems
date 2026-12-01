/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import Ladic.PrimeASEtale
public import Ladic.ProetaleCover
public import Mathlib.AlgebraicGeometry.Morphisms.Etale
public import Mathlib.AlgebraicGeometry.Morphisms.Finite

@[expose] public section

/-! The presented Artin–Schreier algebra defines a surjective finite étale morphism
of affine schemes. The rank calculation is in the compatibility entry point.
-/

namespace Ladic

open CategoryTheory AlgebraicGeometry

universe u

variable (p : ℕ) [Fact p.Prime] {A : Type u} [CommRing A] [Nontrivial A] [CharP A p]

noncomputable def primeASCover (f : A) : Scheme := Spec (CommRingCat.of (PrimeASAlgebra p f))

noncomputable def primeASCoverMap (f : A) : primeASCover p f ⟶ Spec (CommRingCat.of A) :=
  Spec.map (CommRingCat.ofHom (algebraMap A (PrimeASAlgebra p f)))

instance primeASCover_finite (f : A) : IsFinite (primeASCoverMap p f) := by
  change IsFinite (Spec.map (CommRingCat.ofHom (algebraMap A (PrimeASAlgebra p f))))
  rw [IsFinite.SpecMap_iff]
  exact RingHom.finite_algebraMap.mpr inferInstance

instance primeASCover_etale (f : A) : AlgebraicGeometry.Etale (primeASCoverMap p f) := by
  change AlgebraicGeometry.Etale (Spec.map (CommRingCat.ofHom (algebraMap A (PrimeASAlgebra p f))))
  rw [HasRingHomProperty.Spec_iff (P := @AlgebraicGeometry.Etale)]
  exact RingHom.etale_algebraMap.mpr inferInstance

instance primeASCover_surjective (f : A) : Surjective (primeASCoverMap p f) := by
  have hh : (algebraMap A (PrimeASAlgebra p f)).FaithfullyFlat :=
    RingHom.faithfullyFlat_algebraMap_iff.mpr inferInstance
  exact ((flat_and_surjective_SpecMap_iff (CommRingCat.ofHom (algebraMap A (PrimeASAlgebra p f)))).mpr hh).2

noncomputable def primeASProetaleObject (f : A) : (Spec (.of A)).ProEt :=
  Scheme.ProEt.mk (primeASCoverMap p f)

theorem primeASProetaleObject_coversTop (f : A) :
    (Scheme.ProEt.topology (Spec (.of A))).CoversTop (fun _ : Unit => primeASProetaleObject p f) := by
  haveI : Etale (primeASProetaleObject p f).hom := inferInstanceAs (Etale (primeASCoverMap p f))
  haveI : Surjective (primeASProetaleObject p f).hom := inferInstanceAs (Surjective (primeASCoverMap p f))
  exact proetale_etale_surjective_coversTop _

end Ladic
