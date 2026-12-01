/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import Ladic.QuadraticKummerEtale
public import Ladic.ProetaleCover
public import Mathlib.AlgebraicGeometry.Morphisms.Etale
public import Mathlib.AlgebraicGeometry.Morphisms.Finite

@[expose] public section

/-! The quadratic Kummer cover is finite, etale and surjective in characteristic three. Its
rank calculation is in the compatibility entry point. -/

namespace Ladic

open CategoryTheory AlgebraicGeometry

universe u

variable {A : Type u} [CommRing A] [Nontrivial A] [CharP A 3]

noncomputable def quadraticKummerCover (f : Aˣ) : Scheme := Spec (CommRingCat.of (QuadraticKummerAlgebra (f : A)))

noncomputable def quadraticKummerCoverMap (f : Aˣ) : quadraticKummerCover f ⟶ Spec (CommRingCat.of A) :=
  Spec.map (CommRingCat.ofHom (algebraMap A (QuadraticKummerAlgebra (f : A))))

instance quadraticKummerCover_finite (f : Aˣ) : IsFinite (quadraticKummerCoverMap f) := by
  change IsFinite (Spec.map (CommRingCat.ofHom (algebraMap A (QuadraticKummerAlgebra (f : A)))))
  rw [IsFinite.SpecMap_iff]
  exact RingHom.finite_algebraMap.mpr inferInstance

instance quadraticKummerCover_etale (f : Aˣ) : AlgebraicGeometry.Etale (quadraticKummerCoverMap f) := by
  change AlgebraicGeometry.Etale (Spec.map (CommRingCat.ofHom (algebraMap A (QuadraticKummerAlgebra (f : A)))))
  rw [HasRingHomProperty.Spec_iff (P := @AlgebraicGeometry.Etale)]
  exact RingHom.etale_algebraMap.mpr inferInstance

instance quadraticKummerCover_surjective (f : Aˣ) : Surjective (quadraticKummerCoverMap f) := by
  have hh : (algebraMap A (QuadraticKummerAlgebra (f : A))).FaithfullyFlat :=
    RingHom.faithfullyFlat_algebraMap_iff.mpr inferInstance
  exact ((flat_and_surjective_SpecMap_iff (CommRingCat.ofHom (algebraMap A (QuadraticKummerAlgebra (f : A))))).mpr hh).2

noncomputable def quadraticKummerProetaleObject (f : Aˣ) : (Spec (.of A)).ProEt :=
  Scheme.ProEt.mk (quadraticKummerCoverMap f)

theorem quadraticKummerProetaleObject_coversTop (f : Aˣ) :
    (Scheme.ProEt.topology (Spec (.of A))).CoversTop (fun _ : Unit => quadraticKummerProetaleObject f) := by
  haveI : Etale (quadraticKummerProetaleObject f).hom := inferInstanceAs (Etale (quadraticKummerCoverMap f))
  haveI : Surjective (quadraticKummerProetaleObject f).hom := inferInstanceAs (Surjective (quadraticKummerCoverMap f))
  exact proetale_etale_surjective_coversTop _

end Ladic
