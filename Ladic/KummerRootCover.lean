/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import Ladic.KummerRootAlgebraEtale
public import Ladic.ProetaleCover
public import Mathlib.AlgebraicGeometry.Morphisms.Etale
public import Mathlib.AlgebraicGeometry.Morphisms.Finite

@[expose] public noncomputable section
open CategoryTheory AlgebraicGeometry AlgebraicGeometry.Scheme
universe u
namespace Ladic

/-! The affine covering used in the Kummer sequence, Stacks 03PK, Lemma
59.28.1. The root, finite flatness and etaleness are constructed; local
solvability is. -/

variable {R : Type u} [CommRing R]

def kummerRootCover (n : ℕ) (a : Rˣ) : Scheme.{u} :=
  Spec (.of (KummerRootAlgebra n a))

def kummerRootCoverMap (n : ℕ) (a : Rˣ) :
    kummerRootCover n a ⟶ Spec (.of R) :=
  Spec.map (CommRingCat.ofHom (algebraMap R (KummerRootAlgebra n a)))

theorem kummerRootCover_finite (n : ℕ) (hn : 0 < n) (a : Rˣ) :
    IsFinite (kummerRootCoverMap n a) := by
  letI := kummerRootAlgebra_finite n hn a
  change IsFinite (Spec.map (CommRingCat.ofHom (algebraMap R (KummerRootAlgebra n a))))
  rw [IsFinite.SpecMap_iff]
  exact RingHom.finite_algebraMap.mpr inferInstance

theorem kummerRootCover_etale (n : ℕ) (hn : 0 < n) (a : Rˣ)
    (hnUnit : IsUnit (n : R)) : Etale (kummerRootCoverMap n a) := by
  letI := kummerRootAlgebra_etale n hn a hnUnit
  change Etale (Spec.map (CommRingCat.ofHom (algebraMap R (KummerRootAlgebra n a))))
  rw [HasRingHomProperty.Spec_iff (P := @Etale)]
  exact RingHom.etale_algebraMap.mpr inferInstance

theorem kummerRootCover_surjective (n : ℕ) (hn : 0 < n) (a : Rˣ) :
    Surjective (kummerRootCoverMap n a) := by
  letI := kummerRootAlgebra_faithfullyFlat n hn a
  have hh : (algebraMap R (KummerRootAlgebra n a)).FaithfullyFlat :=
    RingHom.faithfullyFlat_algebraMap_iff.mpr inferInstance
  exact ((flat_and_surjective_SpecMap_iff
    (CommRingCat.ofHom (algebraMap R (KummerRootAlgebra n a)))).mpr hh).2

def kummerRootProetaleObject (n : ℕ) (hn : 0 < n) (a : Rˣ)
    (hnUnit : IsUnit (n : R)) : (Spec (.of R)).ProEt :=
  letI := kummerRootCover_etale n hn a hnUnit
  ProEt.mk (kummerRootCoverMap n a)

theorem kummerRootProetaleObject_coversTop (n : ℕ) (hn : 0 < n) (a : Rˣ)
    (hnUnit : IsUnit (n : R)) :
    (ProEt.topology (Spec (.of R))).CoversTop
      (fun _ : Unit => kummerRootProetaleObject n hn a hnUnit) := by
  letI : Etale (kummerRootProetaleObject n hn a hnUnit).hom :=
    kummerRootCover_etale n hn a hnUnit
  letI : Surjective (kummerRootProetaleObject n hn a hnUnit).hom :=
    kummerRootCover_surjective n hn a
  exact proetale_etale_surjective_coversTop _

/-- A ring unit as a global section of its affine spectrum. -/
def kummerAffineUnit (a : Rˣ) : Γ(Spec (.of R), ⊤)ˣ :=
  Units.map (ΓSpecIso (.of R)).inv.hom a

/-- The invertible root section on the finite cover. -/
def kummerRootCoverSection (n : ℕ) (hn : 0 < n) (a : Rˣ) :
    Γ(kummerRootCover n a, ⊤)ˣ :=
  kummerAffineUnit (kummerRootUnit n hn a)

theorem kummerRootCoverSection_pow (n : ℕ) (hn : 0 < n) (a : Rˣ) :
    kummerRootCoverSection n hn a ^ n =
      Units.map (kummerRootCoverMap n a).appTop.hom (kummerAffineUnit a) := by
  apply Units.ext
  change (ΓSpecIso (.of (KummerRootAlgebra n a))).inv
      (kummerRootGenerator n a) ^ n =
    (Spec.map (CommRingCat.ofHom (algebraMap R (KummerRootAlgebra n a)))).appTop
      ((ΓSpecIso (.of R)).inv (a : R))
  rw [← map_pow, kummerRootGenerator_equation]
  exact ConcreteCategory.congr_hom
    (ΓSpecIso_inv_naturality (CommRingCat.ofHom (algebraMap R (KummerRootAlgebra n a)))) (a : R)

end Ladic
