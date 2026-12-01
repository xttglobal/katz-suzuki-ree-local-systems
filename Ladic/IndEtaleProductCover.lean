/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import Ladic.IndEtaleFiniteProducts
public import Ladic.IndEtaleAlgebraTopology
public import Ladic.IndEtaleCancellation
public import Mathlib.AlgebraicGeometry.Limits

@[expose] public section
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry AlgebraicGeometry.Scheme
universe u
namespace Ladic
set_option backward.isDefEq.respectTransparency false

/-- The finite ring product as an ind-étale algebra. -/
noncomputable def indEtaleAlgebraPi (R : Type u) [CommRing R]
    {K : Type u} [Finite K] (B : K → IndEtaleAlgebra R) : IndEtaleAlgebra R :=
  ⟨CommAlgCat.of R (∀ k, (B k).obj),
    indEtale_pi R (fun k => (B k).obj) (fun k => (B k).property)⟩

/-- The evaluation map from the finite ring product. -/
noncomputable def indEtaleAlgebraPiProj (R : Type u) [CommRing R]
    {K : Type u} [Finite K] (B : K → IndEtaleAlgebra R) (k : K) :
    indEtaleAlgebraPi R B ⟶ B k :=
  ObjectProperty.homMk (CommAlgCat.ofHom (Pi.evalAlgHom R (fun k => (B k).obj) k))

/-- A finite family of algebra arrows combined into one product arrow. -/
noncomputable def indEtaleAlgebraPiMap (R : Type u) [CommRing R]
    {K : Type u} [Finite K] {A : IndEtaleAlgebra R} {B : K → IndEtaleAlgebra R}
    (f : ∀ k, A ⟶ B k) : A ⟶ indEtaleAlgebraPi R B :=
  ObjectProperty.homMk (CommAlgCat.ofHom (AlgHom.pi (fun k => (f k).hom.hom)))

/-- The product factorization retains each original family map. -/
theorem indEtaleAlgebraPiMap_proj (R : Type u) [CommRing R]
    {K : Type u} [Finite K] {A : IndEtaleAlgebra R} {B : K → IndEtaleAlgebra R}
    (f : ∀ k, A ⟶ B k) (k : K) :
    indEtaleAlgebraPiMap R f ≫ indEtaleAlgebraPiProj R B k = f k := rfl

/-- A jointly surjective finite family yields a faithfully flat map to
the product algebra. Flatness follows from relative ind-étaleness. -/
theorem indEtaleAlgebraPiMap_faithfullyFlat (R : Type u) [CommRing R]
    {K : Type u} [Finite K] {A : IndEtaleAlgebra R} {B : K → IndEtaleAlgebra R}
    (f : ∀ k, A ⟶ B k)
    (hs : ∀ x : Spec (.of A.obj), ∃ k,
      x ∈ Set.range (Spec.map (CommRingCat.ofHom (f k).hom.hom.toRingHom))) :
    (indEtaleAlgebraPiMap R f).hom.hom.toRingHom.FaithfullyFlat := by
  let T := indEtaleAlgebraPi R B
  let q := indEtaleAlgebraPiMap R f
  letI : Algebra A.obj T.obj := q.hom.hom.toRingHom.toAlgebra
  haveI : IsScalarTower R A.obj T.obj :=
    .of_algebraMap_eq (fun r => (q.hom.hom.commutes r).symm)
  haveI : Module.Flat A.obj T.obj := indEtale_flat A.obj T.obj
    (indEtale_of_restrictScalars R A.obj T.obj A.property T.property)
  apply RingHom.faithfullyFlat_algebraMap_iff.mpr
  apply Module.FaithfullyFlat.of_comap_surjective
  intro p
  obtain ⟨k, t, ht⟩ := hs p
  refine ⟨PrimeSpectrum.comap (Pi.evalRingHom (fun k => (B k).obj) k) t, ?_⟩
  exact ht

/-- The spectra of all factors form the Zariski cover of the spectrum of
their finite ring product, including the empty product. -/
theorem indEtaleAlgebraPi_zariskiCover (R : Type u) [CommRing R]
    {K : Type u} [Finite K] (B : K → IndEtaleAlgebra R) :
    Presieve.ofArrows (fun k => Spec (.of (B k).obj))
      (fun k => Spec.map (CommRingCat.ofHom
        (indEtaleAlgebraPiProj R B k).hom.hom.toRingHom)) ∈
      zariskiPrecoverage (Spec (.of (indEtaleAlgebraPi R B).obj)) := by
  apply (ofArrows_mem_precoverage_iff _).mpr
  refine ⟨?_, fun k =>
    AlgebraicGeometry.instIsOpenImmersionMapOfHomForallEvalRingHom.{u, u}
      k (fun k => (B k).obj)⟩
  intro p
  obtain ⟨k, t, ht⟩ := PrimeSpectrum.exists_comap_evalRingHom_eq p
  exact ⟨k, t, ht⟩

/-- Any topology containing faithfully flat singletons and the Zariski
product decompositions contains every jointly surjective finite family. -/
theorem indEtale_finiteFamily_mem_of_singleton_zariski
    (R : Type u) [CommRing R] (J : GrothendieckTopology (IndEtaleAlgebra R)ᵒᵖ)
    (hff : ∀ {A B : IndEtaleAlgebra R} (q : A ⟶ B),
      q.hom.hom.toRingHom.FaithfullyFlat →
        Sieve.generate (Presieve.singleton q.op) ∈ J (.op A))
    (hz : ∀ {K : Type u} [Finite K] (B : K → IndEtaleAlgebra R),
      Sieve.ofArrows (fun k => Opposite.op (B k))
        (fun k => (indEtaleAlgebraPiProj R B k).op) ∈ J (.op (indEtaleAlgebraPi R B)))
    {K : Type u} [Finite K] {A : IndEtaleAlgebra R} (B : K → IndEtaleAlgebra R)
    (f : ∀ k, A ⟶ B k)
    (hs : ∀ x : Spec (.of A.obj), ∃ k,
      x ∈ Set.range (Spec.map (CommRingCat.ofHom (f k).hom.hom.toRingHom))) :
    Sieve.ofArrows (fun k => Opposite.op (B k)) (fun k => (f k).op) ∈ J (.op A) := by
  let q := indEtaleAlgebraPiMap R f
  let W := Sieve.ofArrows (fun k => Opposite.op (B k)) (fun k => (f k).op)
  have hp : W.pullback q.op ∈ J (.op (indEtaleAlgebraPi R B)) := by
    apply J.superset_covering _ (hz B)
    apply (Sieve.generate_le_iff _ _).mpr
    rintro X g ⟨k⟩
    change W ((q ≫ indEtaleAlgebraPiProj R B k).op)
    rw [indEtaleAlgebraPiMap_proj]
    exact Sieve.ofArrows_mk _ _ k
  apply J.transitive (hff q (indEtaleAlgebraPiMap_faithfullyFlat R f hs)) W
  rintro X g ⟨Y, a, b, ⟨⟩, rfl⟩
  rw [Sieve.pullback_comp]
  exact J.pullback_stable a hp

end Ladic
