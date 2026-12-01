/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import Ladic.GmTorsorZariskiAffineComparison
public import Ladic.ModuleLocalGeneratorsIsoTransport
public import Ladic.TildeInvertibleLocallyFree

/-! The Zariski module of every structural Gm torsor on an affine scheme
is a geometric line bundle. Its finite singleton local bases are
transported from the descended invertible module. -/

@[expose] public noncomputable section
universe u
namespace Ladic
open CategoryTheory Opposite AlgebraicGeometry AlgebraicGeometry.Scheme
set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true

/-- Resolve sheafification on arbitrary scheme opens once, before the
concrete descended module enters any local-generator type. -/
local instance schemeOpenOverWeakSheafify (X : Scheme.{u}) :
    ∀ U : X.Opens,
      HasWeakSheafify ((Opens.grothendieckTopology X).over U)
        AddCommGrpCat.{u} := fun _ => inferInstance

local instance schemeOpenOverLocallyBijective (X : Scheme.{u}) :
    ∀ U : X.Opens,
      ((Opens.grothendieckTopology X).over U).WEqualsLocallyBijective
        AddCommGrpCat.{u} := fun _ => inferInstance

namespace AffineGmTorsorGeometricAlgebraization
variable {R : Type u} [CommRing R]
  {P : AbelianSheafTorsor (largeProetaleMultiplicativeGroup (Spec (.of R)))}
  (A : AffineGmTorsorGeometricAlgebraization R P)

include A

/-- Geometric recovery transports the finite local bases of the invertible
module's tilde sheaf, retaining every singleton index. -/
theorem zariski_exists_rankOneLocalGenerators :
    ∃ q : (gmTorsorZariskiModule (Spec (.of R)) P).LocalGeneratorsData.{u},
      q.IsLocallyFreeData ∧ Finite q.I ∧
        ∀ i, (q.generators i).I = PUnit.{u+1} := by
  obtain ⟨q, hq, hfinite, hindex⟩ :=
    tildeInvertible_exists_rankOneLocalGenerators (R := CommRingCat.of R) A.algebraicModule
  letI : q.IsLocallyFreeData := hq
  exact ⟨localGeneratorsData_isoTransport A.zariskiIso.symm q,
    localGeneratorsData_isoTransport_isLocallyFreeData A.zariskiIso.symm q,
    hfinite, hindex⟩

end AffineGmTorsorGeometricAlgebraization

/-- Every Gm torsor on Spec R produces a module with a finite cover by
rank-one local bases. -/
theorem gmTorsorZariskiAffine_exists_rankOneLocalGenerators
    (R : Type u) [CommRing R]
    (P : AbelianSheafTorsor (largeProetaleMultiplicativeGroup (Spec (.of R)))) :
    ∃ q : (gmTorsorZariskiModule (Spec (.of R)) P).LocalGeneratorsData.{u},
      q.IsLocallyFreeData ∧ Finite q.I ∧
        ∀ i, (q.generators i).I = PUnit.{u+1} :=
  (affineGmTorsorGeometricAlgebraization R P).zariski_exists_rankOneLocalGenerators

/-- The associated module is locally free in Mathlib's geometric sense;
the preceding theorem retains the stronger rank-one data. -/
theorem gmTorsorZariskiAffine_isLocallyFree
    (R : Type u) [CommRing R]
    (P : AbelianSheafTorsor (largeProetaleMultiplicativeGroup (Spec (.of R)))) :
    (gmTorsorZariskiModule (Spec (.of R)) P).IsLocallyFree := by
  obtain ⟨q, hq, _, _⟩ := gmTorsorZariskiAffine_exists_rankOneLocalGenerators R P
  letI : q.IsLocallyFreeData := hq
  exact q.isLocallyFree

end Ladic
