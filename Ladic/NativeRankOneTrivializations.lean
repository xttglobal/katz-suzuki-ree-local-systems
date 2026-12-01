/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import Ladic.ModuleFrameTrivializations
public import Ladic.SchemeRankOneLocalTrivializations

/-! Singleton local bases and rank-one slice trivializations describe the
same geometric line bundles. Both conversions retain the cover. -/

@[expose] public noncomputable section
universe u
namespace Ladic
open CategoryTheory Opposite AlgebraicGeometry AlgebraicGeometry.Scheme
set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true

local instance nativeLineOverWeakSheafify (X : Scheme.{u}) :
    ∀ U : X.Opens, HasWeakSheafify ((Opens.grothendieckTopology X).over U)
      AddCommGrpCat.{u} := fun _ => inferInstance

local instance nativeLineOverLocallyBijective (X : Scheme.{u}) :
    ∀ U : X.Opens, ((Opens.grothendieckTopology X).over U).WEqualsLocallyBijective
      AddCommGrpCat.{u} := fun _ => inferInstance

/-- Singleton local bases give structural-unit isomorphisms on the
original slice cover, without any newly chosen local frames. -/
def nativeRankOneModuleTrivializations (X : Scheme.{u}) (M : X.Modules)
    (q : M.LocalGeneratorsData.{u}) [q.IsLocallyFreeData]
    (hI : ∀ i, (q.generators i).I = PUnit.{u+1}) :
    ModuleLineTrivializationData X.sheaf M where
  I := q.I
  X := q.X
  coversTop := q.coversTop
  trivialization i :=
    ((asIso (q.generators i).π).symm ≪≫
      eqToIso (congrArg (fun T : Type u =>
        SheafOfModules.free (R := X.ringCatSheaf.over (q.X i)) T) (hI i)) ≪≫
      sheafFreePUnitIsoUnit (X.ringCatSheaf.over (q.X i))).symm

/-- Slice-unit trivializations give singleton local bases on the same
covering family. -/
def nativeLineLocalGenerators (X : Scheme.{u}) (M : X.Modules)
    (q : ModuleLineTrivializationData X.sheaf M) : M.LocalGeneratorsData.{u} :=
  rankOneLocalGeneratorsOfTrivializations M q.X q.coversTop
    (fun i => (q.trivialization i).symm)

theorem nativeLineLocalGenerators_isLocallyFreeData (X : Scheme.{u}) (M : X.Modules)
    (q : ModuleLineTrivializationData X.sheaf M) :
    (nativeLineLocalGenerators X M q).IsLocallyFreeData :=
  rankOneLocalGeneratorsOfTrivializations_isLocallyFreeData M q.X q.coversTop
    (fun i => (q.trivialization i).symm)

theorem nativeLineLocalGenerators_basis (X : Scheme.{u}) (M : X.Modules)
    (q : ModuleLineTrivializationData X.sheaf M) (i : q.I) :
    ((nativeLineLocalGenerators X M q).generators i).I = PUnit.{u+1} := rfl

theorem nativeLine_exists_rankOneLocalGenerators (X : Scheme.{u}) (M : X.Modules)
    (q : ModuleLineTrivializationData X.sheaf M) :
    ∃ p : M.LocalGeneratorsData.{u}, p.IsLocallyFreeData ∧
      ∀ i, (p.generators i).I = PUnit.{u+1} :=
  ⟨nativeLineLocalGenerators X M q,
    nativeLineLocalGenerators_isLocallyFreeData X M q,
    nativeLineLocalGenerators_basis X M q⟩

end Ladic
