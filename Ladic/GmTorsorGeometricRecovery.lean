/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import Ladic.GmTorsorRecoveryCoverTrivialization
public import Ladic.AlgebraTensorLocalTrivialization
public import Ladic.ModuleSheafLocalIso
public import Ladic.TorsorAssociatedLineFrames
public import Ladic.GeometricProetaleModuleComparison
public import Ladic.ProetaleTorsorAssociatedLine

/-! Geometric recovery of the module sheaf associated to the original Gm
torsor. The canonical global-section morphism is an isomorphism because its
restriction to a covering object is the effective-descent line
trivialization. -/

@[expose] public noncomputable section
universe u
namespace Ladic
open CategoryTheory CategoryTheory.Limits Opposite AlgebraicGeometry AlgebraicGeometry.Scheme
  TensorProduct
set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true
set_option quotPrecheck false

variable (R : Type u) [CommRing R]
  (P : AbelianSheafTorsor (largeProetaleMultiplicativeGroup (Spec (.of R))))
  (S : Type u) [CommRing S] [Algebra R S] (hS : IsIndEtale R S)
  [Module.FaithfullyFlat R S]
  (p : (affineGmTorsorSections R P).obj (IndEtaleCech.single R S hS))

local notation "g" => (affineGmTorsorCechCocycle R S hS P p).inverse R S
local notation "D" => cechUnitDescendedModule R S g
local notation "O" => largeProetaleStructureRing (Spec (.of R))
local notation "Q" => P.restrictIso (largeProetaleStructureUnitsIso (Spec (.of R)))
local notation "L" => proetaleTorsorAssociatedLine (Spec (.of R)) P
local notation "B" => (indEtaleAlgebraSpec R).obj (op (IndEtaleCech.single R S hS))

local instance : Module.Invertible R D := cechUnitDescendedModule_invertible R S g

/-- Over every object mapping to the trivializing cover, the canonical
recovery map is bijective. Its coordinates are obtained by geometric
restriction, and its inverse comes from scalar extension of the descended
line's proved trivialization. -/
theorem affineGmTorsorRecoveryMap_bijective_over_cover
    (W : (Spec (.of R)).ProEt) (f : W ⟶ B) :
    Function.Bijective ((affineGmTorsorRecoveryMap R P S hS p).val.app (op W)) := by
  let A := affineProetaleAlgebraPresheaf R
  let eB : (L).val.obj (op B) ≃ₗ[A.obj (op B)] A.obj (op B) :=
    torsorAssociatedLineEvaluation.{u+1,u} O Q p
  let eW : (L).val.obj (op W) ≃ₗ[A.obj (op W)] A.obj (op W) :=
    torsorAssociatedLineEvaluation.{u+1,u} O Q ((Q).carrier.obj.map f.op p)
  have hEval (x : (L).val.obj (op B)) :
      eW ((L).val.map f.op x) = (A.map f.op).hom (eB x) :=
    torsorAssociatedLineEvaluation_restrict.{u+1,u} O Q f p x
  let e : A.obj (op B) ⊗[R] D ≃ₗ[A.obj (op B)] A.obj (op B) :=
    affineGmTorsorRecoveryCoverTrivialization R P S hS p
  have he (x : A.obj (op B) ⊗[R] D) :
      eB ((affineGmTorsorRecoveryPresheafMap R P S hS p).app (op B) x) = e x :=
    affineGmTorsorRecoveryCoverTrivialization_evaluation R P S hS p x
  exact algebraTensorPresheaf_map_bijective_of_local_trivialization A D
    (affineGmTorsorRecoveryPresheafMap R P S hS p) f.op
    eB eW hEval e he

/-- The canonical tensor-sheaf recovery morphism is an isomorphism.
Faithful flatness supplies the covering assertion, and the sheaf-local
criterion glues the inverses proved above. -/
theorem affineGmTorsorRecoveryMap_isIso :
    IsIso (affineGmTorsorRecoveryMap R P S hS p) :=
  moduleSheaf_isIso_of_singleton_cover
    (affineDescentBaseIsTerminal R)
    ((indEtaleAlgebraSpec R).map (affineDescentCoverMap R S hS).op)
    (affineDescentCover_cover R S hS)
    (affineGmTorsorRecoveryMap R P S hS p)
    (affineGmTorsorRecoveryMap_bijective_over_cover R P S hS p)

/-- The structural tensor sheaf of the effectively descended module
recovers the original torsor's associated module sheaf. -/
def affineGmTorsorRecoveryIso : affineProetaleModule R D ≅ L := by
  letI := affineGmTorsorRecoveryMap_isIso R P S hS p
  exact asIso (affineGmTorsorRecoveryMap R P S hS p)

/-- The recovered isomorphism retains the canonical global-section map. -/
theorem affineGmTorsorRecoveryIso_hom :
    (affineGmTorsorRecoveryIso R P S hS p).hom =
      affineGmTorsorRecoveryMap R P S hS p := rfl

/-- The original associated line is the geometric pullback-section sheaf of
the line produced by faithfully-flat effective descent. The target uses the
geometric restriction maps proved in the comparison. -/
def affineGmTorsorGeometricAssociatedIso :
    L ≅ geometricProetaleModule R D :=
  (affineGmTorsorRecoveryIso R P S hS p).symm ≪≫
    affineProetaleModuleGeometricIso R D

end Ladic
