/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Ladic.GmTorsorAffineRecoveryMapScalars
public import Ladic.ProetaleTorsorAssociatedLine

/-! The affine recovery morphism, from the faithfully-flat descended
module's structural tensor sheaf to the original torsor's associated line. -/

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
local notation "L" => proetaleTorsorAssociatedLine (Spec (.of R)) P

/-- The proved global section equivalence, with its target written using the
coefficient restriction required by the canonical tensor map. -/
def affineGmTorsorRecoveryTerminalMap :
    D →ₗ[R] algebraModuleSectionsOverBase (affineProetaleAlgebraPresheaf R) (L).val
      ((indEtaleAlgebraSpec R).rightOp.obj (affineDescentBase R)) :=
  (affineAssociatedSectionsBaseLinearEquiv R P (affineDescentBase R)).toLinearMap.comp
    (affineGmTorsorDescentSectionLinearEquiv R P S hS p).toLinearMap

/-- Canonical structural module-presheaf recovery, induced from the global
sections of the associated line. -/
def affineGmTorsorRecoveryPresheafMap :
    affineProetaleModulePresheaf R D ⟶ (L).val :=
  algebraTensorGlobalSectionsMap (affineProetaleAlgebraPresheaf R) (L).val
    (affineDescentBaseIsTerminal R) (affineGmTorsorRecoveryTerminalMap R P S hS p)

/-- The tensor formula for the recovery morphism, using the original section
equivalence and the terminal restriction arrow. -/
theorem affineGmTorsorRecoveryPresheafMap_tmul
    (U : (Spec (.of R)).ProEtᵒᵖ)
    (a : (O).obj.obj U) (m : D) :
    (affineGmTorsorRecoveryPresheafMap R P S hS p).app U (a ⊗ₜ[R] m) =
      (let x : (L).val.obj U := (L).val.map
        ((affineDescentBaseIsTerminal R).from U.unop).op
        (affineGmTorsorDescentSectionLinearEquiv R P S hS p m)
       a • x) := rfl

/-- Recovery as a morphism of sheaves. Finite projectivity is supplied by
proved effective faithfully-flat descent, not by an extra hypothesis. -/
def affineGmTorsorRecoveryMap :=
  letI : Module.Invertible R D := cechUnitDescendedModule_invertible R S g
  (show affineProetaleModule R D ⟶ L from
    ⟨affineGmTorsorRecoveryPresheafMap R P S hS p⟩)

theorem affineGmTorsorRecoveryMap_tmul
    (U : (Spec (.of R)).ProEtᵒᵖ)
    (a : (O).obj.obj U) (m : D) :
    (affineGmTorsorRecoveryMap R P S hS p).val.app U (a ⊗ₜ[R] m) =
      (let x : (L).val.obj U := (L).val.map
        ((affineDescentBaseIsTerminal R).from U.unop).op
        (affineGmTorsorDescentSectionLinearEquiv R P S hS p m)
       a • x) :=
  affineGmTorsorRecoveryPresheafMap_tmul R P S hS p U a m

end Ladic
