/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Ladic.CechUnitCoalgebra
public import Ladic.FaithfullyFlatFiniteProjectiveDescent
public import Ladic.FaithfullyFlatInvertibleDescent

/-!
# Effective affine descent of a normalized unit cocycle

The input is the explicit double-overlap unit and its Čech equations. The
descended algebraic module and its scalar-extension trivialization are
constructed by faithfully flat comonadicity. The compatibility statement
retains the original gluing datum, rather than merely asserting existence
of some module which becomes a free line.
-/

@[expose] public noncomputable section

universe u

namespace Ladic

open CategoryTheory TensorProduct

set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true

variable (R S : Type u) [CommRing R] [CommRing S] [Algebra R S]
  [Module.FaithfullyFlat R S]

theorem cechScalarComparison_isEquivalence :
    (Comonad.comparison
      (ModuleCat.extendRestrictScalarsAdj.{u, u, u} (algebraMap R S))).IsEquivalence := by
  let hf : (algebraMap R S).FaithfullyFlat :=
    RingHom.faithfullyFlat_algebraMap_iff.mpr inferInstance
  exact (comonadicExtendScalars hf).eqv

/-- The algebraic `R`-module descended from the unit Čech cocycle. -/
def cechUnitDescendedModule (g : CechUnitCocycle R S) : ModuleCat.{u} R := by
  letI : (Comonad.comparison
      (ModuleCat.extendRestrictScalarsAdj.{u, u, u} (algebraMap R S))).IsEquivalence :=
    cechScalarComparison_isEquivalence R S
  exact (Comonad.comparison (ModuleCat.extendRestrictScalarsAdj.{u, u, u} (algebraMap R S))).objPreimage
    (cechUnitCoalgebra R S g)

/-- The comparison isomorphism remembers the full cocycle coaction. -/
def cechUnitDescentCoalgebraIso (g : CechUnitCocycle R S) :
    (Comonad.comparison (ModuleCat.extendRestrictScalarsAdj.{u, u, u} (algebraMap R S))).obj
      (cechUnitDescendedModule R S g) ≅ cechUnitCoalgebra R S g := by
  letI : (Comonad.comparison
      (ModuleCat.extendRestrictScalarsAdj.{u, u, u} (algebraMap R S))).IsEquivalence :=
    cechScalarComparison_isEquivalence R S
  exact (Comonad.comparison (ModuleCat.extendRestrictScalarsAdj.{u, u, u} (algebraMap R S))).objObjPreimageIso
    (cechUnitCoalgebra R S g)

/-- The descended module becomes the given free line after scalar extension. -/
def cechUnitDescentIso (g : CechUnitCocycle R S) :
    (ModuleCat.extendScalars (algebraMap R S)).obj (cechUnitDescendedModule R S g) ≅
      ModuleCat.of S S :=
  (ModuleCat.extendRestrictScalarsAdj.{u, u, u} (algebraMap R S)).toComonad.forget.mapIso
    (cechUnitDescentCoalgebraIso R S g)

/-- An unbundled form of the scalar-extension trivialization. -/
def cechUnitDescentLinearEquiv (g : CechUnitCocycle R S) :
    S ⊗[R] (cechUnitDescendedModule R S g) ≃ₗ[S] S :=
  ((scalarExtensionTensorIso R S (cechUnitDescendedModule R S g)) ≪≫
    cechUnitDescentIso R S g).toLinearEquiv

/-- The trivialization identifies the canonical descent coaction of the
constructed module with multiplication by the original Čech unit. -/
theorem cechUnitDescentIso_compatible (g : CechUnitCocycle R S) :
    (ModuleCat.extendScalars (algebraMap R S)).map
        ((ModuleCat.extendRestrictScalarsAdj.{u, u, u} (algebraMap R S)).unit.app
          (cechUnitDescendedModule R S g)) ≫
      (ModuleCat.extendRestrictScalarsAdj.{u, u, u} (algebraMap R S)).toComonad.map
        (cechUnitDescentIso R S g).hom =
    (cechUnitDescentIso R S g).hom ≫
      ModuleCat.ofHom (cechUnitCoaction R S g.unit) ≫
        (nativeComonadTensorIso R S S).hom :=
  (cechUnitDescentCoalgebraIso R S g).hom.h

/-- The module constructed from the cocycle is finite projective. -/
theorem cechUnitDescendedModule_finiteProjective (g : CechUnitCocycle R S) :
    Module.Finite R (cechUnitDescendedModule R S g) ∧
      Module.Projective R (cechUnitDescendedModule R S g) :=
  finiteProjective_of_faithfullyFlat_line R S _ (cechUnitDescentLinearEquiv R S g)

/-- Effective descent of a unit cocycle produces an invertible algebraic
module, with its previously constructed gluing-compatible
scalar-extension trivialization. -/
theorem cechUnitDescendedModule_invertible (g : CechUnitCocycle R S) :
    Module.Invertible R (cechUnitDescendedModule R S g) :=
  invertible_of_faithfullyFlat_line R S _ (cechUnitDescentLinearEquiv R S g)

end Ladic
