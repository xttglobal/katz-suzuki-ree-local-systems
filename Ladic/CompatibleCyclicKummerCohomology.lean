/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import Ladic.CompatibleCyclicRootSheafTower
public import Ladic.KummerGlobalUnits
public import Ladic.SheafCohomologyIsoTransport

/-! Constant cyclic H¹ and its Kummer map, using one compatible
primitive-root system. The global-unit hypothesis is discharged for the
proper auxiliary curve in `Ree.CurveConstantKummerHOne`. -/

@[expose] public noncomputable section
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry AlgebraicGeometry.Scheme
universe u
namespace Ladic

set_option backward.isDefEq.respectTransparency true
set_option backward.isDefEq.respectTransparency.types true
attribute [local irreducible] largeProetaleMultiplicativeGroup
  largeProetaleMultiplicativePower compatibleCyclicRootSheafIso

variable {K : Type u} [Field K] [IsSepClosed K] {X : Scheme.{u}}
  (f : X ⟶ Spec (.of K)) (ℓ : ℕ) (hℓ : 0 < ℓ) (hunit : IsUnit (ℓ : K))

/-- The coefficient isomorphism acts on cohomology in every degree. -/
def compatibleCyclicRootCohomologyEquiv (r i : ℕ) :
    Sheaf.H.{u + 1, u + 1}
      ((constantSheaf (ProEt.topology X) Ab.{u + 1}).obj
        (AddCommGrpCat.of (ULift.{u + 1} (ZMod (ℓ ^ r))))) i ≃+
      Sheaf.H.{u + 1, u + 1} (largeProetaleRootsOfUnity X (ℓ ^ r)) i :=
  ((Sheaf.functorH.{u + 1, u + 1} (ProEt.topology X) i).mapIso
    (compatibleCyclicRootSheafIso (X := X) f ℓ hℓ hunit r)).addCommGroupIsoToAddEquiv

/-- The sheaf morphism whose H¹ map is the constant-coefficient Kummer map. -/
def compatibleCyclicKummerSheafMap (r : ℕ) :
    (constantSheaf (ProEt.topology X) Ab.{u + 1}).obj
      (AddCommGrpCat.of (ULift.{u + 1} (ZMod (ℓ ^ r)))) ⟶
        largeProetaleMultiplicativeGroup X :=
  (compatibleCyclicRootSheafIso (X := X) f ℓ hℓ hunit r).hom ≫
    kernel.ι (largeProetaleMultiplicativePower X (ℓ ^ r))

/-- Map on H¹, with its domain inferred from the sheaf morphism. -/
def compatibleCyclicKummerHOneMap (r : ℕ) :=
  Sheaf.H.map.{u + 1, u + 1} (J := ProEt.topology X)
    (compatibleCyclicKummerSheafMap (X := X) f ℓ hℓ hunit r) 1

theorem compatibleCyclicKummerHOneMap_injective (r : ℕ)
    (hglobal : IsUnit ((ℓ ^ r : ℕ) : Γ(X, ⊤)))
    (hroots : ∀ a : Γ(X, ⊤)ˣ, ∃ b : Γ(X, ⊤)ˣ, b ^ (ℓ ^ r) = a) :
    Function.Injective (compatibleCyclicKummerHOneMap (X := X) f ℓ hℓ hunit r) :=
  sheafCohomology_iso_comp_injective (J := ProEt.topology X)
    (compatibleCyclicRootSheafIso (X := X) f ℓ hℓ hunit r)
    (kernel.ι (largeProetaleMultiplicativePower X (ℓ ^ r))) 1
    (proetaleKummerHOne_injective_of_global_roots X (ℓ ^ r)
      (pow_pos hℓ r) hglobal hroots)

theorem compatibleCyclicKummerHOneMap_image_iff (r : ℕ)
    (hglobal : IsUnit ((ℓ ^ r : ℕ) : Γ(X, ⊤)))
    (x : Sheaf.H.{u + 1, u + 1} (largeProetaleMultiplicativeGroup X) 1) :
    (∃ y, compatibleCyclicKummerHOneMap (X := X) f ℓ hℓ hunit r y = x) ↔
      (ℓ ^ r) • x = 0 :=
  (sheafCohomology_iso_comp_image (J := ProEt.topology X)
    (compatibleCyclicRootSheafIso (X := X) f ℓ hℓ hunit r)
    (kernel.ι (largeProetaleMultiplicativePower X (ℓ ^ r))) 1 x).trans
    (proetaleKummerHOne_mem_image_iff X (ℓ ^ r) (pow_pos hℓ r) hglobal x)

end Ladic
