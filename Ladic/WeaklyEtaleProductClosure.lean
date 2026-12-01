/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import Ladic.FlatSubmoduleCriterion
public import Ladic.ProductBezoutFlat
public import Ladic.FlatEpiIntegralClosure
public import Ladic.FlatDiagonalAlgebraTransfer
public import Ladic.WeaklyEtaleAlgebra

@[expose] public section
universe u
namespace Ladic
set_option backward.isDefEq.respectTransparency false

/-- The flat-epimorphism integral-closure argument over a base whose
finitely generated ideals are flat. -/
theorem weaklyEtale_flat_epi_integrallyClosed_of_fg_ideals_flat (V B T : Type u)
    [CommRing V] [CommRing B] [CommRing T]
    [Algebra V B] [Algebra B T] [Algebra V T] [IsScalarTower V B T]
    [Algebra.WeaklyEtale V B] [Module.Flat B T] [Algebra.IsEpi B T]
    (hV : ∀ I : Ideal V, I.FG → Module.Flat V I)
    (hinj : Function.Injective (algebraMap B T)) : IsIntegrallyClosedIn B T := by
  apply flat_epi_isIntegrallyClosedIn_of_flat_adjoin B T hinj
  intro x _
  let A : Subalgebra B T := Algebra.adjoin B {x}
  haveI : Module.Flat V T := Module.Flat.trans V B T
  haveI : Module.Flat V A := flat_of_injective_of_fg_ideals_flat V T A hV
    (A.val.toLinearMap.restrictScalars V) Subtype.val_injective
  exact flat_algebra_of_flat_diagonal V B A (Algebra.WeaklyEtale.flat_lmul' V B)

/-- The integral-closure step over a product of Bézout domains, including
products of valuation domains. No domain assumption is made on the product. -/
theorem weaklyEtale_product_flat_epi_integrallyClosed {ι : Type u} (V : ι → Type u)
    [∀ i, CommRing (V i)] [∀ i, IsDomain (V i)] [∀ i, IsBezout (V i)]
    (B T : Type u) [CommRing B] [CommRing T]
    [Algebra (∀ i, V i) B] [Algebra B T] [Algebra (∀ i, V i) T]
    [IsScalarTower (∀ i, V i) B T]
    [Algebra.WeaklyEtale (∀ i, V i) B] [Module.Flat B T] [Algebra.IsEpi B T]
    (hinj : Function.Injective (algebraMap B T)) : IsIntegrallyClosedIn B T :=
  weaklyEtale_flat_epi_integrallyClosed_of_fg_ideals_flat (∀ i, V i) B T
    (product_fg_ideal_flat V) hinj

end Ladic
