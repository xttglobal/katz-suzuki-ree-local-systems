/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import Ladic.WeaklyEtaleCancellation
public import Ladic.LocalizationIndEtale
public import Ladic.IndEtaleWeaklyEtale
public import Mathlib.RingTheory.Localization.AtPrime.Basic

@[expose] public section
universe u
namespace Ladic
set_option backward.isDefEq.respectTransparency false

/-- Weak étaleness passes to the map on prime localizations. -/
theorem weaklyEtale_localRingHom (R S : Type u) [CommRing R] [CommRing S]
    [Algebra R S] [Algebra.WeaklyEtale R S]
    (p : Ideal R) [p.IsPrime] (q : Ideal S) [q.IsPrime]
    (h : p = q.comap (algebraMap R S)) :
    RingHomWeaklyEtale (Localization.localRingHom p q (algebraMap R S) h) := by
  let f := Localization.localRingHom p q (algebraMap R S) h
  letI : Algebra (Localization.AtPrime p) (Localization.AtPrime q) := f.toAlgebra
  haveI : IsScalarTower R (Localization.AtPrime p) (Localization.AtPrime q) :=
    .of_algebraMap_eq (fun r => (Localization.localRingHom_to_map p q _ h r).symm)
  haveI : Algebra.WeaklyEtale R (Localization.AtPrime p) :=
    indEtale_weaklyEtale R _ (localization_isIndEtale p.primeCompl)
  haveI : Algebra.WeaklyEtale S (Localization.AtPrime q) :=
    indEtale_weaklyEtale S _ (localization_isIndEtale q.primeCompl)
  haveI : Algebra.WeaklyEtale R (Localization.AtPrime q) :=
    Algebra.WeaklyEtale.trans R S _
  exact weaklyEtale_of_restrictScalars R (Localization.AtPrime p) (Localization.AtPrime q)

end Ladic
