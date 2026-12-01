/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import Ladic.WeaklyEtaleLocalization
public import Ladic.WStrictLocalCriterion
public import Ladic.OlivierStrictLocal
public import Ladic.HenselianSurjective

@[expose] public section
universe u
namespace Ladic
set_option backward.isDefEq.respectTransparency false

/-- The local isomorphism step in Bhatt–Scholze Lemma 2.3.8: over a
w-strictly local ring, a weakly étale map is an isomorphism on local
rings at any target prime lying over a source maximal ideal. -/
theorem wStrictLocal_localRingHom_bijective (R S : Type u)
    [CommRing R] [CommRing S] [Algebra R S] [Algebra.WeaklyEtale R S]
    (hR : IsWStrictLocalRing R) (p : Ideal R) [p.IsMaximal]
    (q : Ideal S) [q.IsPrime] (h : p = q.comap (algebraMap R S)) :
    Function.Bijective (Localization.localRingHom p q (algebraMap R S) h) := by
  let f := Localization.localRingHom p q (algebraMap R S) h
  letI : Algebra (Localization.AtPrime p) (Localization.AtPrime q) := f.toAlgebra
  haveI : StrictHenselianLocalRing (Localization.AtPrime p) :=
    wStrictLocal_strictHenselian_maximal R hR p
  haveI : Algebra.WeaklyEtale (Localization.AtPrime p) (Localization.AtPrime q) :=
    weaklyEtale_localRingHom R S p q h
  haveI : IsLocalHom (algebraMap (Localization.AtPrime p) (Localization.AtPrime q)) :=
    Localization.isLocalHom_localRingHom p q _ h
  exact strictLocal_weaklyEtale_bijective (Localization.AtPrime p) (Localization.AtPrime q)

/-- W-strict locality ascends along a weakly étale map preserving
closed points, provided the target is w-local. This is the locality
step used in Bhatt–Scholze Lemma 2.3.8, not its factorization conclusion. -/
theorem wStrictLocal_of_weaklyEtale (R S : Type u)
    [CommRing R] [CommRing S] [Algebra R S] [Algebra.WeaklyEtale R S]
    (hR : IsWStrictLocalRing R) (hS : IsWLocalRing S)
    (hclosed : ∀ (q : Ideal S), q.IsMaximal →
      (q.comap (algebraMap R S)).IsMaximal) : IsWStrictLocalRing S := by
  apply wStrictLocal_of_strictHenselian_maximal S hS
  intro q hq
  let p := q.comap (algebraMap R S)
  haveI : p.IsMaximal := hclosed q hq
  haveI : StrictHenselianLocalRing (Localization.AtPrime p) :=
    wStrictLocal_strictHenselian_maximal R hR p
  exact strictHenselianLocal_of_surjective _ _
    (Localization.localRingHom p q (algebraMap R S) rfl)
    (wStrictLocal_localRingHom_bijective R S hR p q rfl).surjective

end Ladic
