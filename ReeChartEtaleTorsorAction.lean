/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import ReeChartFiniteEtaleSpecialization
import Mathlib.CategoryTheory.Action.Basic
import Mathlib.CategoryTheory.IsomorphismClasses
import ReeFiniteHOneTorsors

/-! The Henselian specialization of a finite cover agrees with the
single algebraic base change as a group-equivariant cover. Working with
isomorphism classes retains the deck action, as required for H¹. -/
noncomputable section
namespace Katz.GaussChartSpecialization
open CategoryTheory Polynomial Ladic Opposite
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 700000

abbrev FiniteEtaleActionClass (G R : Type) [Monoid G] [CommRing R] :=
  Quotient (isIsomorphicSetoid (Action (CommAlgCat.FiniteEtale.{0} R) G))

def finiteActionClassMap {G R S : Type} [Monoid G] [CommRing R] [CommRing S]
    (F : CommAlgCat.FiniteEtale.{0} R ⥤ CommAlgCat.FiniteEtale.{0} S) :
    FiniteEtaleActionClass G R → FiniteEtaleActionClass G S :=
  Quotient.map (F.mapAction G).obj (fun _ _ ⟨e⟩ => ⟨(F.mapAction G).mapIso e⟩)

theorem finiteActionClassMap_congr {G R S : Type} [Monoid G] [CommRing R] [CommRing S]
    {F H : CommAlgCat.FiniteEtale.{0} R ⥤ CommAlgCat.FiniteEtale.{0} S} (e : F ≅ H)
    (x : FiniteEtaleActionClass G R) : finiteActionClassMap F x = finiteActionClassMap H x := by
  induction x using Quotient.inductionOn with
  | _ a => exact Quotient.sound ⟨(Functor.mapActionCongr G e).app a⟩

theorem finiteActionClassMap_comp {G R S T : Type} [Monoid G] [CommRing R] [CommRing S] [CommRing T]
    (F : CommAlgCat.FiniteEtale.{0} R ⥤ CommAlgCat.FiniteEtale.{0} S)
    (H : CommAlgCat.FiniteEtale.{0} S ⥤ CommAlgCat.FiniteEtale.{0} T)
    (x : FiniteEtaleActionClass G R) :
    finiteActionClassMap H (finiteActionClassMap F x) = finiteActionClassMap (F ⋙ H) x := by
  induction x using Quotient.inductionOn with
  | _ a => exact Quotient.sound ⟨(Functor.mapActionComp G F H).symm.app a⟩

theorem henselian_generic_actionClass {G D B T : Type} [Monoid G] [CommRing D] [CommRing B] [CommRing T]
    (s : D →+* B) (q : B →+* D) (g : B →+* T) (split : q.comp s = RingHom.id D)
    [(finiteEtaleAlong q).IsEquivalence] (x : FiniteEtaleActionClass G D) :
    finiteActionClassMap (finiteEtaleAlong g) (finiteActionClassMap (finiteEtaleAlong q).inv x) =
      finiteActionClassMap (finiteEtaleAlong (g.comp s)) x :=
  (finiteActionClassMap_comp _ _ _).trans (finiteActionClassMap_congr (finiteEtaleSpecializationIso s q g split) x)

open AlgebraicGeometry
abbrev FiniteCyclicActionClass (ℓ r : ℕ) (B : Type) [CommRing B] :=
  FiniteEtaleActionClass (Multiplicative (ZMod (ℓ^r))) B

/-- The functorial finite-torsor interpretation of H¹ on affine schemes.
The image consists of the torsors within all finite étale cyclic actions.
The two required properties are faithfulness on classes and the usual
scheme pullback law (Stacks 03AJ in 03AG, 03RV and 099W). -/
structure FiniteCyclicAffineTorsorRealization (ℓ r : ℕ) [Fact ℓ.Prime] where
  cover : ∀ (B : Type) [CommRing B], ((ellAdicFiniteConstantSystem (Spec (.of B)) ℓ).obj (op r)).H 1 →
    FiniteCyclicActionClass ℓ r B
  cover_injective : ∀ (B : Type) [CommRing B], Function.Injective (cover B)
  pullback : ∀ {A B : Type} [CommRing A] [CommRing B] (f : A →+* B) (x),
    cover B (ellAdicFiniteCohomologyPullback (Spec.map (CommRingCat.ofHom f)) ℓ r 1 x) =
    finiteActionClassMap (finiteEtaleAlong f) (cover A x)

theorem henselian_generic_cyclic_cover {D B T : Type} [CommRing D] [CommRing B] [CommRing T]
    (s : D →+* B) (q : B →+* D) (g : B →+* T) (split : q.comp s = RingHom.id D)
    [(finiteEtaleAlong q).IsEquivalence] {ℓ r : ℕ} [Fact ℓ.Prime]
    (torsors : FiniteCyclicAffineTorsorRealization ℓ r) (x) :
    finiteActionClassMap (finiteEtaleAlong g) (finiteActionClassMap (finiteEtaleAlong q).inv (torsors.cover D x)) =
    torsors.cover T (ellAdicFiniteCohomologyPullback
      (Spec.map (CommRingCat.ofHom g) ≫ Spec.map (CommRingCat.ofHom s)) ℓ r 1 x) := by
  rw [henselian_generic_actionClass s q g split,← Spec.map_comp]
  exact (torsors.pullback (g.comp s) x).symm

end Katz.GaussChartSpecialization
