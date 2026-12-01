/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import Ladic.SchemeStalkDifferentialLength
public import Ladic.SchemeStalkKaehlerAnnihilator
public import Mathlib.AlgebraicGeometry.Stalk

/-! Differential lengths and annihilator ideals at local affine closed points
use the ring map, with no completion or chosen replacement algebra. -/
@[expose] public noncomputable section
namespace Ladic
open CategoryTheory AlgebraicGeometry
universe u
set_option backward.isDefEq.respectTransparency false

local instance closedPointComparisonStalkAlgebra (R : CommRingCat.{u}) (x : Spec R) :
    Algebra R ((Spec R).presheaf.stalk x) := StructureSheaf.stalkAlgebra R x
local instance closedPointComparisonStalkLocalization (R : CommRingCat.{u}) (x : Spec R) :
    IsLocalization.AtPrime ((Spec R).presheaf.stalk x) x.asIdeal :=
  StructureSheaf.IsLocalization.to_stalk R x

def localSpecStalkIso (R : CommRingCat.{u}) [IsLocalRing R]
    (p : PrimeSpectrum R) (hp : p = IsLocalRing.closedPoint R) :
    (Spec R).presheaf.stalk p ≅ R :=
  (Spec R).presheaf.stalkCongr (.of_eq hp) ≪≫ stalkClosedPointIso R

theorem localSpecStalkIso_toStalk (R : CommRingCat.{u}) [IsLocalRing R]
    (p : PrimeSpectrum R) (hp : p = IsLocalRing.closedPoint R) :
    StructureSheaf.toStalk R p ≫ (localSpecStalkIso R p hp).hom = 𝟙 R := by
  subst p
  simp [localSpecStalkIso, ← stalkClosedPointIso_inv]
  rfl

def localSpecClosedPointArrowIso {R S : CommRingCat.{u}}
    [IsLocalRing R] [IsLocalRing S] (f : R ⟶ S) [IsLocalHom f.hom] :
    Arrow.mk ((Spec.map f).stalkMap (IsLocalRing.closedPoint S)) ≅ Arrow.mk f := by
  let p := PrimeSpectrum.comap f.hom (IsLocalRing.closedPoint S)
  let eR := localSpecStalkIso R p (IsLocalRing.comap_closedPoint f.hom)
  let eS := stalkClosedPointIso S
  refine Arrow.isoMk' _ f eR eS ?_
  have hS : StructureSheaf.toStalk S (IsLocalRing.closedPoint S) ≫ eS.hom = 𝟙 S := by
    rw [← stalkClosedPointIso_inv, Iso.inv_hom_id]
    rfl
  have hs : StructureSheaf.toStalk R p ≫
      (Spec.map f).stalkMap (IsLocalRing.closedPoint S) =
        f ≫ StructureSheaf.toStalk S (IsLocalRing.closedPoint S) :=
    stalkMap_toStalk f (IsLocalRing.closedPoint S)
  have hL : StructureSheaf.toStalk R p ≫
      ((Spec.map f).stalkMap (IsLocalRing.closedPoint S) ≫ eS.hom) = f := by
    rw [← Category.assoc, hs, Category.assoc, hS]
    rfl
  have hR : StructureSheaf.toStalk R p ≫ (eR.hom ≫ f) = f := by
    rw [← Category.assoc, localSpecStalkIso_toStalk]
    rfl
  apply CommRingCat.Hom.ext
  letI : Algebra R ((Spec R).presheaf.stalk ((Spec.map f) (IsLocalRing.closedPoint S))) :=
    StructureSheaf.stalkAlgebra R _
  letI : IsLocalization p.asIdeal.primeCompl
      ((Spec R).presheaf.stalk ((Spec.map f) (IsLocalRing.closedPoint S))) :=
    StructureSheaf.IsLocalization.to_stalk R _
  apply IsLocalization.ringHom_ext p.asIdeal.primeCompl
  apply RingHom.ext
  intro r
  exact congrArg (fun g : R ⟶ S => g r) (hR.trans hL.symm)

theorem schemeStalkDifferentialLength_localSpec {R S : CommRingCat.{u}}
    [IsLocalRing R] [IsLocalRing S] (f : R ⟶ S) [IsLocalHom f.hom] :
    schemeStalkDifferentialLength (Spec.map f) (IsLocalRing.closedPoint S) =
      Module.length S (CommRingCat.KaehlerDifferential f) :=
  arrowKaehler_length_eq (localSpecClosedPointArrowIso f)

theorem schemeStalkKaehlerAnnihilator_localSpec {R S : CommRingCat.{u}}
    [IsLocalRing R] [IsLocalRing S] (f : R ⟶ S) [IsLocalHom f.hom] :
    (schemeStalkKaehlerAnnihilator (Spec.map f) (IsLocalRing.closedPoint S)).map
      (stalkClosedPointIso S).hom.hom = arrowKaehlerAnnihilator f :=
  arrowKaehlerAnnihilator_map (localSpecClosedPointArrowIso f)

private theorem nativeAlgebraDifferentialLength (A B : Type u)
    [CommRing A] [CommRing B] [Algebra A B] :
    Module.length B (CommRingCat.KaehlerDifferential (CommRingCat.ofHom (algebraMap A B))) =
      Module.length B Ω[B⁄A] := by
  change (letI := (algebraMap A B).toAlgebra; Module.length B Ω[B⁄A]) = _
  rw [toAlgebra_algebraMap]

private theorem nativeAlgebraDifferentialAnnihilator (A B : Type u)
    [CommRing A] [CommRing B] [Algebra A B] :
    arrowKaehlerAnnihilator (CommRingCat.ofHom (algebraMap A B)) =
      Module.annihilator B Ω[B⁄A] := by
  change (letI := (algebraMap A B).toAlgebra; Module.annihilator B Ω[B⁄A]) = _
  rw [toAlgebra_algebraMap]

theorem schemeStalkDifferentialLength_localAlgebra (A B : Type u)
    [CommRing A] [CommRing B] [IsLocalRing A] [IsLocalRing B] [Algebra A B]
    [IsLocalHom (algebraMap A B)] :
    schemeStalkDifferentialLength (Spec.map (CommRingCat.ofHom (algebraMap A B)))
      (IsLocalRing.closedPoint B) = Module.length B Ω[B⁄A] := by
  letI : IsLocalHom (CommRingCat.ofHom (algebraMap A B)).hom := ‹IsLocalHom (algebraMap A B)›
  exact (schemeStalkDifferentialLength_localSpec
    (CommRingCat.ofHom (algebraMap A B))).trans (nativeAlgebraDifferentialLength A B)

theorem schemeStalkKaehlerAnnihilator_localAlgebra (A B : Type u)
    [CommRing A] [CommRing B] [IsLocalRing A] [IsLocalRing B] [Algebra A B]
    [IsLocalHom (algebraMap A B)] :
    (schemeStalkKaehlerAnnihilator (Spec.map (CommRingCat.ofHom (algebraMap A B)))
      (IsLocalRing.closedPoint B)).map (stalkClosedPointIso (.of B)).hom.hom =
        Module.annihilator B Ω[B⁄A] := by
  letI : IsLocalHom (CommRingCat.ofHom (algebraMap A B)).hom := ‹IsLocalHom (algebraMap A B)›
  exact (schemeStalkKaehlerAnnihilator_localSpec
    (CommRingCat.ofHom (algebraMap A B))).trans (nativeAlgebraDifferentialAnnihilator A B)

theorem schemeStalkDifferentialLength_precomp_stalkIso {X Y U : Scheme.{u}}
    (i : U ⟶ X) (f : X ⟶ Y) (x : U) [IsIso (i.stalkMap x)] :
    schemeStalkDifferentialLength f (i x) = schemeStalkDifferentialLength (i ≫ f) x :=
  arrowKaehler_length_eq (Arrow.isoMk' (f.stalkMap (i x)) ((i ≫ f).stalkMap x)
    (Iso.refl _) (asIso (i.stalkMap x)) (by simp [Scheme.Hom.stalkMap_comp]))

theorem schemeStalkDifferentialLength_postcomp_stalkIso {X Y V : Scheme.{u}}
    (f : X ⟶ V) (j : V ⟶ Y) (x : X) [IsIso (j.stalkMap (f x))] :
    schemeStalkDifferentialLength (f ≫ j) x = schemeStalkDifferentialLength f x :=
  arrowKaehler_length_eq (Arrow.isoMk' ((f ≫ j).stalkMap x) (f.stalkMap x)
    (asIso (j.stalkMap (f x))) (Iso.refl _) (by simp [Scheme.Hom.stalkMap_comp]))

theorem schemeStalkDifferentialLength_square_stalkIsos {X Y U V : Scheme.{u}}
    (f : X ⟶ Y) (g : U ⟶ V) (i : U ⟶ X) (j : V ⟶ Y)
    (h : i ≫ f = g ≫ j) (x : U)
    [IsIso (i.stalkMap x)] [IsIso (j.stalkMap (g x))] :
    schemeStalkDifferentialLength f (i x) = schemeStalkDifferentialLength g x := by
  rw [schemeStalkDifferentialLength_precomp_stalkIso i f x, h,
    schemeStalkDifferentialLength_postcomp_stalkIso g j x]

theorem schemeStalkKaehlerAnnihilator_precomp_stalkIso {X Y U : Scheme.{u}}
    (i : U ⟶ X) (f : X ⟶ Y) (x : U) [IsIso (i.stalkMap x)] :
    (schemeStalkKaehlerAnnihilator f (i x)).map (i.stalkMap x).hom =
      schemeStalkKaehlerAnnihilator (i ≫ f) x :=
  arrowKaehlerAnnihilator_map (Arrow.isoMk' (f.stalkMap (i x)) ((i ≫ f).stalkMap x)
    (Iso.refl _) (asIso (i.stalkMap x)) (by simp [Scheme.Hom.stalkMap_comp]))

theorem schemeStalkKaehlerAnnihilator_postcomp_stalkIso {X Y V : Scheme.{u}}
    (f : X ⟶ V) (j : V ⟶ Y) (x : X) [IsIso (j.stalkMap (f x))] :
    schemeStalkKaehlerAnnihilator (f ≫ j) x = schemeStalkKaehlerAnnihilator f x := by
  have h := arrowKaehlerAnnihilator_map
    (Arrow.isoMk' ((f ≫ j).stalkMap x) (f.stalkMap x)
      (asIso (j.stalkMap (f x))) (Iso.refl _) (by simp [Scheme.Hom.stalkMap_comp]))
  change (schemeStalkKaehlerAnnihilator (f ≫ j) x).map
    (RingHom.id (X.presheaf.stalk x)) = schemeStalkKaehlerAnnihilator f x at h
  simpa only [Ideal.map_id] using h

theorem schemeStalkKaehlerAnnihilator_square_stalkIsos {X Y U V : Scheme.{u}}
    (f : X ⟶ Y) (g : U ⟶ V) (i : U ⟶ X) (j : V ⟶ Y)
    (h : i ≫ f = g ≫ j) (x : U)
    [IsIso (i.stalkMap x)] [IsIso (j.stalkMap (g x))] :
    (schemeStalkKaehlerAnnihilator f (i x)).map (i.stalkMap x).hom =
      schemeStalkKaehlerAnnihilator g x := by
  rw [schemeStalkKaehlerAnnihilator_precomp_stalkIso i f x, h,
    schemeStalkKaehlerAnnihilator_postcomp_stalkIso g j x]

theorem schemeStalkKaehlerAnnihilator_square_localSpec {X Y : Scheme.{u}}
    {A B : CommRingCat.{u}} [IsLocalRing A] [IsLocalRing B]
    (f : X ⟶ Y) (g : A ⟶ B) [IsLocalHom g.hom]
    (i : Spec B ⟶ X) (j : Spec A ⟶ Y)
    (h : i ≫ f = Spec.map g ≫ j)
    [IsIso (i.stalkMap (IsLocalRing.closedPoint B))]
    [IsIso (j.stalkMap (Spec.map g (IsLocalRing.closedPoint B)))] :
    (schemeStalkKaehlerAnnihilator f (i (IsLocalRing.closedPoint B))).map
      (Scheme.stalkClosedPointTo i).hom = arrowKaehlerAnnihilator g := by
  change (schemeStalkKaehlerAnnihilator f (i (IsLocalRing.closedPoint B))).map
    ((stalkClosedPointIso B).hom.hom.comp (i.stalkMap (IsLocalRing.closedPoint B)).hom) = _
  rw [← Ideal.map_map, schemeStalkKaehlerAnnihilator_square_stalkIsos f (Spec.map g) i j h]
  exact schemeStalkKaehlerAnnihilator_localSpec g

theorem schemeStalkKaehlerAnnihilator_square_localAlgebra {X Y : Scheme.{u}}
    (A B : Type u) [CommRing A] [CommRing B] [IsLocalRing A] [IsLocalRing B]
    [Algebra A B] [IsLocalHom (algebraMap A B)]
    (f : X ⟶ Y) (i : Spec (.of B) ⟶ X) (j : Spec (.of A) ⟶ Y)
    (h : i ≫ f = Spec.map (CommRingCat.ofHom (algebraMap A B)) ≫ j)
    [IsIso (i.stalkMap (IsLocalRing.closedPoint B))]
    [IsIso (j.stalkMap (Spec.map (CommRingCat.ofHom (algebraMap A B))
      (IsLocalRing.closedPoint B)))] :
    (schemeStalkKaehlerAnnihilator f (i (IsLocalRing.closedPoint B))).map
      (Scheme.stalkClosedPointTo i).hom = Module.annihilator B Ω[B⁄A] := by
  letI : IsLocalHom (CommRingCat.ofHom (algebraMap A B)).hom := ‹IsLocalHom (algebraMap A B)›
  exact (schemeStalkKaehlerAnnihilator_square_localSpec f
    (CommRingCat.ofHom (algebraMap A B)) i j h).trans
      (nativeAlgebraDifferentialAnnihilator A B)

end Ladic
