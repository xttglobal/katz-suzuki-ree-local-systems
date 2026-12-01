/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Ladic.QuadraticKummerGauge
import Ladic.PrimeASCoverBaseChange

/-! Projection of the Kummer gauge and the Artin-Schreier base change
on the two finite étale factors. -/

noncomputable section
namespace Ree.FourierGrossStalk
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry Ladic Polynomial
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 250000

private def castQuadratic {R : Type} [CommRing R] {f g : R} (h : f = g) :
    QuadraticKummerAlgebra g →+* QuadraticKummerAlgebra f := by
  subst g
  exact RingHom.id _

private theorem castQuadratic_scheme {R : Type} [CommRing R] [Nontrivial R] [CharP R 3]
    {f g : Rˣ} (h : f = g) :
    (eqToIso (congrArg quadraticKummerProetaleObject h)).hom.left =
      Spec.map (CommRingCat.ofHom (castQuadratic (congrArg Units.val h))) := by
  subst g
  exact (Spec.map_id _).symm

private def castCubic {R : Type} [CommRing R] {f g : R} (h : f = g) :
    PrimeASAlgebra 3 g →+* PrimeASAlgebra 3 f := by
  subst g
  exact RingHom.id _

private theorem castCubic_scheme {R : Type} [CommRing R] [Nontrivial R] [CharP R 3]
    {f g : R} (h : f = g) :
    (eqToIso (congrArg (primeASProetaleObject 3) h)).hom.left =
      Spec.map (CommRingCat.ofHom (castCubic h)) := by
  subst g
  exact (Spec.map_id _).symm

private theorem castQuadratic_root {R : Type} [CommRing R] {f g : R} (h : f = g) :
    castQuadratic h (quadraticKummerGenerator g) = quadraticKummerGenerator f := by
  subst g
  rfl

private theorem castCubic_root {R : Type} [CommRing R] {f g : R} (h : f = g) :
    castCubic h (primeASGenerator 3 g) = primeASGenerator 3 f := by
  subst g
  rfl

private theorem castQuadratic_base {R : Type} [CommRing R] {f g : R} (h : f = g) (x : R) :
    castQuadratic h (algebraMap R (QuadraticKummerAlgebra g) x) =
      algebraMap R (QuadraticKummerAlgebra f) x := by
  subst g
  rfl

private theorem castCubic_base {R : Type} [CommRing R] {f g : R} (h : f = g) (x : R) :
    castCubic h (algebraMap R (PrimeASAlgebra 3 g) x) =
      algebraMap R (PrimeASAlgebra 3 f) x := by
  subst g
  rfl

section CubicExplicit
variable {A R : Type} [CommRing A] [CommRing R]

def cubicBaseGaugeExplicit (φ : A →+* R) (f : A) (g : R) (h : g = φ f) :
    PrimeASAlgebra 3 f →+* PrimeASAlgebra 3 g :=
  AdjoinRoot.lift (f := primeASPolynomial 3 f) ((algebraMap R (PrimeASAlgebra 3 g)).comp φ)
    (primeASGenerator 3 g) (by
      simp only [primeASPolynomial, Polynomial.eval₂_sub, Polynomial.eval₂_pow,
        Polynomial.eval₂_X, Polynomial.eval₂_C, RingHom.comp_apply]
      rw [primeASGenerator_equation, h]
      exact sub_self _)

theorem cubicBaseGaugeExplicit_root (φ : A →+* R) (f : A) (g : R) (h : g = φ f) :
    cubicBaseGaugeExplicit φ f g h (primeASGenerator 3 f) = primeASGenerator 3 g :=
  AdjoinRoot.lift_root _

theorem cubicBaseGaugeExplicit_base (φ : A →+* R) (f : A) (g : R) (h : g = φ f) (z : A) :
    cubicBaseGaugeExplicit φ f g h (algebraMap A (PrimeASAlgebra 3 f) z) =
      algebraMap R (PrimeASAlgebra 3 g) (φ z) :=
  AdjoinRoot.lift_of _

end CubicExplicit

section Generic
variable {A R : Type} [CommRing A] [Nontrivial A] [CharP A 3]
  [CommRing R] [Nontrivial R] [CharP R 3] [Algebra A R]

private abbrev qc (f : Aˣ) := Units.map (algebraMap A R).toMonoidHom f
private theorem qEq (f : Aˣ) (a b : Rˣ) (h : a * b ^ 2 = qc f) :
    (↑(a * b ^ 2) : R) = algebraMap A R (f : A) :=
  congrArg Units.val h

private abbrev m := Spec.map (CommRingCat.ofHom (algebraMap A R))

def quadBaseGauge (f : Aˣ) (a b : Rˣ) (h : a * b ^ 2 = qc f) :
    QuadraticKummerAlgebra (f : A) →+* QuadraticKummerAlgebra (a : R) :=
  (quadraticKummerGaugeForward a b).toRingHom.comp
    ((castQuadratic (qEq f a b h)).comp (quadraticKummerBaseChangeHom (B := R) (f : A)).toRingHom)

def cubicBaseGauge (f : A) (g : R) (h : g = algebraMap A R f) :
    PrimeASAlgebra 3 f →+* PrimeASAlgebra 3 g :=
  (castCubic h).comp (primeASBaseChangeHom 3 (B := R) f).toRingHom

theorem quadBaseGauge_root (f : Aˣ) (a b : Rˣ) (h : a * b ^ 2 = qc f) :
    quadBaseGauge f a b h (quadraticKummerGenerator (f : A)) =
      algebraMap R (QuadraticKummerAlgebra (a : R)) (b : R) * quadraticKummerGenerator (a : R) := by
  change quadraticKummerGaugeForward a b
      (castQuadratic (qEq f a b h) ((quadraticKummerBaseChangeHom (B := R) (f : A))
        (quadraticKummerGenerator (f : A)))) = _
  have hroot : quadraticKummerBaseChangeHom (B := R) (f : A) (quadraticKummerGenerator (f : A)) =
      quadraticKummerGenerator (algebraMap A R (f : A)) := quadraticKummerBaseChangeHom_generator (f : A)
  exact (congrArg (fun v => quadraticKummerGaugeForward a b (castQuadratic (qEq f a b h) v)) hroot).trans
    ((congrArg (quadraticKummerGaugeForward a b) (castQuadratic_root (qEq f a b h))).trans
      (quadraticKummerGaugeForward_generator a b))

theorem cubicBaseGauge_root (f : A) (g : R) (h : g = algebraMap A R f) :
    cubicBaseGauge f g h (primeASGenerator 3 f) = primeASGenerator 3 g := by
  change castCubic h ((primeASBaseChangeHom 3 (B := R) f) (primeASGenerator 3 f)) = _
  rw [primeASBaseChangeHom_generator, castCubic_root]

theorem quadBaseGauge_base (f : Aˣ) (a b : Rˣ) (h : a * b ^ 2 = qc f) (z : A) :
    quadBaseGauge f a b h (algebraMap A (QuadraticKummerAlgebra (f : A)) z) =
      algebraMap R (QuadraticKummerAlgebra (a : R)) (algebraMap A R z) := by
  change quadraticKummerGaugeForward a b
      (castQuadratic (qEq f a b h) ((quadraticKummerBaseChangeHom (B := R) (f : A))
        (algebraMap A (QuadraticKummerAlgebra (f : A)) z))) = _
  have hb : quadraticKummerBaseChangeHom (B := R) (f : A)
        (algebraMap A (QuadraticKummerAlgebra (f : A)) z) =
      algebraMap R (QuadraticKummerAlgebra (algebraMap A R (f : A))) (algebraMap A R z) :=
    ((quadraticKummerBaseChangeHom (B := R) (f : A)).commutes z).trans
      (IsScalarTower.algebraMap_apply A R _ z)
  exact (congrArg (fun v => quadraticKummerGaugeForward a b (castQuadratic (qEq f a b h) v)) hb).trans
    ((congrArg (quadraticKummerGaugeForward a b) (castQuadratic_base (qEq f a b h) (algebraMap A R z))).trans
      ((quadraticKummerGaugeForward a b).commutes (algebraMap A R z)))

theorem cubicBaseGauge_base (f : A) (g : R) (h : g = algebraMap A R f) (z : A) :
    cubicBaseGauge f g h (algebraMap A (PrimeASAlgebra 3 f) z) =
      algebraMap R (PrimeASAlgebra 3 g) (algebraMap A R z) := by
  change castCubic h ((primeASBaseChangeHom 3 (B := R) f)
      (algebraMap A (PrimeASAlgebra 3 f) z)) = _
  have hb : primeASBaseChangeHom 3 (B := R) f (algebraMap A (PrimeASAlgebra 3 f) z) =
      algebraMap R (PrimeASAlgebra 3 (algebraMap A R f)) (algebraMap A R z) :=
    ((primeASBaseChangeHom 3 (B := R) f).commutes z).trans
      (IsScalarTower.algebraMap_apply A R _ z)
  rw [hb, castCubic_base]

theorem quadBaseGauge_projection (f : Aˣ) (a b : Rˣ) (h : a * b ^ 2 = qc f) :
    (quadraticKummerGaugeProetaleIso a b ≪≫
      eqToIso (congrArg quadraticKummerProetaleObject h) ≪≫
      quadraticKummerProetaleBaseChangeIso (B := R) f).hom.left ≫
      pullback.fst (quadraticKummerCoverMap f) (m (A := A) (R := R)) =
      Spec.map (CommRingCat.ofHom (quadBaseGauge f a b h)) := by
  let P := (quadraticKummerGaugeCoverIso a b).hom
  let C := (eqToIso (congrArg quadraticKummerProetaleObject h)).hom.left
  let D := (quadraticKummerCoverBaseChangeIso (B := R) f).hom
  change (P ≫ C ≫ D) ≫ pullback.fst _ _ = _
  have hD : D ≫ pullback.fst _ _ = quadraticKummerCoverBaseChangeMap (B := R) f :=
    quadraticKummerCoverBaseChangeIso_fst f
  rw [Category.assoc, Category.assoc, hD]
  have hC : C = Spec.map (CommRingCat.ofHom (castQuadratic (qEq f a b h))) := castQuadratic_scheme h
  rw [hC]
  exact (show _ = _ by
    change Spec.map (CommRingCat.ofHom (quadraticKummerGaugeForward a b).toRingHom) ≫
        (Spec.map (CommRingCat.ofHom (castQuadratic (qEq f a b h))) ≫ quadraticKummerCoverBaseChangeMap (B := R) f) = _
    simp only [quadraticKummerCoverBaseChangeMap, ← Spec.map_comp, ← CommRingCat.ofHom_comp, quadBaseGauge])

theorem cubicBaseGauge_projection (f : A) (g : R) (h : g = algebraMap A R f) :
    (eqToIso (congrArg (primeASProetaleObject 3) h) ≪≫
      primeASProetaleBaseChangeIso 3 (B := R) f).hom.left ≫
      pullback.fst (primeASCoverMap 3 f) (m (A := A) (R := R)) =
      Spec.map (CommRingCat.ofHom (cubicBaseGauge f g h)) := by
  let C := (eqToIso (congrArg (primeASProetaleObject 3) h)).hom.left
  let D := (primeASCoverBaseChangeIso 3 (B := R) f).hom
  change (C ≫ D) ≫ pullback.fst _ _ = _
  have hD : D ≫ pullback.fst _ _ = primeASCoverBaseChangeMap 3 (B := R) f :=
    primeASCoverBaseChangeIso_fst 3 f
  rw [Category.assoc, hD]
  have hC : C = Spec.map (CommRingCat.ofHom (castCubic h)) := castCubic_scheme h
  rw [hC]
  simp only [primeASCoverBaseChangeMap, ← Spec.map_comp, ← CommRingCat.ofHom_comp, cubicBaseGauge]

theorem cubicBaseGaugeExplicit_projection (f : A) (g : R) (h : g = algebraMap A R f) :
    (eqToIso (congrArg (primeASProetaleObject 3) h) ≪≫
      primeASProetaleBaseChangeIso 3 (B := R) f).hom.left ≫
      pullback.fst (primeASCoverMap 3 f) (m (A := A) (R := R)) =
      Spec.map (CommRingCat.ofHom (cubicBaseGaugeExplicit (algebraMap A R) f g h)) := by
  have hr : cubicBaseGauge f g h = cubicBaseGaugeExplicit (algebraMap A R) f g h := by
    apply AdjoinRoot.ringHom_ext
    · apply RingHom.ext
      intro z
      exact (cubicBaseGauge_base f g h z).trans (cubicBaseGaugeExplicit_base (algebraMap A R) f g h z).symm
    · exact (cubicBaseGauge_root f g h).trans (cubicBaseGaugeExplicit_root (algebraMap A R) f g h).symm
  simpa only [← hr] using cubicBaseGauge_projection f g h

end Generic

section GivenRingMap
variable {A R : Type} [CommRing A] [Nontrivial A] [CharP A 3]
  [CommRing R] [Nontrivial R] [CharP R 3]
variable (φ : A →+* R)

def quadBaseGaugeMap (f : Aˣ) (a b : Rˣ) (h : a * b ^ 2 = Units.map φ.toMonoidHom f) :
    QuadraticKummerAlgebra (f : A) →+* QuadraticKummerAlgebra (a : R) := by
  letI := φ.toAlgebra
  exact quadBaseGauge f a b h

def quadGaugeFibreIso (f : Aˣ) (a b : Rˣ) (h : a * b ^ 2 = Units.map φ.toMonoidHom f) :
    quadraticKummerProetaleObject a ≅
      (proetaleBaseChange (Spec.map (CommRingCat.ofHom φ))).obj (quadraticKummerProetaleObject f) := by
  letI := φ.toAlgebra
  exact quadraticKummerGaugeProetaleIso a b ≪≫
    eqToIso (congrArg quadraticKummerProetaleObject h) ≪≫ quadraticKummerProetaleBaseChangeIso f

def cubicGaugeFibreIso (f : A) (g : R) (h : g = φ f) :
    primeASProetaleObject 3 g ≅
      (proetaleBaseChange (Spec.map (CommRingCat.ofHom φ))).obj (primeASProetaleObject 3 f) := by
  letI := φ.toAlgebra
  exact eqToIso (congrArg (primeASProetaleObject 3) h) ≪≫ primeASProetaleBaseChangeIso 3 f

def QuadProjection (f : Aˣ) (a b : Rˣ)
    (h : a * b ^ 2 = Units.map φ.toMonoidHom f) : Prop :=
    (quadGaugeFibreIso φ f a b h).hom.left ≫
      pullback.fst (quadraticKummerProetaleObject f).hom (Spec.map (CommRingCat.ofHom φ)) =
      Spec.map (CommRingCat.ofHom (quadBaseGaugeMap φ f a b h))

theorem quadGaugeFibreIso_projection (f : Aˣ) (a b : Rˣ)
    (h : a * b ^ 2 = Units.map φ.toMonoidHom f) :
    QuadProjection φ f a b h := by
  letI := φ.toAlgebra
  exact quadBaseGauge_projection f a b h

theorem cubicGaugeFibreIso_projection (f : A) (g : R) (h : g = φ f) :
    (cubicGaugeFibreIso φ f g h).hom.left ≫
      pullback.fst (primeASCoverMap 3 f) (Spec.map (CommRingCat.ofHom φ)) =
      Spec.map (CommRingCat.ofHom (cubicBaseGaugeExplicit φ f g h)) := by
  letI := φ.toAlgebra
  exact cubicBaseGaugeExplicit_projection f g h

private theorem castDeckCovariance {I C : Type*} [Category C] (U : I → C)
    (action : (f : I) → Aut (U f)) {f g : I} (h : f = g) :
    (action f).inv ≫ (eqToIso (congrArg U h)).hom =
      (eqToIso (congrArg U h)).hom ≫ (action g).inv := by
  subst g
  simp

private theorem equivariance_comp {C : Type*} [Category C] {X Y Z : C}
    {a : X ⟶ X} {b : Y ⟶ Y} {c : Z ⟶ Z} {f : X ⟶ Y} {g : Y ⟶ Z}
    (hf : a ≫ f = f ≫ b) (hg : b ≫ g = g ≫ c) : a ≫ (f ≫ g) = (f ≫ g) ≫ c := by
  rw [← Category.assoc, hf, Category.assoc, hg, Category.assoc]

theorem quadGaugeFibreIso_deck (f : Aˣ) (a b : Rˣ) (h : a * b ^ 2 = Units.map φ.toMonoidHom f) (d : ℤˣ) :
    (quadraticKummerProetaleAction a d).inv ≫ (quadGaugeFibreIso φ f a b h).hom =
      (quadGaugeFibreIso φ f a b h).hom ≫ (proetaleBaseChange (Spec.map (CommRingCat.ofHom φ))).map
        (quadraticKummerProetaleAction f d).inv := by
  letI := φ.toAlgebra
  have h₁ := quadraticKummerGaugeProetaleIso_deck a b d
  have h₂ := castDeckCovariance quadraticKummerProetaleObject (fun z => quadraticKummerProetaleAction z d) h
  have h₃ := quadraticKummerProetaleBaseChangeIso_deck (B := R) f d
  change _ ≫ _ = _ ≫ (proetaleBaseChange (Spec.map (CommRingCat.ofHom φ))).map
    (quadraticKummerProetaleAction f d).inv at h₃
  simpa only [quadGaugeFibreIso, Iso.trans_hom, Category.assoc] using
    equivariance_comp h₁ (equivariance_comp h₂ h₃)

theorem cubicGaugeFibreIso_deck (f : A) (g : R) (h : g = φ f) (d : Multiplicative (ZMod 3)) :
    (primeASProetaleAction 3 g d).inv ≫ (cubicGaugeFibreIso φ f g h).hom =
      (cubicGaugeFibreIso φ f g h).hom ≫ (proetaleBaseChange (Spec.map (CommRingCat.ofHom φ))).map
        (primeASProetaleAction 3 f d).inv := by
  letI := φ.toAlgebra
  have h₁ := castDeckCovariance (primeASProetaleObject 3) (fun z => primeASProetaleAction 3 z d) h
  have h₂ := primeASProetaleBaseChangeIso_deck 3 (B := R) f d
  change _ ≫ _ = _ ≫ (proetaleBaseChange (Spec.map (CommRingCat.ofHom φ))).map
    (primeASProetaleAction 3 f d).inv at h₂
  simpa only [cubicGaugeFibreIso, Iso.trans_hom] using equivariance_comp h₁ h₂

end GivenRingMap

end Ree.FourierGrossStalk
