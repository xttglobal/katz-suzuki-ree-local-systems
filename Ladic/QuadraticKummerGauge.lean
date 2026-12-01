/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import Ladic.QuadraticKummerGaugeAlgebra
public import Ladic.QuadraticKummerCharacterPullback
@[expose] public section
namespace Ladic
open CategoryTheory AlgebraicGeometry
variable {A : Type} [CommRing A] [Nontrivial A]
variable [CharP A 3]

noncomputable def quadraticKummerGaugeCoverIso (a b : Aˣ) :
    quadraticKummerCover a ≅ quadraticKummerCover (a * b^2) :=
  Scheme.Spec.mapIso (quadraticKummerGaugeAlgebraEquiv a b).toRingEquiv.toCommRingCatIso.op

theorem quadraticKummerGaugeCoverIso_over (a b : Aˣ) :
    (quadraticKummerGaugeCoverIso a b).hom ≫ quadraticKummerCoverMap (a * b^2) =
      quadraticKummerCoverMap a := by
  change Spec.map (CommRingCat.ofHom (quadraticKummerGaugeAlgebraEquiv a b).toRingHom) ≫
    Spec.map (CommRingCat.ofHom (algebraMap A (QuadraticKummerAlgebra (↑(a * b^2) : A)))) = _
  rw [← Spec.map_comp]
  congr 1
  apply CommRingCat.hom_ext
  apply RingHom.ext
  intro x
  exact (quadraticKummerGaugeAlgebraEquiv a b).commutes x

theorem quadraticKummerGaugeCoverIso_deck (a b : Aˣ) (d : ℤˣ) :
    quadraticKummerCoverTranslation a d ≫ (quadraticKummerGaugeCoverIso a b).hom =
      (quadraticKummerGaugeCoverIso a b).hom ≫ quadraticKummerCoverTranslation (a * b^2) d := by
  change Spec.map (CommRingCat.ofHom (quadraticKummerDeckAction (a : A) d).toRingHom) ≫
      Spec.map (CommRingCat.ofHom (quadraticKummerGaugeAlgebraEquiv a b).toRingHom) =
    Spec.map (CommRingCat.ofHom (quadraticKummerGaugeAlgebraEquiv a b).toRingHom) ≫
      Spec.map (CommRingCat.ofHom (quadraticKummerDeckAction (↑(a * b^2) : A) d).toRingHom)
  rw [← Spec.map_comp, ← Spec.map_comp]
  apply congrArg (fun f : CommRingCat.of (QuadraticKummerAlgebra (↑(a * b^2) : A)) ⟶
    CommRingCat.of (QuadraticKummerAlgebra (a : A)) => Spec.map f)
  apply CommRingCat.hom_ext
  exact congrArg AlgHom.toRingHom (quadraticKummerGaugeForward_deck a b d).symm

noncomputable def quadraticKummerGaugeProetaleIso (a b : Aˣ) :
    quadraticKummerProetaleObject a ≅ quadraticKummerProetaleObject (a * b^2) :=
  MorphismProperty.Over.isoMk (quadraticKummerGaugeCoverIso a b)
    (quadraticKummerGaugeCoverIso_over a b)

theorem quadraticKummerGaugeProetaleIso_deck (a b : Aˣ) (d : ℤˣ) :
    (quadraticKummerProetaleAction a d).inv ≫ (quadraticKummerGaugeProetaleIso a b).hom =
      (quadraticKummerGaugeProetaleIso a b).hom ≫
        (quadraticKummerProetaleAction (a * b^2) d).inv := by
  apply MorphismProperty.Over.Hom.ext
  exact quadraticKummerGaugeCoverIso_deck a b d

noncomputable def quadraticKummerLadicSheaf_squareUnitIso
    (ℓ : ℕ) [Fact ℓ.Prime] (a b : Aˣ) :
    quadraticKummerLadicSheaf ℓ (a * b^2) ≅ quadraticKummerLadicSheaf ℓ a :=
  characterSheafIso (quadraticKummerProetaleAction a)
    (quadraticKummerProetaleAction (a * b^2))
    (quadraticSignCharacter (primeCoefficientField 3 ℓ))
    (quadraticKummerGaugeProetaleIso a b) (quadraticKummerGaugeProetaleIso_deck a b)

/-- An odd power changes a Kummer parameter by an explicitly exhibited square. -/
noncomputable def quadraticKummerLadicSheaf_mulOddPowerIso
    (ℓ : ℕ) [Fact ℓ.Prime] (a b : Aˣ) (d : ℕ) (hd : Odd d) :
    quadraticKummerLadicSheaf ℓ (a * b^d) ≅ quadraticKummerLadicSheaf ℓ (a * b) := by
  classical
  let k := Classical.choose hd
  have hk : d = 2 * k + 1 := Classical.choose_spec hd
  have h : a * b^d = (a * b) * (b^k)^2 := by
    rw [hk, pow_add, pow_one, ← pow_mul, Nat.mul_comm 2 k]
    ac_rfl
  exact eqToIso (congrArg (quadraticKummerLadicSheaf ℓ) h) ≪≫
    quadraticKummerLadicSheaf_squareUnitIso ℓ (a * b) (b^k)

noncomputable def quadraticKummerLadicSheaf_oddPowerIso
    (ℓ : ℕ) [Fact ℓ.Prime] (b : Aˣ) (d : ℕ) (hd : Odd d) :
    quadraticKummerLadicSheaf ℓ (b^d) ≅ quadraticKummerLadicSheaf ℓ b := by
  simpa only [one_mul] using quadraticKummerLadicSheaf_mulOddPowerIso ℓ 1 b d hd

end Ladic
