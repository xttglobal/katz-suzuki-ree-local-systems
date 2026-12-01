/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import ReePrymDoubleFieldDegree

/-! The finite degree-two morphism of the proper normalizations restricts
to exactly the map (x,y) ↦ (x²,y) of their affine equations. -/
noncomputable section
namespace Ree.DefiningField.PrymModel
open AlgebraicGeometry CategoryTheory Ladic Polynomial InfinityChart
set_option backward.isDefEq.respectTransparency false
set_option quotPrecheck false
set_option maxHeartbeats 900000
variable {k : Type} [Field k] [CharP k 3] (f : k[X])
local notation "big" => f.comp (X^2)
local notation "A₂" => PrimeASAlgebra 3 big
local notation "G" => prymCubicField big
local notation "F" => prymCubicField f

private theorem dominantSpecMap {R S : Type} [CommRing R] [CommRing S] (f : R →+* S)
    (inj : Function.Injective f) : IsDominant (Spec.map (CommRingCat.ofHom f)) := by
  constructor
  exact (PrimeSpectrum.denseRange_comap_iff_ker_le_nilRadical f).mpr
    (by intro r hr; have h : f r = 0 := hr; have eq := inj (h.trans f.map_zero.symm); subst r; exact Ideal.zero_mem _)

theorem prymCompactCover_affine (pos : 0 < f.natDegree) (prime : ¬3 ∣ f.natDegree)
    (pos₂ : 0 < (big).natDegree) (prime₂ : ¬3 ∣ (big).natDegree) :
    affineCubicChart big pos₂ prime₂ ≫ prymCompactCover k f =
      prymSquareMap f ≫ affineCubicChart f pos prime := by
  letI : IsDomain A₂ := cubicPrimeToDegree_affine_isDomain big pos₂ prime₂
  let inc := (primeASBaseChangeHom 3 (B := RatFunc k) big).toRingHom
  letI : Algebra A₂ G := inc.toAlgebra
  letI : IsFractionRing A₂ G := affineGenericFraction big pos₂ prime₂
  letI : IsDominant (Spec.map (CommRingCat.ofHom inc)) :=
    dominantSpecMap inc (IsFractionRing.injective A₂ G)
  letI := (primeToDegree_proper k f pos prime).1
  apply ext_of_isDominant_of_isSeparated (cover k F) _ (Spec.map (CommRingCat.ofHom inc))
  · rw [← Category.assoc, affineCubicChart_generic, prymCompactCover_generic]
    rw [← Category.assoc]
    change Spec.map (CommRingCat.ofHom (prymSquareFieldMap k f)) ≫ (genericMorphism k F).toNormalization =
      (Spec.map (CommRingCat.ofHom inc) ≫ Spec.map _) ≫ affineCubicChart f pos prime
    rw [← Spec.map_comp, ← affineCubicChart_generic f pos prime, ← Category.assoc, ← Spec.map_comp]
    apply congrArg (fun a => Spec.map (CommRingCat.ofHom a) ≫ affineCubicChart f pos prime)
    exact prymField_affine_square f
  · rw [Category.assoc, Category.assoc, prymCompactCover_over, ← Category.assoc,
      affineCubicChart_over, affineCubicChart_over, Category.assoc, affine_squareRationalLine]
    change Spec.map _ ≫ Spec.map _ ≫ RationalBase.affine = Spec.map _ ≫ Spec.map _ ≫ RationalBase.affine
    rw [← Category.assoc, ← Category.assoc, ← Spec.map_comp, ← Spec.map_comp]
    apply congrArg (fun a : k[X] →+* A₂ => Spec.map (CommRingCat.ofHom a) ≫ RationalBase.affine)
    apply RingHom.ext
    intro p
    change algebraMap k[X] A₂ (p.comp (X^2)) = prymSquareHom f (algebraMap k[X] (PrimeASAlgebra 3 f) p)
    simp only [prymSquareHom, AdjoinRoot.algebraMap_eq, AdjoinRoot.liftAlgHom_of]
    rfl

end Ree.DefiningField.PrymModel
