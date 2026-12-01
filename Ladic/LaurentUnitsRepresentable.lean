/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import Ladic.CommAlgFinitePresentable
public import Mathlib.Algebra.Polynomial.Laurent
public import Mathlib.RingTheory.Localization.Away.AdjoinRoot

/-! Units are represented by the finitely presented Laurent polynomial algebra.
This is the affine finite-presentation input for structural Gm descent. -/

@[expose] public noncomputable section
open CategoryTheory CategoryTheory.Limits Opposite Polynomial
universe u
namespace Ladic
variable (R : Type u) [CommRing R]

private instance laurent_scalarTower : IsScalarTower R R[X] (LaurentPolynomial R) :=
  IsScalarTower.of_algebraMap_eq fun r => by
    change LaurentPolynomial.C r = Polynomial.toLaurent (Polynomial.C r)
    exact (Polynomial.toLaurent_C r).symm

def laurentVariableUnit : (LaurentPolynomial R)ˣ :=
  unitOfInvertible (LaurentPolynomial.T 1)

def laurentEvalAlgHom {S : Type u} [CommRing S] [Algebra R S] (a : Sˣ) :
    LaurentPolynomial R →ₐ[R] S where
  toRingHom := LaurentPolynomial.eval₂ (algebraMap R S) a
  commutes' r := LaurentPolynomial.eval₂_C (algebraMap R S) a r

/-- A Laurent algebra map is uniquely specified by the image of its variable unit. -/
def laurentAlgHomUnitsEquiv (S : Type u) [CommRing S] [Algebra R S] :
    (LaurentPolynomial R →ₐ[R] S) ≃ Sˣ where
  toFun f := Units.map f.toMonoidHom (laurentVariableUnit R)
  invFun := laurentEvalAlgHom R
  left_inv f := by
    apply IsLocalization.algHom_ext (Submonoid.powers (X : R[X]))
    apply Polynomial.algHom_ext
    change LaurentPolynomial.eval₂ (algebraMap R S)
      (Units.map f.toMonoidHom (laurentVariableUnit R)) (Polynomial.toLaurent X) =
        f (Polynomial.toLaurent X)
    rw [Polynomial.toLaurent_X, LaurentPolynomial.eval₂_T]
    simp [laurentVariableUnit, unitOfInvertible]
  right_inv a := by
    apply Units.ext
    change LaurentPolynomial.eval₂ (algebraMap R S) a (LaurentPolynomial.T 1) = a.val
    rw [LaurentPolynomial.eval₂_T]
    simp

/-- The representing algebra is finitely presented over the base. -/
theorem laurent_finitePresentation : Algebra.FinitePresentation R (LaurentPolynomial R) := by
  letI : Algebra.FinitePresentation R[X] (LaurentPolynomial R) :=
    IsLocalization.Away.finitePresentation (X : R[X])
  exact Algebra.FinitePresentation.trans R R[X] (LaurentPolynomial R)

/-- The ordinary unit-valued functor on commutative algebras. -/
def commAlgUnits : CommAlgCat.{u} R ⥤ Type u where
  obj A := Aˣ
  map f := ↾fun a => Units.map f.hom.toMonoidHom a
  map_id A := by
    apply ConcreteCategory.ext_apply
    intro a
    apply Units.ext
    rfl
  map_comp f g := by
    apply ConcreteCategory.ext_apply
    intro a
    apply Units.ext
    rfl

/-- The finite-presentation representing isomorphism is natural in the algebra. -/
def commAlgUnitsRepresentingIso :
    coyoneda.obj (op (CommAlgCat.of R (LaurentPolynomial R))) ≅ commAlgUnits R :=
  NatIso.ofComponents (fun A =>
    ({ toFun := fun f => (laurentAlgHomUnitsEquiv R A) f.hom
       invFun := fun a => CommAlgCat.ofHom ((laurentAlgHomUnitsEquiv R A).symm a)
       left_inv := fun f => by
         apply CommAlgCat.hom_ext
         exact (laurentAlgHomUnitsEquiv R A).symm_apply_apply f.hom
       right_inv := fun a => (laurentAlgHomUnitsEquiv R A).apply_symm_apply a } :
      ((CommAlgCat.of R (LaurentPolynomial R)) ⟶ A) ≃ Aˣ).toIso)
    (by
      intro A B f
      apply ConcreteCategory.ext_apply
      intro g
      apply Units.ext
      rfl)

/-- Unit sections commute with every small filtered colimit of algebras. -/
def commAlgUnits_isColimit
    {J : Type u} [SmallCategory J] [IsFiltered J]
    {F : J ⥤ CommAlgCat.{u} R} (c : Cocone F) (hc : IsColimit c) :
    IsColimit ((commAlgUnits R).mapCocone c) := by
  letI := laurent_finitePresentation R
  haveI : IsFinitelyPresentable.{u} (CommAlgCat.of R (LaurentPolynomial R)) :=
    commAlg_isFinitelyPresentable R _
  haveI : PreservesColimit F (commAlgUnits R) :=
    preservesColimit_of_natIso F (commAlgUnitsRepresentingIso R)
  exact isColimitOfPreserves (commAlgUnits R) hc

end Ladic
