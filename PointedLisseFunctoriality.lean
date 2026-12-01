/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import SuzukiPointDescent
import Ladic.FiniteEtaleBaseChangeFiber
import Ladic.FiberFunctorMonodromyTopology
import Ladic.IntegralSheaf
import Mathlib.NumberTheory.Padics.PadicNumbers
import Mathlib.Analysis.Normed.Module.Basic
import Mathlib.RepresentationTheory.Intertwining

/-! A simultaneous pointed realization of lisse ℓ-adic sheaves.
Bhatt–Scholze's equivalence supplies the same continuous action for each
use of a sheaf and its point. The two pullback chains allow paths between
geometric points, as in the standard finite étale fibre functor. -/

noncomputable section
namespace Katz
open CategoryTheory AlgebraicGeometry Ladic
open scoped Padic
set_option autoImplicit false
set_option linter.unusedVariables false

structure ContinuousPointedLisseAction {Ω : Type} [Field Ω] [IsAlgClosed Ω]
    {X : Scheme} (E : Type) [NormedField E] (x : Spec (.of Ω) ⟶ X)
    (C : SheafOfModules (largeCoefficientRing X E)) (d : ℕ) where
  action : Representation E (FiniteEtaleFundamentalGroup x) ((Suzuki.pointSections E x).obj C)
  basis : Module.Basis (Fin d) E ((Suzuki.pointSections E x).obj C)
  continuousEntries :
    letI : TopologicalSpace (FiniteEtaleFundamentalGroup x) :=
      fiberFunctorAutomorphismTopology (finiteEtaleGeometricFiber x)
    ∀ i j, Continuous (fun g : FiniteEtaleFundamentalGroup x => basis.repr (action g (basis j)) i)
  atPoint (s : Spec (.of Ω) ≅ Spec (.of Ω)) (hs : s.hom ≫ x = x) :
    action (finiteEtaleFiberPrecompose x s hs) = ((Suzuki.pointSectionsAction E x s.hom hs).app C).hom

def pullbackWithPath {X Y : Scheme} {Ω Ω' : Type} [Field Ω] [IsAlgClosed Ω] [Field Ω'] [IsAlgClosed Ω']
    (f : X ⟶ Y) (x : Spec (.of Ω) ⟶ X) (y : Spec (.of Ω') ⟶ Y)
    (path : finiteEtaleGeometricFiber (x ≫ f) ≅ finiteEtaleGeometricFiber y) :
    FiniteEtaleFundamentalGroup x →* FiniteEtaleFundamentalGroup y :=
  (Aut.autMulEquivOfIso path).toMonoidHom.comp (finiteEtaleBaseChangeFundamentalGroupMap f x)

/-- Pointed equivalence and its pullback compatibility for the usual
étale fundamental group on normal affine schemes. Every stalk action
in a given realization is chosen through the same equivalence.
Cf. Bhatt–Scholze, 7.4.7, 7.4.8, 7.4.10 and SGA 1, Exposé V. -/
structure PointedLisseFunctoriality (ℓ : ℕ) [Fact ℓ.Prime]
    (E : Type) [NormedField E] [NormedAlgebra ℚ_[ℓ] E] [FiniteDimensional ℚ_[ℓ] E] where
  realization {R Ω : Type} [CommRing R] [IsDomain R] [IsIntegrallyClosed R] [IsNoetherianRing R]
    [Field Ω] [IsAlgClosed Ω] (x : Spec (.of Ω) ⟶ Spec (.of R))
    (A : SheafOfModules (largeCoefficientRing (Spec (.of R)) E)) (rank : ℕ)
    (ell : IsUnit (ℓ : R)) (lisse : IsLisseOfRank A rank) : ContinuousPointedLisseAction E x A rank
  pullLisse {X Y : Scheme} (p : X ⟶ Y)
    (A : SheafOfModules (largeCoefficientRing Y E)) (d : ℕ) :
    IsLisseOfRank A d → IsLisseOfRank ((largeCoefficientPullback E p).obj A) d
  descendLisse {X Y : Scheme} (p : X ⟶ Y) [Etale p] [Surjective p]
    (A : SheafOfModules (largeCoefficientRing Y E)) (d : ℕ) :
    IsLisseOfRank ((largeCoefficientPullback E p).obj A) d → IsLisseOfRank A d
  twoPullbacks {Q R S Ω Ω₁ Ω₂ Ω₃ Ω₄ : Type}
    [CommRing Q] [IsDomain Q] [IsIntegrallyClosed Q] [IsNoetherianRing Q]
    [CommRing R] [IsDomain R] [IsIntegrallyClosed R] [IsNoetherianRing R]
    [CommRing S] [IsDomain S] [IsIntegrallyClosed S] [IsNoetherianRing S]
    [Field Ω] [IsAlgClosed Ω] [Field Ω₁] [IsAlgClosed Ω₁] [Field Ω₂] [IsAlgClosed Ω₂]
    [Field Ω₃] [IsAlgClosed Ω₃] [Field Ω₄] [IsAlgClosed Ω₄]
    {Y Y' : Scheme}
    (p : Spec (.of Q) ⟶ Y) (f : Y ⟶ Spec (.of R))
    (p' : Spec (.of Q) ⟶ Y') (f' : Y' ⟶ Spec (.of S))
    (x : Spec (.of Ω) ⟶ Spec (.of Q)) (y : Spec (.of Ω₁) ⟶ Y) (y' : Spec (.of Ω₂) ⟶ Y')
    (z : Spec (.of Ω₃) ⟶ Spec (.of R)) (z' : Spec (.of Ω₄) ⟶ Spec (.of S))
    (ip : finiteEtaleGeometricFiber (x ≫ p) ≅ finiteEtaleGeometricFiber y)
    (ip' : finiteEtaleGeometricFiber (x ≫ p') ≅ finiteEtaleGeometricFiber y')
    (iF : finiteEtaleGeometricFiber (y ≫ f) ≅ finiteEtaleGeometricFiber z)
    (iF' : finiteEtaleGeometricFiber (y' ≫ f') ≅ finiteEtaleGeometricFiber z')
    (A : SheafOfModules (largeCoefficientRing (Spec (.of R)) E))
    (B : SheafOfModules (largeCoefficientRing (Spec (.of S)) E))
    (d : ℕ) (ellR : IsUnit (ℓ : R)) (ellS : IsUnit (ℓ : S))
    (lisseA : IsLisseOfRank A d) (lisseB : IsLisseOfRank B d)
    (iso : (largeCoefficientPullback E (p ≫ f)).obj A ≅ (largeCoefficientPullback E (p' ≫ f')).obj B) :
    Nonempty (Representation.Equiv
      ((realization z A d ellR lisseA).action.comp
        ((pullbackWithPath f y z iF).comp (pullbackWithPath p x y ip)))
      ((realization z' B d ellS lisseB).action.comp
        ((pullbackWithPath f' y' z' iF').comp (pullbackWithPath p' x y' ip'))))

end Katz
