/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import ReeMarkedSeventhLift
import ReeMarkedGeometricImage
import Ladic.TorsorFiberFunctorPullback

/-! An étale route from one to the generic Kummer point transports the
regular cover, its reference point, and its Ree quotient. -/
noncomputable section
namespace Ree.RationalEquationField
open CategoryTheory CategoryTheory.Functor AlgebraicGeometry Ladic Katz
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 400000
variable {n : ℕ} (hn : 1 ≤ n)
local notation "x₀" => reeOriginalKummerPoint hn
variable {x₁ : Spec (.of (LaurentTower.Constants n)) ⟶ actualGm n}
local notation "F₀" => finiteEtaleGeometricFiber x₀
local notation "F₁" => finiteEtaleGeometricFiber x₁
local notation "H" => finiteEtaleBaseChange (reeMarkedKummerToFree hn)
local notation "Y" => reeFreeFiniteEtaleObject n
local notation "p₀" => reeFreeFiberPoint n (reeFreeGenericPoint n)
local notation "reg₀" => reeFreeFiniteEtaleFiber_regular n (reeFreeGenericPoint n)
local notation "deck" => reeFreeFiniteEtaleDeckAction n
local notation "Fq" => finiteEtaleGeometricFiber (reeFreeGroupPoint n)

private def markedGenericFiberIso (route : F₁ ≅ F₀) : H ⋙ F₁ ≅ Fq :=
  ((Functor.whiskeringLeft _ _ _).obj H).mapIso route ≪≫ finiteEtaleBaseChangeFiberIso (reeMarkedKummerToFree hn) x₀ ≪≫
    eqToIso (congrArg finiteEtaleGeometricFiber (reeMarkedKummer_point_exists hn).choose_spec)

def markedKummerReference (route : F₁ ≅ F₀) : (F₁).obj (markedKummerTorsor hn) :=
  torsorFunctorPullbackPoint H F₁ Fq Y p₀ (markedGenericFiberIso hn route)

theorem markedKummerReference_regular (route : F₁ ≅ F₀) : Function.Bijective (fun g : ReeMatrixGroup n =>
    (F₁).map (markedKummerDeck hn g).hom (markedKummerReference hn route)) :=
  torsorFunctorPullbackFiber_regular H F₁ Fq Y deck p₀ reg₀ (markedGenericFiberIso hn route)

abbrev markedKummerMonodromy (route : F₁ ≅ F₀) : FiniteEtaleFundamentalGroup x₁ →* ReeMatrixGroup n :=
  torsorFiberMonodromy F₁ (markedKummerTorsor hn) (markedKummerDeck hn)
    (markedKummerReference hn route) (markedKummerReference_regular hn route)

theorem markedKummerMonodromy_path (route : F₁ ≅ F₀) (a : FiniteEtaleFundamentalGroup x₁) :
    markedKummerMonodromy hn route a =
      reeFreeGeometricMonodromy n (reeMarkedKummerFundamentalMap hn x₀
        (reeMarkedKummer_point_exists hn).choose_spec (Aut.autMulEquivOfIso route a)) := by
  have h := torsorFunctorPullbackMonodromy H F₁ Fq Y deck p₀ reg₀ (markedGenericFiberIso hn route) a
  refine h.trans ?_
  apply congrArg (reeFreeGeometricMonodromy n)
  apply Iso.ext
  apply NatTrans.ext
  funext W
  apply ConcreteCategory.hom_ext
  intro w
  dsimp [markedGenericFiberIso, reeMarkedKummerFundamentalMap, finiteEtaleBaseChangeFundamentalGroupMap,
    Aut.autMulEquivOfIso]
  rfl

theorem markedKummerMonodromy_surjective (route : F₁ ≅ F₀) (subgroup : PointedPowerCoverSubgroup) :
    Function.Surjective (markedKummerMonodromy hn route) := by
  intro g
  obtain ⟨u,hu⟩ := reeMarkedKummerGross_surjective hn x₀ (reeMarkedKummer_point_exists hn).choose_spec subgroup g
  refine ⟨(Aut.autMulEquivOfIso route).symm u, ?_⟩
  rw [markedKummerMonodromy_path, MulEquiv.apply_symm_apply]
  exact hu

theorem markedReferenceSeventh (route : finiteEtaleGeometricFiber (markedPointOne n) ≅ F₀) {x : gluedScheme n} (hx : x ∈ originalSeventhLocus n)
    (transitive : ∀ y ∈ originalSeventhLocus n, ∃ g : ReeMatrixGroup n, (matrixCurveAction n g).hom x = y)
    (free : ∀ g : ReeMatrixGroup n, (matrixCurveAction n g).hom x = x → g = 1)
    {c : LaurentTower.Constants n} (atMark : orbitCover n x = baseFinitePoint n c)
    (pos : c - originalOrbitTameValue hn = 1) :
    ∃ g : ReeMatrixGroup n, g^7 = 1 ∧
      MarkedWeil.fiberOperator _ _ _ (markedPointOne_frobenius n) _ _ (markedKummerFrobenius_cover hn)
        (markedKummerReference hn route) =
          (finiteEtaleGeometricFiber (markedPointOne n)).map (markedKummerDeck hn g).hom (markedKummerReference hn route) := by
  obtain ⟨p,g,h7,_,he⟩ := markedSeventhLift hn hx transitive free atMark pos
  exact MarkedWeil.seventh_at_reference _ _ _ (markedPointOne_frobenius n) _ _
    (markedKummerFrobenius_cover hn) (markedKummerDeck hn) (markedKummerReference hn route)
    (markedKummerReference_regular hn route) (markedKummerFrobenius_deck hn) h7 he

end Ree.RationalEquationField
