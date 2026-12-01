/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import ReeMarkedKummerPath
import ReeMarkedFourierRationalPoint
import ReeKatzArithmeticApplication
import Ladic.FiniteEtaleNativeFundamentalComposition

/-! Transport geometric Frobenius at the rational mark to the basepoint
of the defining-field Fourier sheaf. The same path transports geometric
loops and the reference point of the finite Gross cover. -/
noncomputable section
namespace Ree.MarkedWeil
open CategoryTheory AlgebraicGeometry Ladic
universe u
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
variable {X Y Z W : Scheme.{u}} {Ω Ω' : Type u} [Field Ω] [Field Ω'] [IsSepClosed Ω] [IsSepClosed Ω']
  {x : Spec (.of Ω) ⟶ X} {x' : Spec (.of Ω') ⟶ X}

def pathAlong (f : X ⟶ Y) (r : finiteEtaleGeometricFiber x ≅ finiteEtaleGeometricFiber x') :
    finiteEtaleGeometricFiber (x ≫ f) ≅ finiteEtaleGeometricFiber (x' ≫ f) :=
  (finiteEtaleBaseChangeFiberIso f x).symm ≪≫
    ((Functor.whiskeringLeft _ _ _).obj (finiteEtaleBaseChange f)).mapIso r ≪≫
    finiteEtaleBaseChangeFiberIso f x'

theorem pathAlong_map (f : X ⟶ Y) (r : finiteEtaleGeometricFiber x ≅ finiteEtaleGeometricFiber x')
    (s : FiniteEtaleFundamentalGroup x) :
    Aut.autMulEquivOfIso (pathAlong f r) (finiteEtaleBaseChangeFundamentalGroupMap f x s) =
      finiteEtaleBaseChangeFundamentalGroupMap f x' (Aut.autMulEquivOfIso r s) := by
  apply Iso.ext
  apply NatTrans.ext
  funext U
  apply ConcreteCategory.hom_ext
  intro p
  let a := finiteEtaleBaseChangeFiberEquiv f x U
  let b := finiteEtaleBaseChangeFiberEquiv f x' U
  let V := (finiteEtaleBaseChange f).obj U
  change b (r.hom.app V (a.symm (a (s.hom.app V (a.symm (a (r.inv.app V (b.symm p)))))))) =
    b (r.hom.app V (s.hom.app V (r.inv.app V (b.symm p))))
  rw [a.symm_apply_apply, a.symm_apply_apply]

def pointFiberIso {ξ ξ' : Spec (.of Ω) ⟶ W} (h : ξ=ξ') :
    finiteEtaleGeometricFiber ξ ≅ finiteEtaleGeometricFiber ξ' :=
  NatIso.ofComponents (fun _ => (Equiv.subtypeEquivRight fun _ => by rw [h]).toIso)
    (by intro Y Z f; apply ConcreteCategory.hom_ext; intro p; rfl)

def threeFiberIso (x : Spec (.of Ω) ⟶ X) (f : X ⟶ Y) (g : Y ⟶ Z) (k : Z ⟶ W) :
    finiteEtaleGeometricFiber (x ≫ f ≫ g ≫ k) ≅ finiteEtaleGeometricFiber (((x ≫ f) ≫ g) ≫ k) :=
  pointFiberIso (by simp only [Category.assoc])

theorem threeFiberIso_map (x : Spec (.of Ω) ⟶ X) (f : X ⟶ Y) (g : Y ⟶ Z) (k : Z ⟶ W)
    (s : FiniteEtaleFundamentalGroup x) :
    Aut.autMulEquivOfIso (threeFiberIso x f g k) (finiteEtaleBaseChangeFundamentalGroupMap (f ≫ g ≫ k) x s) =
      finiteEtaleBaseChangeFundamentalGroupMap k ((x ≫ f) ≫ g)
        (finiteEtaleBaseChangeFundamentalGroupMap g (x ≫ f) (finiteEtaleBaseChangeFundamentalGroupMap f x s)) := by
  apply Iso.ext
  apply NatTrans.ext
  funext U
  apply ConcreteCategory.hom_ext
  intro p
  apply Subtype.ext
  let v : (finiteEtaleGeometricFiber ((x ≫ f) ≫ g ≫ k)).obj U :=
    ⟨p.val,p.property.trans (Category.assoc _ _ _)⟩
  exact (finiteEtaleBaseChangeFundamentalGroupMap_composition_apply f (g ≫ k) x s U v).symm.trans
    (finiteEtaleBaseChangeFundamentalGroupMap_composition_apply g k (x ≫ f)
      (finiteEtaleBaseChangeFundamentalGroupMap f x s) U p).symm

end Ree.MarkedWeil

namespace Ree.RationalEquationField
open CategoryTheory AlgebraicGeometry Ladic MarkedWeil
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
variable {n : ℕ} (hn : 1 ≤ n)
local notation "x₀" => reeOriginalKummerPoint hn
local notation "x₁" => markedPointOne n
local notation "j" => reeOriginalFourierFundamentalMap x₀
local notation "ιG" => finiteEtaleBaseChangeFundamentalGroupMap (reeAffineDefiningFieldProjection n) (reeOriginalFourierPoint x₀)
local notation "Γq" => FiniteEtaleFundamentalGroup (reeOriginalFourierPoint x₀ ≫ reeAffineDefiningFieldProjection n)
local notation "Route" => finiteEtaleGeometricFiber x₁ ≅ finiteEtaleGeometricFiber x₀
local notation "π" => markedFourierProjection n
local notation "α" => geometricTwist x₁ (markedGmFrobenius n) (markedConstantFrobenius n) (markedPointOne_frobenius n)

def markedArithmeticRoute (r : Route) : finiteEtaleGeometricFiber (x₁ ≫ π) ≅
    finiteEtaleGeometricFiber (reeOriginalFourierPoint x₀ ≫ reeAffineDefiningFieldProjection n) :=
  pathAlong π r ≪≫ threeFiberIso x₀ (multiplicativeLineInclusion (LaurentTower.Constants n))
    (reeAffineFourierFrobenius n) (reeAffineDefiningFieldProjection n)

def markedArithmeticFrobenius (r : Route) : Γq :=
  Aut.autMulEquivOfIso (markedArithmeticRoute hn r) (markedFourierGeometricFrobenius n)

def markedGeometricMap (r : Route) : FiniteEtaleFundamentalGroup x₁ →* Γq :=
  (ιG).comp ((j).comp (Aut.autMulEquivOfIso r).toMonoidHom)

private theorem markedArithmeticRoute_map (r : Route) (s : FiniteEtaleFundamentalGroup x₁) :
    Aut.autMulEquivOfIso (markedArithmeticRoute hn r) (finiteEtaleBaseChangeFundamentalGroupMap π x₁ s) =
      markedGeometricMap hn r s := by
  let e := threeFiberIso x₀ (multiplicativeLineInclusion (LaurentTower.Constants n))
    (reeAffineFourierFrobenius n) (reeAffineDefiningFieldProjection n)
  change Aut.autMulEquivOfIso e (Aut.autMulEquivOfIso (pathAlong π r)
    (finiteEtaleBaseChangeFundamentalGroupMap π x₁ s)) = _
  rw [pathAlong_map]
  exact threeFiberIso_map x₀ (multiplicativeLineInclusion (LaurentTower.Constants n))
    (reeAffineFourierFrobenius n) (reeAffineDefiningFieldProjection n) (Aut.autMulEquivOfIso r s)

theorem markedArithmeticFrobenius_conjugation (r : Route) (s : FiniteEtaleFundamentalGroup x₁) :
    markedArithmeticFrobenius hn r * markedGeometricMap hn r s =
      markedGeometricMap hn r (α s) * markedArithmeticFrobenius hn r := by
  have he := congrArg (Aut.autMulEquivOfIso (markedArithmeticRoute hn r))
    (arithmetic_conjugation x₁ (markedGmFrobenius n) (markedConstantFrobenius n) (markedPointOne_frobenius n)
      π (markedFourierProjection_frobenius n) s)
  simpa only [map_mul,markedArithmeticRoute_map,markedArithmeticFrobenius,markedFourierGeometricFrobenius] using he

def markedArithmeticDeck (r : Route) : ReeMatrixGroup n :=
  weilDeckElement _ _ _ (markedPointOne_frobenius n) _ _ (markedKummerFrobenius_cover hn)
    (markedKummerDeck hn) (markedKummerReference hn r) (markedKummerReference_regular hn r)

theorem markedArithmeticDeck_conjugation (r : Route) (s : FiniteEtaleFundamentalGroup x₁) :
    markedArithmeticDeck hn r * markedKummerMonodromy hn r s =
      markedKummerMonodromy hn r (α s) * markedArithmeticDeck hn r :=
  weilDeck_conjugation _ _ _ (markedPointOne_frobenius n) _ _ (markedKummerFrobenius_cover hn)
    (markedKummerDeck hn) (markedKummerReference hn r) (markedKummerReference_regular hn r)
    (markedKummerFrobenius_deck hn) s

end Ree.RationalEquationField
