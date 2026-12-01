/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Ladic.FiniteEtaleBaseChangeFiber
import Ladic.TorsorFiberMonodromy

/-! A semilinear change of geometric point acts on the geometric fundamental
group. The action on a cover with descent is computed on field points. -/
noncomputable section
namespace Ree.MarkedWeil
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry Ladic
universe u
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
variable {X : Scheme.{u}} {Ω : Type u} [Field Ω] [IsSepClosed Ω]
    (ξ : Spec (.of Ω) ⟶ X) (b : X ≅ X) (s : Spec (.of Ω) ≅ Spec (.of Ω))
    (base : ξ ≫ b.hom = s.hom ≫ ξ)

def twist (b : X ≅ X) : FiniteEtaleOver X ⥤ FiniteEtaleOver X where
  obj Y := by
    letI : IsFinite Y.hom := Y.prop.1
    letI : Etale Y.hom := Y.prop.2
    exact MorphismProperty.Over.mk ⊤ (Y.hom ≫ b.inv) ⟨inferInstance, inferInstance⟩
  map {Y Z} f := MorphismProperty.Over.homMk f.hom.left (by
    change f.hom.left ≫ (Z.hom ≫ b.inv) = Y.hom ≫ b.inv
    rw [← Category.assoc, MorphismProperty.Over.w])
  map_id _ := by apply MorphismProperty.Over.Hom.ext; rfl
  map_comp _ _ := by apply MorphismProperty.Over.Hom.ext; rfl

private theorem twistFiber_source (Y : FiniteEtaleOver X)
    (p : (finiteEtaleGeometricFiber ξ).obj ((twist b).obj Y)) :
    p.val ≫ Y.hom = ξ ≫ b.hom := by
  have hp := p.property
  change p.val ≫ (Y.hom ≫ b.inv) = ξ at hp
  simpa only [Category.assoc, Iso.inv_hom_id, Category.comp_id] using
    congrArg (fun f => f ≫ b.hom) hp

def twistFiberEquiv (Y : FiniteEtaleOver X) :
    (finiteEtaleGeometricFiber ξ).obj ((twist b).obj Y) ≃ (finiteEtaleGeometricFiber ξ).obj Y where
  toFun p := ⟨s.inv ≫ p.val, by
    rw [Category.assoc, twistFiber_source ξ b, base, Iso.inv_hom_id_assoc]⟩
  invFun p := ⟨s.hom ≫ p.val, by
    change (s.hom ≫ p.val) ≫ (Y.hom ≫ b.inv) = ξ
    rw [Category.assoc, ← Category.assoc p.val Y.hom, p.property, ← Category.assoc,
      ← base, Category.assoc, Iso.hom_inv_id, Category.comp_id]⟩
  left_inv p := Subtype.ext (s.hom_inv_id_assoc p.val)
  right_inv p := Subtype.ext (s.inv_hom_id_assoc p.val)

def twistFiberIso : twist b ⋙ finiteEtaleGeometricFiber ξ ≅ finiteEtaleGeometricFiber ξ :=
  NatIso.ofComponents (fun Y => (twistFiberEquiv ξ b s base Y).toIso) (by
    intro Y Z f
    apply ConcreteCategory.hom_ext
    intro p
    apply Subtype.ext
    exact (Category.assoc s.inv p.val f.hom.left).symm)

def geometricTwist : FiniteEtaleFundamentalGroup ξ →* FiniteEtaleFundamentalGroup ξ :=
  (Aut.autMulEquivOfIso (twistFiberIso ξ b s base)).toMonoidHom.comp
    (Functor.mapAut (finiteEtaleGeometricFiber ξ)
      ((Functor.whiskeringLeft _ _ (Type u)).obj (twist b)))

/-- A morphism lifting the semilinear base automorphism suffices to calculate
the conjugation square on this cover. -/
def liftToTwist (Y : FiniteEtaleOver X) (S : Y.left ⟶ Y.left)
    (sq : S ≫ Y.hom = Y.hom ≫ b.hom) : Y ⟶ (twist b).obj Y :=
  MorphismProperty.Over.homMk S (by
    change S ≫ (Y.hom ≫ b.inv) = Y.hom
    rw [← Category.assoc, sq, Category.assoc, Iso.hom_inv_id, Category.comp_id])

def fiberOperator (Y : FiniteEtaleOver X) (S : Y.left ⟶ Y.left) (sq : S ≫ Y.hom = Y.hom ≫ b.hom)
    (p : (finiteEtaleGeometricFiber ξ).obj Y) : (finiteEtaleGeometricFiber ξ).obj Y :=
  twistFiberEquiv ξ b s base Y ((finiteEtaleGeometricFiber ξ).map (liftToTwist b Y S sq) p)

theorem fiberOperator_val (Y : FiniteEtaleOver X) (S : Y.left ⟶ Y.left)
    (sq : S ≫ Y.hom = Y.hom ≫ b.hom) (p : (finiteEtaleGeometricFiber ξ).obj Y) :
    (fiberOperator ξ b s base Y S sq p).val = s.inv ≫ p.val ≫ S := rfl

theorem fiberOperator_conjugation (g : FiniteEtaleFundamentalGroup ξ)
    (Y : FiniteEtaleOver X) (S : Y.left ⟶ Y.left) (sq : S ≫ Y.hom = Y.hom ≫ b.hom)
    (p : (finiteEtaleGeometricFiber ξ).obj Y) :
    fiberOperator ξ b s base Y S sq (g.hom.app Y p) =
      (geometricTwist ξ b s base g).hom.app Y (fiberOperator ξ b s base Y S sq p) := by
  let e := twistFiberEquiv ξ b s base Y
  let f := (finiteEtaleGeometricFiber ξ).map (liftToTwist b Y S sq)
  change e (f (g.hom.app Y p)) = e (g.hom.app ((twist b).obj Y) (e.symm (e (f p))))
  rw [e.symm_apply_apply]
  exact congrArg e ((ConcreteCategory.congr_hom (g.hom.naturality (liftToTwist b Y S sq)) p).symm)

section Arithmetic
variable {X₀ : Scheme.{u}} (π : X ⟶ X₀) (overBase : b.hom ≫ π = π)

include base overBase in
theorem rational_fixed : s.inv ≫ (ξ ≫ π) = ξ ≫ π := by
  have h : s.hom ≫ (ξ ≫ π) = ξ ≫ π := by
    rw [← Category.assoc, ← base, Category.assoc, overBase]
  calc
    s.inv ≫ (ξ ≫ π) = s.inv ≫ s.hom ≫ (ξ ≫ π) := congrArg (fun f => s.inv ≫ f) h.symm
    _ = ξ ≫ π := s.inv_hom_id_assoc _

/-- The common geometric Frobenius in the arithmetic fundamental group. -/
def arithmeticElement : FiniteEtaleFundamentalGroup (ξ ≫ π) :=
  finiteEtaleFiberPrecompose _ s.symm (rational_fixed ξ b s base π overBase)

private def pullbackLift (W : FiniteEtaleOver X₀) :
    ((finiteEtaleBaseChange π).obj W).left ⟶ ((finiteEtaleBaseChange π).obj W).left :=
  pullback.lift (pullback.fst W.hom π) (pullback.snd W.hom π ≫ b.hom)
    (by rw [pullback.condition, Category.assoc, overBase])

private theorem pullbackLift_sq (W : FiniteEtaleOver X₀) :
    pullbackLift b π overBase W ≫ ((finiteEtaleBaseChange π).obj W).hom =
      ((finiteEtaleBaseChange π).obj W).hom ≫ b.hom :=
  pullback.lift_snd _ _ _

private theorem pullbackOperator (W : FiniteEtaleOver X₀)
    (p : (finiteEtaleGeometricFiber ξ).obj ((finiteEtaleBaseChange π).obj W)) :
    finiteEtaleBaseChangeFiberEquiv π ξ W
      (fiberOperator ξ b s base _ (pullbackLift b π overBase W) (pullbackLift_sq b π overBase W) p) =
      (arithmeticElement ξ b s base π overBase).hom.app W (finiteEtaleBaseChangeFiberEquiv π ξ W p) := by
  apply Subtype.ext
  rw [finiteEtaleBaseChangeFiberEquiv_val, fiberOperator_val]
  change (s.inv ≫ p.val ≫ pullbackLift b π overBase W) ≫ pullback.fst W.hom π =
    s.inv ≫ p.val ≫ pullback.fst W.hom π
  simp only [Category.assoc, pullbackLift, pullback.lift_fst]

private theorem projection_on_fiber (g : FiniteEtaleFundamentalGroup ξ) (W : FiniteEtaleOver X₀)
    (p : (finiteEtaleGeometricFiber ξ).obj ((finiteEtaleBaseChange π).obj W)) :
    finiteEtaleBaseChangeFiberEquiv π ξ W (g.hom.app ((finiteEtaleBaseChange π).obj W) p) =
      (finiteEtaleBaseChangeFundamentalGroupMap π ξ g).hom.app W (finiteEtaleBaseChangeFiberEquiv π ξ W p) := by
  apply Subtype.ext
  rw [finiteEtaleBaseChangeFundamentalGroupMap_apply, Equiv.symm_apply_apply]
  rfl

theorem arithmetic_conjugation (g : FiniteEtaleFundamentalGroup ξ) :
    arithmeticElement ξ b s base π overBase * finiteEtaleBaseChangeFundamentalGroupMap π ξ g =
    finiteEtaleBaseChangeFundamentalGroupMap π ξ (geometricTwist ξ b s base g) *
      arithmeticElement ξ b s base π overBase := by
  apply Iso.ext
  apply NatTrans.ext
  funext W
  apply ConcreteCategory.hom_ext
  intro y
  obtain ⟨p, rfl⟩ := (finiteEtaleBaseChangeFiberEquiv π ξ W).surjective y
  let A := (finiteEtaleBaseChange π).obj W
  let g' := geometricTwist ξ b s base g
  let D := fiberOperator ξ b s base A (pullbackLift b π overBase W) (pullbackLift_sq b π overBase W)
  let u := finiteEtaleBaseChangeFiberEquiv π ξ W
  let F := arithmeticElement ξ b s base π overBase
  let j := finiteEtaleBaseChangeFundamentalGroupMap π ξ
  change F.hom.app W ((j g).hom.app W (u p)) = (j g').hom.app W (F.hom.app W (u p))
  calc
    _ = F.hom.app W (u (g.hom.app A p)) := congrArg (F.hom.app W) (projection_on_fiber ξ π g W p).symm
    _ = u (D (g.hom.app A p)) := (pullbackOperator ξ b s base π overBase W _).symm
    _ = u (g'.hom.app A (D p)) := congrArg u (fiberOperator_conjugation ξ b s base g A _ _ p)
    _ = (j g').hom.app W (u (D p)) := projection_on_fiber ξ π g' W _
    _ = _ := congrArg ((j g').hom.app W) (pullbackOperator ξ b s base π overBase W p)

end Arithmetic
end Ree.MarkedWeil
