/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import Ladic.PadicConstantSystem

@[expose] public section
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry AlgebraicGeometry.Scheme
universe u
namespace Ladic
set_option backward.isDefEq.respectTransparency false
variable (X : Scheme.{u}) (p : ℕ) [Fact p.Prime]

noncomputable def padicLiftedConeSections (s : Cone (padicLiftedCoefficientSystem X p))
    (U : X.ProEtᵒᵖ) (n : ℕ) : s.pt.obj.obj U →+* C(U.unop.left, ZMod (p ^ n)) :=
  (continuousCoefficientLiftEquiv (T := U.unop.left) (K := ZMod (p ^ n))).toRingHom.comp
    ((s.π.app (Opposite.op n)).hom.app U).hom

theorem padicLiftedConeSections_compatible (s : Cone (padicLiftedCoefficientSystem X p))
    (U : X.ProEtᵒᵖ) (m n : ℕ) (h : m ≤ n) :
    (padicTransitionSections p m n h).comp (padicLiftedConeSections X p s U n) =
      padicLiftedConeSections X p s U m := by
  ext r x
  exact congrArg (fun z : s.pt ⟶ (padicLiftedCoefficientSystem X p).obj (Opposite.op m) =>
    ((show C(U.unop.left, ULift.{u + 1} (ZMod (p ^ m))) from z.hom.app U r) x).down)
    (s.w (homOfLE h).op)

noncomputable def padicLiftedCoefficientConeLift (s : Cone (padicLiftedCoefficientSystem X p)) :
    s.pt ⟶ coefficientRing X (ULift.{u + 1} ℤ_[p]) where
  hom := {
    app U := RingCat.ofHom (
      (continuousCoefficientLiftEquiv (T := U.unop.left) (K := ℤ_[p])).symm.toRingHom.comp
        (padicSectionLift p (padicLiftedConeSections X p s U)
          (padicLiftedConeSections_compatible X p s U)))
    naturality U V g := by
      ext r
      apply ContinuousMap.ext
      intro x
      apply ULift.ext
      apply PadicInt.ext_of_toZModPow.mp
      intro n
      change PadicInt.toZModPow n (padicSectionPointLift p _
        (padicLiftedConeSections_compatible X p s V) x (s.pt.obj.map g r)) =
        PadicInt.toZModPow n (padicSectionPointLift p _
          (padicLiftedConeSections_compatible X p s U) (g.unop.left x) r)
      rw [padicSectionPointLift_mod, padicSectionPointLift_mod]
      exact congrArg (fun z : s.pt.obj.obj U ⟶
        (coefficientRing X (ULift.{u + 1} (ZMod (p ^ n)))).obj.obj V =>
        ((show C(V.unop.left, ULift.{u + 1} (ZMod (p ^ n))) from z r) x).down)
        ((s.π.app (Opposite.op n)).hom.naturality g) }

noncomputable def padicLiftedCoefficientConeIsLimit :
    IsLimit (padicLiftedCoefficientCone X p) where
  lift := padicLiftedCoefficientConeLift X p
  fac s n := by
    ext U r
    apply ContinuousMap.ext
    intro x
    apply ULift.ext
    exact padicSectionPointLift_mod p (padicLiftedConeSections X p s U)
      (padicLiftedConeSections_compatible X p s U) x r n.unop
  uniq s m hm := by
    ext U r
    apply ContinuousMap.ext
    intro x
    apply ULift.ext
    apply PadicInt.ext_of_toZModPow.mp
    intro n
    change PadicInt.toZModPow n
      ((show C(U.unop.left, ULift.{u + 1} ℤ_[p]) from m.hom.app U r) x).down =
      PadicInt.toZModPow n (padicSectionPointLift p _
        (padicLiftedConeSections_compatible X p s U) x r)
    rw [padicSectionPointLift_mod]
    exact congrArg (fun z : s.pt ⟶ coefficientRing X (ULift.{u + 1} (ZMod (p ^ n))) =>
      ((show C(U.unop.left, ULift.{u + 1} (ZMod (p ^ n))) from z.hom.app U r) x).down)
      (hm (Opposite.op n))

/-- Integral continuous coefficients with projections to constant finite sheaves. -/
noncomputable def padicConstantCone : Cone (padicConstantSystem X p) :=
  (Cone.postcompose (padicConstantSystemIso X p).inv).obj (padicLiftedCoefficientCone X p)

/-- The integral coefficient ring sheaf is the inverse limit of constant finite
coefficient sheaves. This formalizes the integral Q_p case of Bhatt–Scholze,
Lemma 6.8.2(1), using Lemma 4.2.12. -/
noncomputable def padicConstantConeIsLimit : IsLimit (padicConstantCone X p) :=
  (IsLimit.postcomposeInvEquiv (padicConstantSystemIso X p)
    (padicLiftedCoefficientCone X p)).symm (padicLiftedCoefficientConeIsLimit X p)

theorem padicConstantCone_projection (n : ℕᵒᵖ) :
    (padicConstantCone X p).π.app n ≫ (padicConstantSystemIso X p).hom.app n =
      (padicLiftedCoefficientCone X p).π.app n := by
  change ((padicLiftedCoefficientCone X p).π.app n ≫
    (padicConstantSystemIso X p).inv.app n) ≫ (padicConstantSystemIso X p).hom.app n = _
  simp only [Category.assoc, Iso.inv_hom_id_app, Category.comp_id]

end Ladic
