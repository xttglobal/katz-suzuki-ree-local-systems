/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import Ladic.CoefficientCharacter
public import Ladic.TorsorSplitting

@[expose] public section

open CategoryTheory Limits AlgebraicGeometry AlgebraicGeometry.Scheme
universe u v w
set_option backward.isDefEq.respectTransparency false
namespace Ladic
variable {X : Scheme.{u}} {U V : X.ProEt} {G : Type w} [Group G] [Finite G]
  {K : Type u} [TopologicalSpace K]
  (a : G →* Aut U) [IsIso (proetaleDeckMap a)] (f : V ⟶ U)

noncomputable def localDeckTopCofanIsColimit :
    IsColimit (Cofan.mk (U ⨯ V).left.toTopCat
      (fun g : G => Scheme.forgetToTop.map (localDeckGraph a f g).left)) :=
  (Cofan.isColimitMapCoconeEquiv Scheme.forgetToTop _ _)
    (isColimitOfPreserves Scheme.forgetToTop (localDeckCofanIsColimit a f))

noncomputable def localCoefficientGlue (s : G → C(V.left, K)) : C((U ⨯ V).left, K) :=
  (Cofan.IsColimit.desc (localDeckTopCofanIsColimit a f) (fun g => TopCat.ofHom (s g))).hom

@[simp]
theorem localCoefficientGlue_comp (s : G → C(V.left, K)) (g : G) :
    (localCoefficientGlue a f s).comp (localDeckGraph a f g).left.base.hom = s g := by
  have h := Cofan.IsColimit.fac (localDeckTopCofanIsColimit a f)
    (fun g => TopCat.ofHom (s g)) g
  exact congrArg TopCat.Hom.hom h

theorem localCoefficient_ext {s t : C((U ⨯ V).left, K)}
    (h : ∀ g, s.comp (localDeckGraph a f g).left.base.hom =
      t.comp (localDeckGraph a f g).left.base.hom) : s = t := by
  have he : TopCat.ofHom s = TopCat.ofHom t :=
    (localDeckTopCofanIsColimit a f).hom_ext (fun ⟨g⟩ => congrArg TopCat.ofHom (h g))
  exact congrArg TopCat.Hom.hom he

noncomputable def localCoefficientEquiv :
    C((U ⨯ V).left, K) ≃ (G → C(V.left, K)) where
  toFun s g := s.comp (localDeckGraph a f g).left.base.hom
  invFun := localCoefficientGlue a f
  left_inv _ := localCoefficient_ext a f (fun g => localCoefficientGlue_comp a f _ g)
  right_inv s := funext (localCoefficientGlue_comp a f s)

end Ladic
