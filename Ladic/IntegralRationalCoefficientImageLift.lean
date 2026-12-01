/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Ladic.ContinuousRationalCoefficient
import Ladic.SheafImageSectionLift

/-! The original integral coefficient inclusion is injective on every
object. Locally integral rational sections therefore lift globally. -/
noncomputable section
namespace Ladic
open CategoryTheory AlgebraicGeometry AlgebraicGeometry.Scheme
universe u
set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true
variable (X : Scheme.{u}) (p : ℕ) [Fact p.Prime]

theorem integralRationalCoefficientMap_app_injective (V : X.ProEtᵒᵖ) :
    Function.Injective ((integralRationalCoefficientMap X p).hom.app V) := by
  intro x y h
  apply (ConcreteCategory.bijective_of_isIso
    ((ellAdicLiftCoefficientIso X p).hom.hom.app V)).injective
  apply ContinuousMap.ext
  intro z
  have hz := congrArg (fun k : C(V.unop.left, ULift.{u + 1} ℚ_[p]) => (k z).down) h
  apply ULift.ext
  exact PadicInt.ext hz

def integralRationalCoefficientSetMap :
    (sheafCompose (ProEt.topology X) (forget Ab.{u + 1})).obj
        ((sheafCompose (ProEt.topology X) AddCommGrpCat.uliftFunctor.{u + 1}).obj
          (X.ellAdicSheaf p)) ⟶
      (sheafCompose (ProEt.topology X) (forget Ab.{u + 1})).obj
        (continuousRationalCoefficient X p) :=
  (sheafCompose (ProEt.topology X) (forget Ab.{u + 1})).map
    (integralRationalCoefficientMap X p)

def integralRationalCoefficientImageIso :
    (sheafCompose (ProEt.topology X) (forget Ab.{u + 1})).obj
        ((sheafCompose (ProEt.topology X) AddCommGrpCat.uliftFunctor.{u + 1}).obj
          (X.ellAdicSheaf p)) ≅ Sheaf.image (integralRationalCoefficientSetMap X p) :=
  letI := sheafToImage_isIso_of_app_injective (integralRationalCoefficientSetMap X p)
    (integralRationalCoefficientMap_app_injective X p)
  asIso (Sheaf.toImage (integralRationalCoefficientSetMap X p))

theorem integralRationalCoefficientImageLift_map (V : X.ProEtᵒᵖ)
    (x : (Sheaf.image (integralRationalCoefficientSetMap X p)).obj.obj V) :
    (integralRationalCoefficientMap X p).hom.app V
        (sheafImageSectionLift (integralRationalCoefficientSetMap X p)
          (integralRationalCoefficientMap_app_injective X p) V x) = x.val :=
  sheafImageSectionLift_map (integralRationalCoefficientSetMap X p)
    (integralRationalCoefficientMap_app_injective X p) V x

end Ladic
