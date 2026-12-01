/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import Ladic.KummerRootTransitions

/-! Compatibility of the constant-root presheaf maps with the power
transitions, verified through their monomorphic inclusions. -/

@[expose] public noncomputable section
open CategoryTheory CategoryTheory.Limits Opposite
universe u v w
namespace Ladic
attribute [local irreducible] ringRootsOfUnitySheaf ringRootsOfUnitySectionsIso
  constantRootPresheafMap ringRootsOfUnityTransition

variable {C : Type u} [Category.{v} C] {J : GrothendieckTopology C}
  (R : Sheaf J CommRingCat.{w}) (K : Type w) [Field K]
  (c : (Functor.const Cᵒᵖ).obj (CommRingCat.of K) ⟶ R.obj)

/-- The canonical constant-root insertion commutes with Kummer power maps. -/
theorem constantRootPresheafMap_transition (ℓ r : ℕ) :
    (Functor.const Cᵒᵖ).map
      (AddCommGrpCat.ofHom (rootPowerTransition K ℓ r).toAdditive) ≫
        constantRootPresheafMap K R (ℓ ^ r) c =
      constantRootPresheafMap K R (ℓ ^ (r + 1)) c ≫
        (ringRootsOfUnityTransition R ℓ r).hom :=
  rootConstantSquare_of_inclusion R.obj
    (ringRootsOfUnitySheaf R (ℓ ^ (r + 1))).obj (ringRootsOfUnitySheaf R (ℓ ^ r)).obj
    (ringUnitsSheaf R).obj K (ℓ ^ (r + 1)) (ℓ ^ r) ℓ (fun U => (c.app U).hom)
    (rootPowerTransition K ℓ r).toAdditive (fun _ => rfl)
    (constantRootPresheafMap K R (ℓ ^ (r + 1)) c) (constantRootPresheafMap K R (ℓ ^ r) c)
    (ringRootsOfUnityInclusion R (ℓ ^ (r + 1))).hom (ringRootsOfUnityInclusion R (ℓ ^ r)).hom
    (fun U => rootSections_inclusion_injective (R.obj.obj U) (ℓ ^ r)
      ((ringRootsOfUnitySheaf R (ℓ ^ r)).obj.obj U) (ringRootsOfUnitySectionsIso R (ℓ ^ r) U)
      ((ringRootsOfUnityInclusion R (ℓ ^ r)).hom.app U)
      (ringRootsOfUnitySectionsIso_hom_val R (ℓ ^ r) U))
    (ringRootsOfUnityTransition R ℓ r).hom (ringUnitsPower R ℓ).hom
    (congrArg (fun f : ringRootsOfUnitySheaf R (ℓ ^ (r + 1)) ⟶ ringUnitsSheaf R => f.hom)
      (ringRootsOfUnityTransition_inclusion R ℓ r))
    (fun U => Iso.refl (AddCommGrpCat.of (Additive ((R.obj.obj U)ˣ))))
    (constantRootPresheafMap_inclusion_app R K c (ℓ ^ (r + 1)))
    (constantRootPresheafMap_inclusion_app R K c (ℓ ^ r)) (fun _ _ => rfl)

end Ladic
