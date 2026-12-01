/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import Mathlib.AlgebraicGeometry.Limits

@[expose] public section

/-! The finite constant-family spectrum comparison with an index type
in the smallest universe and coefficient rings in any universe.
-/

namespace Suzuki

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry

universe u

variable (A : Type u) [CommRing A] (I : Type) [Finite I]

noncomputable def constantSigmaSpecIso :
    (∐ fun _ : I => Spec (CommRingCat.of A)) ≅ Spec (CommRingCat.of (I → A)) := by
  let e₀ : (∐ fun _ : ULift.{u} I => Spec (CommRingCat.of A)) ≅
      Spec (CommRingCat.of (ULift.{u} I → A)) :=
    asIso (sigmaSpec (fun _ : ULift.{u} I => CommRingCat.of A))
  let e₁ : Spec (CommRingCat.of (ULift.{u} I → A)) ≅ Spec (CommRingCat.of (I → A)) :=
    Scheme.Spec.mapIso (RingEquiv.piCongrLeft' (fun _ : I => A)
      (Equiv.ulift.symm : I ≃ ULift.{u} I)).toCommRingCatIso.op
  exact (Sigma.reindex (Equiv.ulift : ULift.{u} I ≃ I) (fun _ : I => Spec (CommRingCat.of A))).symm ≪≫ e₀ ≪≫ e₁

theorem constantSigmaSpecIso_ι (i : I) :
    Sigma.ι (fun _ : I => Spec (CommRingCat.of A)) i ≫ (constantSigmaSpecIso A I).hom =
      Spec.map (CommRingCat.ofHom (Pi.evalRingHom (fun _ : I => A) i)) := by
  change Sigma.ι _ i ≫ ((Sigma.reindex (Equiv.ulift : ULift.{u} I ≃ I)
    (fun _ : I => Spec (CommRingCat.of A))).inv ≫
      sigmaSpec (fun _ : ULift.{u} I => CommRingCat.of A) ≫
      Spec.map (CommRingCat.ofHom (RingEquiv.piCongrLeft' (fun _ : I => A)
        (Equiv.ulift.symm : I ≃ ULift.{u} I)).toRingHom)) = _
  rw [← Category.assoc, show Sigma.ι (fun _ : I => Spec (CommRingCat.of A)) i ≫
      (Sigma.reindex (Equiv.ulift : ULift.{u} I ≃ I) (fun _ : I => Spec (CommRingCat.of A))).inv =
      Sigma.ι (fun _ : ULift.{u} I => Spec (CommRingCat.of A)) (ULift.up i) from
        Sigma.ι_reindex_inv (Equiv.ulift : ULift.{u} I ≃ I)
          (fun _ : I => Spec (CommRingCat.of A)) (ULift.up i)]
  dsimp only [Function.comp_def]
  rw [← Category.assoc, ι_sigmaSpec, ← Spec.map_comp]
  congr 1

theorem constantSigmaSpecIso_hom :
    (constantSigmaSpecIso A I).hom = sigmaSpec (fun _ : I => CommRingCat.of A) := by
  apply Sigma.hom_ext
  intro i
  rw [constantSigmaSpecIso_ι, ι_sigmaSpec]

instance constantSigmaSpec_isIso : IsIso (sigmaSpec (fun _ : I => CommRingCat.of A)) := by
  rw [← constantSigmaSpecIso_hom]
  infer_instance

end Suzuki
