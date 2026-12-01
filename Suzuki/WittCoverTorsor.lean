/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Suzuki.WittTorsorAlgebra
import Suzuki.WittCoverDeck
import Suzuki.FiniteSigmaSpec
import Mathlib.AlgebraicGeometry.Pullbacks

/-! The finite étale C₄ torsor comparison of schemes. The canonical map
from four copies of the cover to its fiber product is an isomorphism, and
its two projections are the identity and the corresponding deck map.
-/

namespace Suzuki

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry
open scoped TensorProduct

universe u

variable {A : Type u} [CommRing A] [Nontrivial A] [CharP A 2]

noncomputable def wittCoverTorsorMap (f : W₂ A) :
    (∐ fun _ : Multiplicative (ZMod 4) => wittCover f) ⟶ pullback (wittCoverMap f) (wittCoverMap f) :=
  Sigma.desc fun d => pullback.lift (𝟙 _) (wittCoverTranslation f d)
    (by rw [Category.id_comp, wittCoverTranslation_over])

theorem wittCoverTorsorMap_ι_fst (f : W₂ A) (d : Multiplicative (ZMod 4)) :
    Sigma.ι (fun _ : Multiplicative (ZMod 4) => wittCover f) d ≫ wittCoverTorsorMap f ≫
      pullback.fst _ _ = 𝟙 _ := by
  simp only [wittCoverTorsorMap, Sigma.ι_desc_assoc, pullback.lift_fst]

theorem wittCoverTorsorMap_ι_snd (f : W₂ A) (d : Multiplicative (ZMod 4)) :
    Sigma.ι (fun _ : Multiplicative (ZMod 4) => wittCover f) d ≫ wittCoverTorsorMap f ≫
      pullback.snd _ _ = wittCoverTranslation f d := by
  simp only [wittCoverTorsorMap, Sigma.ι_desc_assoc, pullback.lift_snd]

noncomputable def wittCoverTorsorIso (f : W₂ A) :
    (∐ fun _ : Multiplicative (ZMod 4) => wittCover f) ≅ pullback (wittCoverMap f) (wittCoverMap f) :=
  constantSigmaSpecIso (WittAlgebra f) (Multiplicative (ZMod 4)) ≪≫
    Scheme.Spec.mapIso (wittCyclicTorsorEquiv f).toRingEquiv.toCommRingCatIso.op ≪≫
      (pullbackSpecIso A (WittAlgebra f) (WittAlgebra f)).symm

theorem wittCoverTorsorIso_ι_fst (f : W₂ A) (d : Multiplicative (ZMod 4)) :
    Sigma.ι (fun _ : Multiplicative (ZMod 4) => wittCover f) d ≫ (wittCoverTorsorIso f).hom ≫
      pullback.fst _ _ = 𝟙 _ := by
  change Sigma.ι _ d ≫ ((constantSigmaSpecIso (WittAlgebra f) (Multiplicative (ZMod 4))).hom ≫
    Spec.map (CommRingCat.ofHom (wittCyclicTorsorEquiv f).toRingHom) ≫
      (pullbackSpecIso A (WittAlgebra f) (WittAlgebra f)).inv) ≫ pullback.fst _ _ = 𝟙 _
  rw [constantSigmaSpecIso_hom]
  simp only [Category.assoc, pullbackSpecIso_inv_fst]
  rw [← Category.assoc, ι_sigmaSpec, ← Spec.map_comp, ← Spec.map_comp, ← Spec.map_id]
  congr 1
  apply CommRingCat.hom_ext
  apply RingHom.ext
  intro x
  change wittCyclicTorsorEquiv f (x ⊗ₜ[A] 1) d = x
  rw [wittCyclicTorsorEquiv_tmul, map_one, mul_one]

theorem wittCoverTorsorIso_ι_snd (f : W₂ A) (d : Multiplicative (ZMod 4)) :
    Sigma.ι (fun _ : Multiplicative (ZMod 4) => wittCover f) d ≫ (wittCoverTorsorIso f).hom ≫
      pullback.snd _ _ = wittCoverTranslation f d := by
  change Sigma.ι _ d ≫ ((constantSigmaSpecIso (WittAlgebra f) (Multiplicative (ZMod 4))).hom ≫
    Spec.map (CommRingCat.ofHom (wittCyclicTorsorEquiv f).toRingHom) ≫
      (pullbackSpecIso A (WittAlgebra f) (WittAlgebra f)).inv) ≫ pullback.snd _ _ =
    Spec.map (CommRingCat.ofHom (wittCyclicAction f d).toRingHom)
  rw [constantSigmaSpecIso_hom]
  simp only [Category.assoc, pullbackSpecIso_inv_snd]
  rw [← Category.assoc, ι_sigmaSpec, ← Spec.map_comp, ← Spec.map_comp]
  congr 1
  apply CommRingCat.hom_ext
  apply RingHom.ext
  intro x
  change wittCyclicTorsorEquiv f (1 ⊗ₜ[A] x) d = wittCyclicAction f d x
  rw [wittCyclicTorsorEquiv_tmul, one_mul]

theorem wittCoverTorsorIso_hom (f : W₂ A) : (wittCoverTorsorIso f).hom = wittCoverTorsorMap f := by
  apply Sigma.hom_ext
  intro d
  apply pullback.hom_ext
  · simp only [Category.assoc, wittCoverTorsorIso_ι_fst, wittCoverTorsorMap_ι_fst]
  · simp only [Category.assoc, wittCoverTorsorIso_ι_snd, wittCoverTorsorMap_ι_snd]

instance wittCoverTorsorMap_isIso (f : W₂ A) : IsIso (wittCoverTorsorMap f) := by
  rw [← wittCoverTorsorIso_hom]
  infer_instance

theorem wittCover_torsor (f : W₂ A) :
    Surjective (wittCoverMap f) ∧ AlgebraicGeometry.Etale (wittCoverMap f) ∧ IsIso (wittCoverTorsorMap f) :=
  ⟨inferInstance, inferInstance, inferInstance⟩

end Suzuki
