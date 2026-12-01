/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import Ladic.QuadraticKummerTorsor
public import Ladic.QuadraticKummerCoverDeck
public import Suzuki.FiniteSigmaSpec
public import Mathlib.AlgebraicGeometry.Pullbacks

@[expose] public section

/-! The canonical map from two copies of the Kummer cover to its self fiber product is an isomorphism. Both projections are checked. -/

namespace Ladic

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry
open scoped TensorProduct

universe u

variable {A : Type u} [CommRing A] [Nontrivial A] [CharP A 3]

noncomputable def quadraticKummerCoverTorsorMap (f : Aˣ) :
    (∐ fun _ : ℤˣ => quadraticKummerCover f) ⟶ pullback (quadraticKummerCoverMap f) (quadraticKummerCoverMap f) :=
  Sigma.desc fun d => pullback.lift (𝟙 _) (quadraticKummerCoverTranslation f d)
    (by rw [Category.id_comp, quadraticKummerCoverTranslation_over])

omit [Nontrivial A] [CharP A 3] in
theorem quadraticKummerCoverTorsorMap_ι_fst (f : Aˣ) (d : ℤˣ) :
    Sigma.ι (fun _ : ℤˣ => quadraticKummerCover f) d ≫ quadraticKummerCoverTorsorMap f ≫
      pullback.fst _ _ = 𝟙 _ := by
  simp only [quadraticKummerCoverTorsorMap, Sigma.ι_desc_assoc, pullback.lift_fst]

omit [Nontrivial A] [CharP A 3] in
theorem quadraticKummerCoverTorsorMap_ι_snd (f : Aˣ) (d : ℤˣ) :
    Sigma.ι (fun _ : ℤˣ => quadraticKummerCover f) d ≫ quadraticKummerCoverTorsorMap f ≫
      pullback.snd _ _ = quadraticKummerCoverTranslation f d := by
  simp only [quadraticKummerCoverTorsorMap, Sigma.ι_desc_assoc, pullback.lift_snd]

noncomputable def quadraticKummerCoverTorsorIso (f : Aˣ) :
    (∐ fun _ : ℤˣ => quadraticKummerCover f) ≅ pullback (quadraticKummerCoverMap f) (quadraticKummerCoverMap f) :=
  Suzuki.constantSigmaSpecIso (QuadraticKummerAlgebra (f : A)) (ℤˣ) ≪≫
    Scheme.Spec.mapIso (quadraticKummerTorsorEquiv f).toRingEquiv.toCommRingCatIso.op ≪≫
      (pullbackSpecIso A (QuadraticKummerAlgebra (f : A)) (QuadraticKummerAlgebra (f : A))).symm

theorem quadraticKummerCoverTorsorIso_ι_fst (f : Aˣ) (d : ℤˣ) :
    Sigma.ι (fun _ : ℤˣ => quadraticKummerCover f) d ≫ (quadraticKummerCoverTorsorIso f).hom ≫
      pullback.fst _ _ = 𝟙 _ := by
  change Sigma.ι _ d ≫ ((Suzuki.constantSigmaSpecIso (QuadraticKummerAlgebra (f : A)) (ℤˣ)).hom ≫
    Spec.map (CommRingCat.ofHom (quadraticKummerTorsorEquiv f).toRingHom) ≫
      (pullbackSpecIso A (QuadraticKummerAlgebra (f : A)) (QuadraticKummerAlgebra (f : A))).inv) ≫ pullback.fst _ _ = 𝟙 _
  rw [Suzuki.constantSigmaSpecIso_hom]
  simp only [Category.assoc, pullbackSpecIso_inv_fst]
  rw [← Category.assoc, ι_sigmaSpec, ← Spec.map_comp, ← Spec.map_comp, ← Spec.map_id]
  congr 1
  apply CommRingCat.hom_ext
  apply RingHom.ext
  intro x
  change quadraticKummerTorsorEquiv f (x ⊗ₜ[A] 1) d = x
  rw [quadraticKummerTorsorEquiv_tmul, map_one, mul_one]

theorem quadraticKummerCoverTorsorIso_ι_snd (f : Aˣ) (d : ℤˣ) :
    Sigma.ι (fun _ : ℤˣ => quadraticKummerCover f) d ≫ (quadraticKummerCoverTorsorIso f).hom ≫
      pullback.snd _ _ = quadraticKummerCoverTranslation f d := by
  change Sigma.ι _ d ≫ ((Suzuki.constantSigmaSpecIso (QuadraticKummerAlgebra (f : A)) (ℤˣ)).hom ≫
    Spec.map (CommRingCat.ofHom (quadraticKummerTorsorEquiv f).toRingHom) ≫
      (pullbackSpecIso A (QuadraticKummerAlgebra (f : A)) (QuadraticKummerAlgebra (f : A))).inv) ≫ pullback.snd _ _ =
    Spec.map (CommRingCat.ofHom (quadraticKummerDeckAction (f : A) d).toRingHom)
  rw [Suzuki.constantSigmaSpecIso_hom]
  simp only [Category.assoc, pullbackSpecIso_inv_snd]
  rw [← Category.assoc, ι_sigmaSpec, ← Spec.map_comp, ← Spec.map_comp]
  congr 1
  apply CommRingCat.hom_ext
  apply RingHom.ext
  intro x
  change quadraticKummerTorsorEquiv f (1 ⊗ₜ[A] x) d = quadraticKummerDeckAction (f : A) d x
  rw [quadraticKummerTorsorEquiv_tmul, one_mul]

theorem quadraticKummerCoverTorsorIso_hom (f : Aˣ) : (quadraticKummerCoverTorsorIso f).hom = quadraticKummerCoverTorsorMap f := by
  apply Sigma.hom_ext
  intro d
  apply pullback.hom_ext
  · simp only [Category.assoc, quadraticKummerCoverTorsorIso_ι_fst, quadraticKummerCoverTorsorMap_ι_fst]
  · simp only [Category.assoc, quadraticKummerCoverTorsorIso_ι_snd, quadraticKummerCoverTorsorMap_ι_snd]

instance quadraticKummerCoverTorsorMap_isIso (f : Aˣ) : IsIso (quadraticKummerCoverTorsorMap f) := by
  rw [← quadraticKummerCoverTorsorIso_hom]
  infer_instance

theorem quadraticKummerCover_torsor (f : Aˣ) :
    Surjective (quadraticKummerCoverMap f) ∧ AlgebraicGeometry.Etale (quadraticKummerCoverMap f) ∧ IsIso (quadraticKummerCoverTorsorMap f) :=
  ⟨inferInstance, inferInstance, inferInstance⟩

end Ladic
