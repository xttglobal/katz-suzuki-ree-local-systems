/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import Ladic.PrimeASTorsorAlgebra
public import Ladic.PrimeASCoverDeck
public import Suzuki.FiniteSigmaSpec
public import Mathlib.AlgebraicGeometry.Pullbacks

@[expose] public section

/-! The finite étale cyclic order-p torsor comparison of schemes. The canonical map
from p copies of the cover to its fiber product is an isomorphism, and its two
projections are the identity and the corresponding deck map.
-/

namespace Ladic

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry
open scoped TensorProduct

universe u

variable (p : ℕ) [Fact p.Prime] {A : Type u} [CommRing A] [Nontrivial A] [CharP A p]

noncomputable def primeASCoverTorsorMap (f : A) :
    (∐ fun _ : Multiplicative (ZMod p) => primeASCover p f) ⟶ pullback (primeASCoverMap p f) (primeASCoverMap p f) :=
  Sigma.desc fun d => pullback.lift (𝟙 _) (primeASCoverTranslation p f d)
    (by rw [Category.id_comp, primeASCoverTranslation_over])

theorem primeASCoverTorsorMap_ι_fst (f : A) (d : Multiplicative (ZMod p)) :
    Sigma.ι (fun _ : Multiplicative (ZMod p) => primeASCover p f) d ≫ primeASCoverTorsorMap p f ≫
      pullback.fst _ _ = 𝟙 _ := by
  simp only [primeASCoverTorsorMap, Sigma.ι_desc_assoc, pullback.lift_fst]

theorem primeASCoverTorsorMap_ι_snd (f : A) (d : Multiplicative (ZMod p)) :
    Sigma.ι (fun _ : Multiplicative (ZMod p) => primeASCover p f) d ≫ primeASCoverTorsorMap p f ≫
      pullback.snd _ _ = primeASCoverTranslation p f d := by
  simp only [primeASCoverTorsorMap, Sigma.ι_desc_assoc, pullback.lift_snd]

noncomputable def primeASCoverTorsorIso (f : A) :
    (∐ fun _ : Multiplicative (ZMod p) => primeASCover p f) ≅ pullback (primeASCoverMap p f) (primeASCoverMap p f) :=
  Suzuki.constantSigmaSpecIso (PrimeASAlgebra p f) (Multiplicative (ZMod p)) ≪≫
    Scheme.Spec.mapIso (primeASCyclicTorsorEquiv p f).toRingEquiv.toCommRingCatIso.op ≪≫
      (pullbackSpecIso A (PrimeASAlgebra p f) (PrimeASAlgebra p f)).symm

theorem primeASCoverTorsorIso_ι_fst (f : A) (d : Multiplicative (ZMod p)) :
    Sigma.ι (fun _ : Multiplicative (ZMod p) => primeASCover p f) d ≫ (primeASCoverTorsorIso p f).hom ≫
      pullback.fst _ _ = 𝟙 _ := by
  change Sigma.ι _ d ≫ ((Suzuki.constantSigmaSpecIso (PrimeASAlgebra p f) (Multiplicative (ZMod p))).hom ≫
    Spec.map (CommRingCat.ofHom (primeASCyclicTorsorEquiv p f).toRingHom) ≫
      (pullbackSpecIso A (PrimeASAlgebra p f) (PrimeASAlgebra p f)).inv) ≫ pullback.fst _ _ = 𝟙 _
  rw [Suzuki.constantSigmaSpecIso_hom]
  simp only [Category.assoc, pullbackSpecIso_inv_fst]
  rw [← Category.assoc, ι_sigmaSpec, ← Spec.map_comp, ← Spec.map_comp, ← Spec.map_id]
  congr 1
  apply CommRingCat.hom_ext
  apply RingHom.ext
  intro x
  change primeASCyclicTorsorEquiv p f (x ⊗ₜ[A] 1) d = x
  rw [primeASCyclicTorsorEquiv_tmul, map_one, mul_one]

theorem primeASCoverTorsorIso_ι_snd (f : A) (d : Multiplicative (ZMod p)) :
    Sigma.ι (fun _ : Multiplicative (ZMod p) => primeASCover p f) d ≫ (primeASCoverTorsorIso p f).hom ≫
      pullback.snd _ _ = primeASCoverTranslation p f d := by
  change Sigma.ι _ d ≫ ((Suzuki.constantSigmaSpecIso (PrimeASAlgebra p f) (Multiplicative (ZMod p))).hom ≫
    Spec.map (CommRingCat.ofHom (primeASCyclicTorsorEquiv p f).toRingHom) ≫
      (pullbackSpecIso A (PrimeASAlgebra p f) (PrimeASAlgebra p f)).inv) ≫ pullback.snd _ _ =
    Spec.map (CommRingCat.ofHom (primeASDeckAction p f d).toRingHom)
  rw [Suzuki.constantSigmaSpecIso_hom]
  simp only [Category.assoc, pullbackSpecIso_inv_snd]
  rw [← Category.assoc, ι_sigmaSpec, ← Spec.map_comp, ← Spec.map_comp]
  congr 1
  apply CommRingCat.hom_ext
  apply RingHom.ext
  intro x
  change primeASCyclicTorsorEquiv p f (1 ⊗ₜ[A] x) d = primeASDeckAction p f d x
  rw [primeASCyclicTorsorEquiv_tmul, one_mul]

theorem primeASCoverTorsorIso_hom (f : A) : (primeASCoverTorsorIso p f).hom = primeASCoverTorsorMap p f := by
  apply Sigma.hom_ext
  intro d
  apply pullback.hom_ext
  · simp only [Category.assoc, primeASCoverTorsorIso_ι_fst, primeASCoverTorsorMap_ι_fst]
  · simp only [Category.assoc, primeASCoverTorsorIso_ι_snd, primeASCoverTorsorMap_ι_snd]

instance primeASCoverTorsorMap_isIso (f : A) : IsIso (primeASCoverTorsorMap p f) := by
  rw [← primeASCoverTorsorIso_hom]
  infer_instance

theorem primeASCover_torsor (f : A) :
    Surjective (primeASCoverMap p f) ∧ AlgebraicGeometry.Etale (primeASCoverMap p f) ∧ IsIso (primeASCoverTorsorMap p f) :=
  ⟨inferInstance, inferInstance, inferInstance⟩

end Ladic
