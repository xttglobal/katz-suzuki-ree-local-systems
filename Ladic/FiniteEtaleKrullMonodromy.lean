/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import Ladic.FiniteFieldSchemeKrullAction
public import Ladic.FiniteEtaleFiberFiniteness
public import Ladic.FiberFunctorMonodromyTopology

/-! Every finite-etale geometric fiber pulled back from a field has
continuous Krull orbit maps. The construction uses the scheme pullback
and its finite global-section algebra. -/
@[expose] public noncomputable section
namespace Ladic
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry Topology
universe u
variable {K Ω : Type u} [Field K] [Field Ω] [Algebra K Ω]
  {X : Scheme.{u}} (ξ : Spec (.of K) ⟶ X)
set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true

private theorem fiberAut_continuous_of_point_orbits
    {C : Type*} [Category C] (F : C ⥤ Type*) [∀ Y, Finite (F.obj Y)]
    {G : Type*} [TopologicalSpace G] (ρ : G → Aut F)
    (hρ : ∀ Y p, @Continuous G (F.obj Y) inferInstance ⊥
      (fun σ => (ρ σ).hom.app Y p)) :
    @Continuous G (Aut F) inferInstance (fiberFunctorAutomorphismTopology F) ρ := by
  letI componentTopology (Y : C) : TopologicalSpace (Aut (F.obj Y)) := ⊥
  letI componentDiscrete (Y : C) : DiscreteTopology (Aut (F.obj Y)) := ⟨rfl⟩
  letI pointTopology (Y : C) : TopologicalSpace (F.obj Y) := ⊥
  letI pointDiscrete (Y : C) : DiscreteTopology (F.obj Y) := ⟨rfl⟩
  letI : TopologicalSpace (Aut F) := fiberFunctorAutomorphismTopology F
  apply (fiberAutEmbedding_isInducing F).continuous_iff.mpr
  apply continuous_pi
  intro Y
  letI : TopologicalSpace (F.obj Y ≅ F.obj Y) := ⊥
  letI : DiscreteTopology (F.obj Y ≅ F.obj Y) := ⟨rfl⟩
  letI : TopologicalSpace (F.obj Y) := ⊥
  letI : DiscreteTopology (F.obj Y) := ⟨rfl⟩
  change Continuous (fun σ => (ρ σ).app Y)
  rw [continuous_discrete_rng]
  intro α
  have he : {σ : G | (ρ σ).app Y = α} =
      ⋂ p, {σ : G | (ρ σ).hom.app Y p = α.hom p} := by
    ext σ
    constructor
    · intro h
      exact Set.mem_iInter.mpr (fun p => congrArg (fun β : F.obj Y ≅ F.obj Y => β.hom p) h)
    · intro h
      apply Iso.ext
      apply ConcreteCategory.hom_ext
      intro p
      exact Set.mem_iInter.mp h p
  change IsOpen {σ : G | (ρ σ).app Y = α}
  rw [he]
  apply isOpen_iInter_of_finite
  intro p
  exact (isOpen_discrete {α.hom p}).preimage (hρ Y p)

def finiteEtaleFieldFiberPointEquiv (Y : FiniteEtaleOver X) :
    (finiteEtaleGeometricFiber
      (Spec.map (CommRingCat.ofHom (algebraMap K Ω)) ≫ ξ)).obj Y ≃
      FiniteFieldSchemePoints (Ω := Ω) (pullback.snd Y.hom ξ) where
  toFun p := ⟨pullback.lift p.val (Spec.map (CommRingCat.ofHom (algebraMap K Ω))) p.property,
    by simp⟩
  invFun p := ⟨p.val ≫ pullback.fst Y.hom ξ, by
    rw [Category.assoc, pullback.condition, ← Category.assoc, p.property]⟩
  left_inv p := by
    apply Subtype.ext
    simp
  right_inv p := by
    apply Subtype.ext
    apply pullback.hom_ext
    · simp
    · simp [p.property]

def finiteEtaleFieldKrullPointAction (Y : FiniteEtaleOver X) (σ : Ω ≃ₐ[K] Ω)
    (p : (finiteEtaleGeometricFiber
      (Spec.map (CommRingCat.ofHom (algebraMap K Ω)) ≫ ξ)).obj Y) :
    (finiteEtaleGeometricFiber
      (Spec.map (CommRingCat.ofHom (algebraMap K Ω)) ≫ ξ)).obj Y := by
  letI : IsFinite Y.hom := Y.prop.1
  letI : IsAffine (pullback Y.hom ξ) := isAffine_of_isAffineHom (pullback.snd Y.hom ξ)
  exact (finiteEtaleFieldFiberPointEquiv ξ Y).symm
    (finiteFieldSchemeKrullPointAction (pullback.snd Y.hom ξ) σ
      (finiteEtaleFieldFiberPointEquiv ξ Y p))

theorem finiteEtaleFieldKrullPointAction_val (Y : FiniteEtaleOver X) (σ : Ω ≃ₐ[K] Ω)
    (p : (finiteEtaleGeometricFiber
      (Spec.map (CommRingCat.ofHom (algebraMap K Ω)) ≫ ξ)).obj Y) :
    (finiteEtaleFieldKrullPointAction ξ Y σ p).val =
      Spec.map (CommRingCat.ofHom σ.toRingHom) ≫ p.val := by
  letI : IsFinite Y.hom := Y.prop.1
  letI : IsAffine (pullback Y.hom ξ) := isAffine_of_isAffineHom (pullback.snd Y.hom ξ)
  change (finiteFieldSchemeKrullPointAction (pullback.snd Y.hom ξ) σ
      (finiteEtaleFieldFiberPointEquiv ξ Y p)).val ≫ pullback.fst Y.hom ξ = _
  rw [finiteFieldSchemeKrullPointAction_val, Category.assoc]
  simp [finiteEtaleFieldFiberPointEquiv]

theorem finiteEtaleFieldKrullPointAction_continuous [Algebra.IsIntegral K Ω]
    (Y : FiniteEtaleOver X)
    (p : (finiteEtaleGeometricFiber
      (Spec.map (CommRingCat.ofHom (algebraMap K Ω)) ≫ ξ)).obj Y) :
    @Continuous (Ω ≃ₐ[K] Ω)
      ((finiteEtaleGeometricFiber
        (Spec.map (CommRingCat.ofHom (algebraMap K Ω)) ≫ ξ)).obj Y)
      inferInstance ⊥ (fun σ => finiteEtaleFieldKrullPointAction ξ Y σ p) := by
  letI : IsFinite Y.hom := Y.prop.1
  letI : IsAffine (pullback Y.hom ξ) := isAffine_of_isAffineHom (pullback.snd Y.hom ξ)
  letI : TopologicalSpace (FiniteFieldSchemePoints (Ω := Ω) (pullback.snd Y.hom ξ)) := ⊥
  letI : DiscreteTopology (FiniteFieldSchemePoints (Ω := Ω) (pullback.snd Y.hom ξ)) := ⟨rfl⟩
  letI : TopologicalSpace ((finiteEtaleGeometricFiber
    (Spec.map (CommRingCat.ofHom (algebraMap K Ω)) ≫ ξ)).obj Y) := ⊥
  exact continuous_of_discreteTopology.comp
    (finiteFieldSchemeKrullPointAction_continuous (pullback.snd Y.hom ξ)
      (finiteEtaleFieldFiberPointEquiv ξ Y p))

theorem finiteEtaleKrullFiberAutomorphism_continuous [IsAlgClosed Ω]
    [Algebra.IsIntegral K Ω]
    (ρ : (Ω ≃ₐ[K] Ω) → FiniteEtaleFundamentalGroup
      (Spec.map (CommRingCat.ofHom (algebraMap K Ω)) ≫ ξ))
    (hρ : ∀ σ Y p, ((ρ σ).hom.app Y p).val =
      Spec.map (CommRingCat.ofHom σ.toRingHom) ≫ p.val) :
    @Continuous (Ω ≃ₐ[K] Ω)
      (FiniteEtaleFundamentalGroup
        (Spec.map (CommRingCat.ofHom (algebraMap K Ω)) ≫ ξ)) inferInstance
      (fiberFunctorAutomorphismTopology (finiteEtaleGeometricFiber
        (Spec.map (CommRingCat.ofHom (algebraMap K Ω)) ≫ ξ))) ρ := by
  apply fiberAut_continuous_of_point_orbits
  intro Y p
  have he : (fun σ => (ρ σ).hom.app Y p) =
      (fun σ => finiteEtaleFieldKrullPointAction ξ Y σ p) := by
    funext σ
    apply Subtype.ext
    exact (hρ σ Y p).trans (finiteEtaleFieldKrullPointAction_val ξ Y σ p).symm
  rw [he]
  exact finiteEtaleFieldKrullPointAction_continuous ξ Y p

theorem finiteEtaleKrullFiberAutomorphism_continuous_at_factorization [IsAlgClosed Ω]
    [Algebra.IsIntegral K Ω] (ξ' : Spec (.of Ω) ⟶ X)
    (hξ : Spec.map (CommRingCat.ofHom (algebraMap K Ω)) ≫ ξ = ξ')
    (ρ : (Ω ≃ₐ[K] Ω) → FiniteEtaleFundamentalGroup ξ')
    (hρ : ∀ σ Y p, ((ρ σ).hom.app Y p).val =
      Spec.map (CommRingCat.ofHom σ.toRingHom) ≫ p.val) :
    @Continuous (Ω ≃ₐ[K] Ω) (FiniteEtaleFundamentalGroup ξ') inferInstance
      (fiberFunctorAutomorphismTopology (finiteEtaleGeometricFiber ξ')) ρ := by
  subst ξ'
  exact finiteEtaleKrullFiberAutomorphism_continuous ξ ρ hρ

end Ladic
