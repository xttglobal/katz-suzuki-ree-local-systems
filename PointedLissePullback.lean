/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import PointedLisseFunctoriality
import Ladic.CoefficientPullbackIdentity

/-! The one-arrow pullback law for the common pointed lisse realization,
including the canonical fiber transport for the identity scheme morphism. -/
noncomputable section
namespace Katz
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry Ladic
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 500000

private theorem transportedPoint_val {X : Scheme} {Ω : Type} [Field Ω]
    {x y : Spec (.of Ω) ⟶ X} (h : x = y) (Y : FiniteEtaleOver X)
    (p : (finiteEtaleGeometricFiber x).obj Y) :
    ((eqToIso (congrArg finiteEtaleGeometricFiber h)).hom.app Y p).val = p.val := by
  subst y
  rfl

private theorem transportedPoint_inv_val {X : Scheme} {Ω : Type} [Field Ω]
    {x y : Spec (.of Ω) ⟶ X} (h : x = y) (Y : FiniteEtaleOver X)
    (p : (finiteEtaleGeometricFiber y).obj Y) :
    ((eqToIso (congrArg finiteEtaleGeometricFiber h)).inv.app Y p).val = p.val := by
  subst y
  rfl

theorem pullbackWithPath_identity {X : Scheme} {Ω : Type} [Field Ω] [IsAlgClosed Ω]
    (x : Spec (.of Ω) ⟶ X) :
    pullbackWithPath (𝟙 X) x x (eqToIso (congrArg finiteEtaleGeometricFiber (Category.comp_id x))) =
      MonoidHom.id _ := by
  apply MonoidHom.ext
  intro σ
  apply Iso.ext
  apply NatTrans.ext
  funext Y
  apply ConcreteCategory.hom_ext
  intro p
  apply Subtype.ext
  let a := eqToIso (congrArg finiteEtaleGeometricFiber (Category.comp_id x))
  let py := a.inv.app Y p
  let b := (finiteEtaleBaseChangeFiberEquiv (𝟙 X) x Y).symm py
  change (a.hom.app Y ((finiteEtaleBaseChangeFundamentalGroupMap (𝟙 X) x σ).hom.app Y py)).val = _
  rw [transportedPoint_val (Category.comp_id x), finiteEtaleBaseChangeFundamentalGroupMap_apply]
  let f : (finiteEtaleBaseChange (𝟙 X)).obj Y ⟶ Y :=
    MorphismProperty.Over.homMk (pullback.fst Y.hom (𝟙 X)) (by change pullback.fst Y.hom (𝟙 X) ≫ Y.hom = pullback.snd Y.hom (𝟙 X); simpa using pullback.condition (f := Y.hom) (g := 𝟙 X))
  have hb : (finiteEtaleGeometricFiber x).map f b = p := by
    apply Subtype.ext
    change (pullback.lift py.val x py.property) ≫ pullback.fst Y.hom (𝟙 X) = p.val
    rw [pullback.lift_fst, transportedPoint_inv_val (Category.comp_id x)]
  have natural := ConcreteCategory.congr_hom (σ.hom.naturality f) b
  change (σ.hom.app Y ((finiteEtaleGeometricFiber x).map f b)) =
    (finiteEtaleGeometricFiber x).map f (σ.hom.app _ b) at natural
  rw [hb] at natural
  exact congrArg Subtype.val natural.symm

theorem pullbackWithPath_refl {X Y : Scheme} {Ω : Type} [Field Ω] [IsAlgClosed Ω]
    (f : X ⟶ Y) (x : Spec (.of Ω) ⟶ X) :
    pullbackWithPath f x (x ≫ f) (Iso.refl _) = finiteEtaleBaseChangeFundamentalGroupMap f x := by
  apply MonoidHom.ext
  intro σ
  apply Iso.ext
  simp [pullbackWithPath, Aut.autMulEquivOfIso]

open scoped Padic

/-- Geometric base change of the stalk through one morphism. An
isomorphism between the pulled-back sheaves is enough. -/
theorem PointedLisseFunctoriality.onePullback {ℓ : ℕ} [Fact ℓ.Prime]
    {E : Type} [NormedField E] [NormedAlgebra ℚ_[ℓ] E] [FiniteDimensional ℚ_[ℓ] E]
    (std : PointedLisseFunctoriality ℓ E) {R S Ω : Type}
    [CommRing R] [IsDomain R] [IsIntegrallyClosed R] [IsNoetherianRing R]
    [CommRing S] [IsDomain S] [IsIntegrallyClosed S] [IsNoetherianRing S]
    [Field Ω] [IsAlgClosed Ω] (f : Spec (.of R) ⟶ Spec (.of S)) (x : Spec (.of Ω) ⟶ Spec (.of R))
    (A : SheafOfModules (largeCoefficientRing (Spec (.of S)) E))
    (B : SheafOfModules (largeCoefficientRing (Spec (.of R)) E))
    (d : ℕ) (ellA : IsUnit (ℓ : S)) (ellB : IsUnit (ℓ : R))
    (lA : IsLisseOfRank A d) (lB : IsLisseOfRank B d) (iso : (largeCoefficientPullback E f).obj A ≅ B) :
    Nonempty (Representation.Equiv
      ((std.realization (x ≫ f) A d ellA lA).action.comp (finiteEtaleBaseChangeFundamentalGroupMap f x))
      (std.realization x B d ellB lB).action) := by
  let X := Spec (.of R)
  let i := eqToIso (congrArg finiteEtaleGeometricFiber (Category.comp_id x))
  have both : (largeCoefficientPullback E (𝟙 X ≫ f)).obj A ≅
      (largeCoefficientPullback E (𝟙 X ≫ 𝟙 X)).obj B := by
    simpa only [Category.id_comp] using iso ≪≫ ((largeCoefficientPullbackIdentityIso X E).app B).symm
  have h := std.twoPullbacks (𝟙 X) f (𝟙 X) (𝟙 X) x x x (x ≫ f) x
    i i (Iso.refl _) i A B d ellA ellB lA lB both
  dsimp only [i] at h
  rw [pullbackWithPath_identity, pullbackWithPath_refl, MonoidHom.comp_id,
    MonoidHom.comp_id] at h
  exact h

end Katz
