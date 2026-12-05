/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Full.SuzukiChartImage.ASIntegralClosure
import Suzuki.WittAlgebraBaseChange

/-! # Integral closedness of `S ⊗ D → R ⊗ D` for a Witt algebra `D`

For a `k`-algebra map `incl : S → R` with integrally closed image and a
length-two Artin–Schreier–Witt algebra `D = WittAlgebra φ` over `k`, the map
`incl ⊗ id : S ⊗[k] D → R ⊗[k] D` is injective with integrally closed image.
Both sides are identified with Witt algebras by `wittBaseChangeEquiv`. -/
noncomputable section
namespace Suzuki.ChartImage
open Polynomial Suzuki
open scoped TensorProduct
set_option autoImplicit false
set_option linter.unusedSectionVars false

section MapTo
variable {S R : Type*} [CommRing S] [CommRing R] [Nontrivial S] [Nontrivial R] [CharP R 2]

/-- The Witt algebra map over `ι` with a prescribed target phase. -/
def wittMapTo (ι : S →+* R) (f : W₂ S) (g : W₂ R) (h0 : ι (f.coeff 0) = g.coeff 0)
    (h1 : ι (f.coeff 1) = g.coeff 1) : WittAlgebra f →+* WittAlgebra g :=
  asMap (asMap ι (f.coeff 0) (g.coeff 0) h0) (wittSecondParameter f) (wittSecondParameter g) (by
    simp only [wittSecondParameter, map_sub, map_pow, AdjoinRoot.algebraMap_eq, asMap_of,
      asMap_generator, h1])

theorem wittMapTo_integrallyClosed (ι : S →+* R) (f : W₂ S) (g : W₂ R) (h0 : ι (f.coeff 0) = g.coeff 0)
    (h1 : ι (f.coeff 1) = g.coeff 1) (hι : IntegrallyClosedImage ι) :
    IntegrallyClosedImage (wittMapTo ι f g h0 h1) := by
  haveI : CharP (ASAlgebra (g.coeff 0)) 2 := asAlgebra_charP _
  exact asMap_integrallyClosed _ _ _ _ (asMap_integrallyClosed _ _ _ _ hι)

theorem wittMapTo_of_of (ι : S →+* R) (f : W₂ S) (g : W₂ R) (h0 : ι (f.coeff 0) = g.coeff 0)
    (h1 : ι (f.coeff 1) = g.coeff 1) (s : S) :
    wittMapTo ι f g h0 h1 (AdjoinRoot.of _ (AdjoinRoot.of _ s)) =
      AdjoinRoot.of _ (AdjoinRoot.of _ (ι s)) := by
  simp only [wittMapTo, asMap_of]

theorem wittMapTo_generatorZero (ι : S →+* R) (f : W₂ S) (g : W₂ R) (h0 : ι (f.coeff 0) = g.coeff 0)
    (h1 : ι (f.coeff 1) = g.coeff 1) :
    wittMapTo ι f g h0 h1 (wittGeneratorZero f) = wittGeneratorZero g := by
  change wittMapTo ι f g h0 h1 (AdjoinRoot.of _ (asGenerator (f.coeff 0))) =
    AdjoinRoot.of _ (asGenerator (g.coeff 0))
  unfold wittMapTo
  rw [asMap_of, asMap_generator]

theorem wittMapTo_generatorOne (ι : S →+* R) (f : W₂ S) (g : W₂ R) (h0 : ι (f.coeff 0) = g.coeff 0)
    (h1 : ι (f.coeff 1) = g.coeff 1) :
    wittMapTo ι f g h0 h1 (wittGeneratorOne f) = wittGeneratorOne g := by
  simp only [wittMapTo, wittGeneratorOne, asMap_generator]

end MapTo

/-- Integral closedness of the image is invariant under composing with ring
isomorphisms on both sides. -/
theorem IntegrallyClosedImage.of_conj {S S' R R' : Type*} [CommRing S] [CommRing S'] [CommRing R]
    [CommRing R'] (F : S →+* R) (H : S' →+* R') (e₁ : S ≃+* S') (e₂ : R ≃+* R')
    (sq : ∀ x, e₂ (F x) = H (e₁ x)) (hH : IntegrallyClosedImage H) : IntegrallyClosedImage F := by
  refine ⟨fun x y hxy => ?_, fun r hr => ?_⟩
  · apply e₁.injective
    apply hH.1
    rw [← sq, ← sq, hxy]
  · have h1 : (e₂.toRingHom.comp F).IsIntegralElem (e₂ r) := hr.map e₂.toRingHom
    have hc : e₂.toRingHom.comp F = H.comp e₁.toRingHom := RingHom.ext sq
    rw [hc] at h1
    obtain ⟨y, hy⟩ := hH.2 _ (RingHom.IsIntegralElem.of_comp h1)
    refine ⟨e₁.symm y, e₂.injective ?_⟩
    rw [sq, RingEquiv.apply_symm_apply, hy]

section Tensor
variable {k S R : Type*} [CommRing k] [Nontrivial k] [CharP k 2]
  [CommRing S] [Nontrivial S] [CharP S 2] [Algebra k S]
  [CommRing R] [Nontrivial R] [CharP R 2] [Algebra k R]
  (φ : W₂ k) (incl : S →ₐ[k] R)

/-- The Witt algebra map induced by `incl` on the base-changed phases. -/
abbrev tensorWittMap :
    WittAlgebra (W₂.map (algebraMap k S) φ) →+* WittAlgebra (W₂.map (algebraMap k R) φ) :=
  wittMapTo incl.toRingHom (W₂.map (algebraMap k S) φ) (W₂.map (algebraMap k R) φ)
    (incl.commutes _) (incl.commutes _)

theorem tensorWittMap_baseChange :
    (tensorWittMap φ incl).comp (wittBaseChangeHom (B := S) φ).toRingHom =
      (wittBaseChangeHom (B := R) φ).toRingHom := by
  apply AdjoinRoot.ringHom_ext
  · apply AdjoinRoot.ringHom_ext
    · apply RingHom.ext
      intro c
      change tensorWittMap φ incl (wittBaseChangeHom (B := S) φ (algebraMap k _ c)) =
        wittBaseChangeHom (B := R) φ (algebraMap k _ c)
      rw [AlgHom.commutes, AlgHom.commutes]
      change tensorWittMap φ incl (AdjoinRoot.of _ (AdjoinRoot.of _ (algebraMap k S c))) =
        AdjoinRoot.of _ (AdjoinRoot.of _ (algebraMap k R c))
      rw [wittMapTo_of_of]
      exact congrArg (fun r => AdjoinRoot.of _ (AdjoinRoot.of _ r)) (incl.commutes c)
    · change tensorWittMap φ incl (wittBaseChangeHom (B := S) φ (wittGeneratorZero φ)) =
        wittBaseChangeHom (B := R) φ (wittGeneratorZero φ)
      simp only [wittBaseChangeHom, wittLift_zero]
      exact wittMapTo_generatorZero _ _ _ _ _
  · change tensorWittMap φ incl (wittBaseChangeHom (B := S) φ (wittGeneratorOne φ)) =
      wittBaseChangeHom (B := R) φ (wittGeneratorOne φ)
    simp only [wittBaseChangeHom, wittLift_one]
    exact wittMapTo_generatorOne _ _ _ _ _

set_option maxHeartbeats 1000000 in
theorem tensorWitt_square (x : S ⊗[k] WittAlgebra φ) :
    wittBaseChangeEquiv (B := R) φ (Algebra.TensorProduct.map incl (AlgHom.id k _) x) =
      tensorWittMap φ incl (wittBaseChangeEquiv (B := S) φ x) := by
  have key1 (s : S) : wittBaseChangeEquiv (B := R) φ
      (Algebra.TensorProduct.map incl (AlgHom.id k _) (s ⊗ₜ 1)) =
      tensorWittMap φ incl (wittBaseChangeEquiv (B := S) φ (s ⊗ₜ 1)) := by
    rw [Algebra.TensorProduct.map_tmul, map_one]
    have hR : (incl s ⊗ₜ[k] (1 : WittAlgebra φ)) = algebraMap R (R ⊗[k] WittAlgebra φ) (incl s) := by
      rw [Algebra.TensorProduct.algebraMap_apply, Algebra.algebraMap_self, RingHom.id_apply]
    have hS : (s ⊗ₜ[k] (1 : WittAlgebra φ)) = algebraMap S (S ⊗[k] WittAlgebra φ) s := by
      rw [Algebra.TensorProduct.algebraMap_apply, Algebra.algebraMap_self, RingHom.id_apply]
    rw [hR, hS, AlgEquiv.commutes, AlgEquiv.commutes]
    exact (wittMapTo_of_of _ _ _ _ _ s).symm
  have key2 (d : WittAlgebra φ) : wittBaseChangeEquiv (B := R) φ
      (Algebra.TensorProduct.map incl (AlgHom.id k _) (1 ⊗ₜ d)) =
      tensorWittMap φ incl (wittBaseChangeEquiv (B := S) φ (1 ⊗ₜ d)) := by
    rw [Algebra.TensorProduct.map_tmul, map_one, AlgHom.id_apply]
    have hR : wittTensorForward (B := R) φ (1 ⊗ₜ d) = wittBaseChangeHom φ d :=
      AlgHom.congr_fun (wittTensorForward_includeRight (B := R) φ) d
    have hS : wittTensorForward (B := S) φ (1 ⊗ₜ d) = wittBaseChangeHom φ d :=
      AlgHom.congr_fun (wittTensorForward_includeRight (B := S) φ) d
    have eR : wittBaseChangeEquiv (B := R) φ (1 ⊗ₜ d) = wittTensorForward (B := R) φ (1 ⊗ₜ d) := rfl
    have eS : wittBaseChangeEquiv (B := S) φ (1 ⊗ₜ d) = wittTensorForward (B := S) φ (1 ⊗ₜ d) := rfl
    rw [eR, eS, hR, hS]
    exact (RingHom.congr_fun (tensorWittMap_baseChange φ incl) d).symm
  induction x using TensorProduct.induction_on with
  | zero => simp only [map_zero]
  | add x y hx hy => rw [map_add, map_add, map_add, map_add, hx, hy]
  | tmul s d =>
    have hsd : s ⊗ₜ[k] d = (s ⊗ₜ[k] (1 : WittAlgebra φ)) * ((1 : S) ⊗ₜ[k] d) := by
      rw [Algebra.TensorProduct.tmul_mul_tmul, mul_one, one_mul]
    rw [hsd, map_mul, map_mul, map_mul, map_mul, key1, key2]

theorem tensorMap_integrallyClosed (hincl : IntegrallyClosedImage incl.toRingHom) :
    IntegrallyClosedImage (Algebra.TensorProduct.map incl (AlgHom.id k (WittAlgebra φ))).toRingHom :=
  IntegrallyClosedImage.of_conj _ (tensorWittMap φ incl)
    (wittBaseChangeEquiv (B := S) φ).toRingEquiv (wittBaseChangeEquiv (B := R) φ).toRingEquiv
    (tensorWitt_square φ incl)
    (wittMapTo_integrallyClosed _ _ _ _ _ hincl)

end Tensor

end Suzuki.ChartImage
