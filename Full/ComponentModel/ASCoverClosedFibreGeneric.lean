/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Full.ComponentModel.ASCover
import Full.ComponentModel.ASClosedFibre

/-! # Base change of the generic second Artin–Schreier level `coverScheme`

Two sets of `coverScheme` data, over `(A, B, L)` and over `(A₁, B₁, L₁)`, related by ring maps
`fA : A → A₁`, `fB : B → B₁`, `fL : L → L₁` commuting with the overlap maps (`hfu`, `hfv`) and
carrying `a₀, b₀, s, G, G'` to `a₁, b₁, s₁, G₁, G'₁`. We build the three cover-ring maps
(`coverABaseChange`, `coverBBaseChange`, `coverCBaseChange`), show the overlap squares are
pushouts (localisation), and glue a morphism
`coverBaseChangeMap : coverScheme (data₁) ⟶ coverScheme (data)` whose chart squares are
cartesian (`coverAChart_baseChange_isPullback`, `coverBChart_baseChange_isPullback`).

Also a generic criterion `isIso_lift_of_binaryCharts`: a morphism `φ : Y ⟶ X` over
`ρ : S' ⟶ S` identifies `Y` with `X ×_S S'` as soon as `X` has a binary open cover whose
pullbacks along `φ` are charts of `Y` that are base changes of the charts of `X` along `ρ`.
-/
noncomputable section
namespace Katz.ComponentModel
open Polynomial Ladic CategoryTheory CategoryTheory.Limits AlgebraicGeometry
open scoped TensorProduct
set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false

/-! ## The chartwise isomorphism criterion -/

section Criterion
variable {X Y S S' Ua Ub Va Vb : Scheme.{0}} (φ : Y ⟶ X) (sX : X ⟶ S) (sY : Y ⟶ S')
  (ρ : S' ⟶ S) (w : φ ≫ sX = sY ≫ ρ)

theorem isIso_lift_of_binaryCharts (cXa : Ua ⟶ X) (cXb : Ub ⟶ X) [IsOpenImmersion cXa]
    [IsOpenImmersion cXb] (hcover : ∀ x : X, (∃ a, cXa a = x) ∨ (∃ b, cXb b = x))
    (cYa : Va ⟶ Y) (cYb : Vb ⟶ Y) (bca : Va ⟶ Ua) (bcb : Vb ⟶ Ub)
    (h1a : IsPullback cYa bca φ cXa) (h1b : IsPullback cYb bcb φ cXb)
    (h2a : IsPullback bca (cYa ≫ sY) (cXa ≫ sX) ρ) (h2b : IsPullback bcb (cYb ≫ sY) (cXb ≫ sX) ρ) :
    IsIso (pullback.lift φ sY w) := by
  obtain ⟨hl, ha⟩ := chartToFibre_spec φ sX sY ρ w cXa cYa bca h1a h2a
  obtain ⟨hr, hb⟩ := chartToFibre_spec φ sX sY ρ w cXb cYb bcb h1b h2b
  have cover : ∀ z : (pullback sX ρ : Scheme),
      (∃ x, pullback.snd cXa (pullback.fst sX ρ) x = z) ∨
        (∃ y, pullback.snd cXb (pullback.fst sX ρ) y = z) := by
    intro z
    rcases hcover (pullback.fst sX ρ z) with ⟨x, hx⟩ | ⟨y, hy⟩
    · obtain ⟨e, -, he⟩ := Scheme.Pullback.exists_preimage_pullback x z hx
      exact Or.inl ⟨e, he⟩
    · obtain ⟨e, -, he⟩ := Scheme.Pullback.exists_preimage_pullback y z hy
      exact Or.inr ⟨e, he⟩
  exact property_of_binary_pullbacks (MorphismProperty.isomorphisms Scheme) _ _ cover
    (pullback.lift φ sY w) _ _ _ _ hl hr ha hb

end Criterion

/-! ## Generator images of the cover overlap maps -/

section Roots
variable {A B L : Type} [CommRing A] [CommRing B] [CommRing L] [Nontrivial A] [Nontrivial L]
  (u : A →+* L) (v : B →+* L) (p : ℕ) [Fact p.Prime] (s : B) (hs : IsUnit (v s)) (M : ℕ)
  (G : A) (G' : B) (hG : v G' = v s ^ (p * M) * u G)

theorem coverAOverlap_root :
    coverAOverlap u p G (AdjoinRoot.root (primeASPolynomial p G)) = AdjoinRoot.root _ := by
  letI := u.toAlgebra
  exact primeASTensorForward_generator p (B := L) G

theorem coverBOverlap_root :
    coverBOverlap u v p s hs M G G' hG (AdjoinRoot.root (coverPoly p s M G')) =
      primeASGenerator p (u G) * algebraMap L _ ((hs.unit ^ M : Lˣ) : L) := by
  letI := v.toAlgebra
  change scaledASForward p (u G) (hs.unit ^ M)
    (AdjoinRoot.algEquivOfEq _ _ _ (coverPoly_map u v p s hs M G G' hG)
      (Ree.InfinityChart.rootBaseChange (B := L) (coverPoly p s M G')
        (1 ⊗ₜ[B] AdjoinRoot.root _))) = _
  rw [Ree.InfinityChart.rootBaseChange_root]
  exact (congrArg (scaledASForward p (u G) (hs.unit ^ M))
    (AdjoinRoot.algEquivOfEq_root _ _ _)).trans (scaledASForward_root _ _ _)

end Roots

/-! ## The cover-ring maps -/

section Rings
variable {A B L A₁ B₁ L₁ : Type} [CommRing A] [CommRing B] [CommRing L] [Nontrivial A]
  [Nontrivial L] [CommRing A₁] [CommRing B₁] [CommRing L₁] [Nontrivial A₁] [Nontrivial L₁]
  (u : A →+* L) (v : B →+* L) (a₀ : A) (hu : letI := u.toAlgebra; IsLocalization.Away a₀ L)
  (b₀ : B) (hv : letI := v.toAlgebra; IsLocalization.Away b₀ L)
  (p : ℕ) [Fact p.Prime] (s : B) (hs : IsUnit (v s)) (M : ℕ)
  (G : A) (G' : B) (hG : v G' = v s ^ (p * M) * u G)
  (u₁ : A₁ →+* L₁) (v₁ : B₁ →+* L₁) (a₁ : A₁)
  (hu₁ : letI := u₁.toAlgebra; IsLocalization.Away a₁ L₁)
  (b₁ : B₁) (hv₁ : letI := v₁.toAlgebra; IsLocalization.Away b₁ L₁)
  (s₁ : B₁) (hs₁ : IsUnit (v₁ s₁)) (G₁ : A₁) (G'₁ : B₁)
  (hG₁ : v₁ G'₁ = v₁ s₁ ^ (p * M) * u₁ G₁)
  (fA : A →+* A₁) (fB : B →+* B₁) (fL : L →+* L₁)
  (hfu : fL.comp u = u₁.comp fA) (hfv : fL.comp v = v₁.comp fB)
  (ha : fA a₀ = a₁) (hb : fB b₀ = b₁) (hfs : fB s = s₁) (hfG : fA G = G₁) (hfG' : fB G' = G'₁)

include hfG in
/-- `A[Y]/(Y^p − Y − G) → A₁[Y]/(Y^p − Y − G₁)`. -/
def coverABaseChange : coverARing p G →+* coverARing p G₁ :=
  rootMap fA _ _ (by rw [primeASPolynomial_map, hfG])

include hfs hfG' in
/-- `B[V]/(…) → B₁[V]/(…)`. -/
def coverBBaseChange : coverBRing p s M G' →+* coverBRing p s₁ M G'₁ :=
  rootMap fB _ _ (by rw [← hfs, ← hfG']; simp [coverPoly])

include hfu hfG in
/-- `L[Y]/(…) → L₁[Y]/(…)`. -/
def coverCBaseChange : coverCRing u p G →+* coverCRing u₁ p G₁ :=
  rootMap fL _ _ (by
    rw [primeASPolynomial_map, ← RingHom.comp_apply fL u, hfu, RingHom.comp_apply, hfG])

include hfu hfG in
theorem coverAOverlap_baseChange :
    (coverAOverlap u₁ p G₁).comp (coverABaseChange p G G₁ fA hfG) =
      (coverCBaseChange u p G u₁ G₁ fA fL hfu hfG).comp (coverAOverlap u p G) := by
  apply AdjoinRoot.ringHom_ext
  · apply RingHom.ext
    intro q
    have h1 := RingHom.congr_fun (coverAOverlap_base u₁ p G₁) (fA q)
    have h2 := RingHom.congr_fun (coverAOverlap_base u p G) q
    simp only [RingHom.comp_apply] at h1 h2 ⊢
    rw [coverABaseChange, rootMap_of]
    change coverAOverlap u₁ p G₁ (algebraMap A₁ _ (fA q)) =
      coverCBaseChange u p G u₁ G₁ fA fL hfu hfG (coverAOverlap u p G (algebraMap A _ q))
    rw [h1, h2, coverCBaseChange]
    change _ = rootMap _ _ _ _ (AdjoinRoot.of _ _)
    rw [rootMap_of, ← RingHom.comp_apply fL u, hfu]
    rfl
  · change coverAOverlap u₁ p G₁ (coverABaseChange p G G₁ fA hfG (AdjoinRoot.root _)) =
      coverCBaseChange u p G u₁ G₁ fA fL hfu hfG (coverAOverlap u p G (AdjoinRoot.root _))
    rw [coverABaseChange, rootMap_root, coverAOverlap_root, coverAOverlap_root,
      coverCBaseChange, rootMap_root]

include hfu hfv hfs hfG hfG' in
theorem coverBOverlap_baseChange :
    (coverBOverlap u₁ v₁ p s₁ hs₁ M G₁ G'₁ hG₁).comp (coverBBaseChange p s M G' s₁ G'₁ fB hfs hfG') =
      (coverCBaseChange u p G u₁ G₁ fA fL hfu hfG).comp (coverBOverlap u v p s hs M G G' hG) := by
  apply AdjoinRoot.ringHom_ext
  · apply RingHom.ext
    intro q
    have h1 := RingHom.congr_fun (coverBOverlap_base u₁ v₁ p s₁ hs₁ M G₁ G'₁ hG₁) (fB q)
    have h2 := RingHom.congr_fun (coverBOverlap_base u v p s hs M G G' hG) q
    simp only [RingHom.comp_apply] at h1 h2 ⊢
    rw [coverBBaseChange, rootMap_of]
    change coverBOverlap u₁ v₁ p s₁ hs₁ M G₁ G'₁ hG₁ (algebraMap B₁ _ (fB q)) =
      coverCBaseChange u p G u₁ G₁ fA fL hfu hfG
        (coverBOverlap u v p s hs M G G' hG (algebraMap B _ q))
    rw [h1, h2, coverCBaseChange]
    change _ = rootMap _ _ _ _ (AdjoinRoot.of _ _)
    rw [rootMap_of, ← RingHom.comp_apply fL v, hfv]
    rfl
  · change coverBOverlap u₁ v₁ p s₁ hs₁ M G₁ G'₁ hG₁
        (coverBBaseChange p s M G' s₁ G'₁ fB hfs hfG' (AdjoinRoot.root _)) =
      coverCBaseChange u p G u₁ G₁ fA fL hfu hfG
        (coverBOverlap u v p s hs M G G' hG (AdjoinRoot.root _))
    rw [coverBBaseChange, rootMap_root, coverBOverlap_root, coverBOverlap_root, map_mul,
      coverCBaseChange, primeASGenerator, primeASGenerator, rootMap_root]
    congr 1
    change _ = rootMap _ _ _ _ (AdjoinRoot.of _ _)
    rw [rootMap_of]
    simp only [Units.val_pow_eq_pow_val, IsUnit.unit_spec, map_pow]
    rw [← RingHom.comp_apply fL v, hfv, RingHom.comp_apply, hfs]
    rfl

include hu hu₁ hfu ha hfG in
theorem coverAOverlap_isPushout :
    IsPushout (CommRingCat.ofHom (coverABaseChange p G G₁ fA hfG))
      (CommRingCat.ofHom (coverAOverlap u p G)) (CommRingCat.ofHom (coverAOverlap u₁ p G₁))
      (CommRingCat.ofHom (coverCBaseChange u p G u₁ G₁ fA fL hfu hfG)) := by
  letI := (coverAOverlap u p G).toAlgebra
  letI := (coverAOverlap u₁ p G₁).toAlgebra
  haveI := coverAOverlap_localization u a₀ hu p G
  haveI : IsLocalization ((Submonoid.powers (algebraMap A (coverARing p G) a₀)).map
      (coverABaseChange p G G₁ fA hfG)) (coverCRing u₁ p G₁) := by
    rw [Submonoid.map_powers]
    have hX : coverABaseChange p G G₁ fA hfG (algebraMap A (coverARing p G) a₀) =
        algebraMap A₁ (coverARing p G₁) a₁ := by
      change rootMap _ _ _ _ (AdjoinRoot.of _ _) = AdjoinRoot.of _ _
      rw [rootMap_of, ha]
    rw [hX]
    exact coverAOverlap_localization u₁ a₁ hu₁ p G₁
  exact CommRingCat.isPushout_of_isLocalization _ _
    (coverAOverlap_baseChange u p G u₁ G₁ fA fL hfu hfG).symm
    (Submonoid.powers (algebraMap A (coverARing p G) a₀))

include hv hv₁ hfu hfv hb hfs hfG hfG' in
theorem coverBOverlap_isPushout :
    IsPushout (CommRingCat.ofHom (coverBBaseChange p s M G' s₁ G'₁ fB hfs hfG'))
      (CommRingCat.ofHom (coverBOverlap u v p s hs M G G' hG))
      (CommRingCat.ofHom (coverBOverlap u₁ v₁ p s₁ hs₁ M G₁ G'₁ hG₁))
      (CommRingCat.ofHom (coverCBaseChange u p G u₁ G₁ fA fL hfu hfG)) := by
  letI := (coverBOverlap u v p s hs M G G' hG).toAlgebra
  letI := (coverBOverlap u₁ v₁ p s₁ hs₁ M G₁ G'₁ hG₁).toAlgebra
  haveI := coverBOverlap_localization u v b₀ hv p s hs M G G' hG
  haveI : IsLocalization ((Submonoid.powers (algebraMap B (coverBRing p s M G') b₀)).map
      (coverBBaseChange p s M G' s₁ G'₁ fB hfs hfG')) (coverCRing u₁ p G₁) := by
    rw [Submonoid.map_powers]
    have hX : coverBBaseChange p s M G' s₁ G'₁ fB hfs hfG' (algebraMap B (coverBRing p s M G') b₀) =
        algebraMap B₁ (coverBRing p s₁ M G'₁) b₁ := by
      change rootMap _ _ _ _ (AdjoinRoot.of _ _) = AdjoinRoot.of _ _
      rw [rootMap_of, hb]
    rw [hX]
    exact coverBOverlap_localization u₁ v₁ b₁ hv₁ p s₁ hs₁ M G₁ G'₁ hG₁
  exact CommRingCat.isPushout_of_isLocalization _ _
    (coverBOverlap_baseChange u v p s hs M G G' hG u₁ v₁ s₁ hs₁ G₁ G'₁ hG₁ fA fB fL hfu hfv
      hfs hfG hfG').symm
    (Submonoid.powers (algebraMap B (coverBRing p s M G') b₀))

/-! ## The glued base-change morphism -/

include hu hv hu₁ hv₁ hfu hfv ha hb hfs hfG hfG'

/-- **Base change of the second level**: `coverScheme (data₁) ⟶ coverScheme (data)`,
chartwise `Spec` of `coverABaseChange`, `coverBBaseChange`. -/
def coverBaseChangeMap :
    coverScheme u₁ v₁ a₁ hu₁ b₁ hv₁ p s₁ hs₁ M G₁ G'₁ hG₁ ⟶
      coverScheme u v a₀ hu b₀ hv p s hs M G G' hG := by
  haveI := coverToA_open u a₀ hu p G
  haveI := coverToB_open u v b₀ hv p s hs M G G' hG
  haveI := coverToA_open u₁ a₁ hu₁ p G₁
  haveI := coverToB_open u₁ v₁ b₁ hv₁ p s₁ hs₁ M G₁ G'₁ hG₁
  refine pushout.desc
    (Spec.map (CommRingCat.ofHom (coverABaseChange p G G₁ fA hfG)) ≫
      coverAChart u v a₀ hu b₀ hv p s hs M G G' hG)
    (Spec.map (CommRingCat.ofHom (coverBBaseChange p s M G' s₁ G'₁ fB hfs hfG')) ≫
      coverBChart u v a₀ hu b₀ hv p s hs M G G' hG) ?_
  have hA : coverToA u₁ p G₁ ≫ Spec.map (CommRingCat.ofHom (coverABaseChange p G G₁ fA hfG)) =
      Spec.map (CommRingCat.ofHom (coverCBaseChange u p G u₁ G₁ fA fL hfu hfG)) ≫
        coverToA u p G := by
    simp only [coverToA, ← Spec.map_comp, ← CommRingCat.ofHom_comp,
      coverAOverlap_baseChange u p G u₁ G₁ fA fL hfu hfG]
  have hB : coverToB u₁ v₁ p s₁ hs₁ M G₁ G'₁ hG₁ ≫
        Spec.map (CommRingCat.ofHom (coverBBaseChange p s M G' s₁ G'₁ fB hfs hfG')) =
      Spec.map (CommRingCat.ofHom (coverCBaseChange u p G u₁ G₁ fA fL hfu hfG)) ≫
        coverToB u v p s hs M G G' hG := by
    simp only [coverToB, ← Spec.map_comp, ← CommRingCat.ofHom_comp,
      coverBOverlap_baseChange u v p s hs M G G' hG u₁ v₁ s₁ hs₁ G₁ G'₁ hG₁ fA fB fL hfu hfv
        hfs hfG hfG']
  rw [← Category.assoc, ← Category.assoc, hA, hB, Category.assoc, Category.assoc,
    coverCharts_agree]

theorem coverAChart_baseChangeMap :
    coverAChart u₁ v₁ a₁ hu₁ b₁ hv₁ p s₁ hs₁ M G₁ G'₁ hG₁ ≫
        coverBaseChangeMap u v a₀ hu b₀ hv p s hs M G G' hG u₁ v₁ a₁ hu₁ b₁ hv₁ s₁ hs₁ G₁ G'₁ hG₁
          fA fB fL hfu hfv hfs hfG hfG' =
      Spec.map (CommRingCat.ofHom (coverABaseChange p G G₁ fA hfG)) ≫
        coverAChart u v a₀ hu b₀ hv p s hs M G G' hG := by
  haveI := coverToA_open u₁ a₁ hu₁ p G₁
  haveI := coverToB_open u₁ v₁ b₁ hv₁ p s₁ hs₁ M G₁ G'₁ hG₁
  exact pushout.inl_desc _ _ _

theorem coverBChart_baseChangeMap :
    coverBChart u₁ v₁ a₁ hu₁ b₁ hv₁ p s₁ hs₁ M G₁ G'₁ hG₁ ≫
        coverBaseChangeMap u v a₀ hu b₀ hv p s hs M G G' hG u₁ v₁ a₁ hu₁ b₁ hv₁ s₁ hs₁ G₁ G'₁ hG₁
          fA fB fL hfu hfv hfs hfG hfG' =
      Spec.map (CommRingCat.ofHom (coverBBaseChange p s M G' s₁ G'₁ fB hfs hfG')) ≫
        coverBChart u v a₀ hu b₀ hv p s hs M G G' hG := by
  haveI := coverToA_open u₁ a₁ hu₁ p G₁
  haveI := coverToB_open u₁ v₁ b₁ hv₁ p s₁ hs₁ M G₁ G'₁ hG₁
  exact pushout.inr_desc _ _ _

/-- The first chart of the base change is the pullback of the first chart. -/
theorem coverAChart_baseChange_isPullback :
    IsPullback (coverAChart u₁ v₁ a₁ hu₁ b₁ hv₁ p s₁ hs₁ M G₁ G'₁ hG₁)
      (Spec.map (CommRingCat.ofHom (coverABaseChange p G G₁ fA hfG)))
      (coverBaseChangeMap u v a₀ hu b₀ hv p s hs M G G' hG u₁ v₁ a₁ hu₁ b₁ hv₁ s₁ hs₁ G₁ G'₁ hG₁
        fA fB fL hfu hfv hfs hfG hfG')
      (coverAChart u v a₀ hu b₀ hv p s hs M G G' hG) := by
  haveI := coverToA_open u a₀ hu p G
  haveI := coverToB_open u v b₀ hv p s hs M G G' hG
  haveI := coverToA_open u₁ a₁ hu₁ p G₁
  haveI := coverToB_open u₁ v₁ b₁ hv₁ p s₁ hs₁ M G₁ G'₁ hG₁
  exact binaryGluing_pullback_left (coverToA u₁ p G₁) (coverToB u₁ v₁ p s₁ hs₁ M G₁ G'₁ hG₁)
    (coverToA u p G) (coverToB u v p s hs M G G' hG) _ _ _ _
    (coverAChart_baseChangeMap u v a₀ hu b₀ hv p s hs M G G' hG u₁ v₁ a₁ hu₁ b₁ hv₁ s₁ hs₁ G₁
      G'₁ hG₁ fA fB fL hfu hfv ha hb hfs hfG hfG')
    (coverBChart_baseChangeMap u v a₀ hu b₀ hv p s hs M G G' hG u₁ v₁ a₁ hu₁ b₁ hv₁ s₁ hs₁ G₁
      G'₁ hG₁ fA fB fL hfu hfv ha hb hfs hfG hfG')
    (isPullback_SpecMap_of_isPushout _ _ _ _
      (coverBOverlap_isPushout u v b₀ hv p s hs M G G' hG u₁ v₁ b₁ hv₁ s₁ hs₁ G₁ G'₁ hG₁ fA fB fL
        hfu hfv hb hfs hfG hfG'))

/-- The second chart of the base change is the pullback of the second chart. -/
theorem coverBChart_baseChange_isPullback :
    IsPullback (coverBChart u₁ v₁ a₁ hu₁ b₁ hv₁ p s₁ hs₁ M G₁ G'₁ hG₁)
      (Spec.map (CommRingCat.ofHom (coverBBaseChange p s M G' s₁ G'₁ fB hfs hfG')))
      (coverBaseChangeMap u v a₀ hu b₀ hv p s hs M G G' hG u₁ v₁ a₁ hu₁ b₁ hv₁ s₁ hs₁ G₁ G'₁ hG₁
        fA fB fL hfu hfv hfs hfG hfG')
      (coverBChart u v a₀ hu b₀ hv p s hs M G G' hG) := by
  haveI := coverToA_open u a₀ hu p G
  haveI := coverToB_open u v b₀ hv p s hs M G G' hG
  haveI := coverToA_open u₁ a₁ hu₁ p G₁
  haveI := coverToB_open u₁ v₁ b₁ hv₁ p s₁ hs₁ M G₁ G'₁ hG₁
  exact binaryGluing_pullback_right (coverToA u₁ p G₁) (coverToB u₁ v₁ p s₁ hs₁ M G₁ G'₁ hG₁)
    (coverToA u p G) (coverToB u v p s hs M G G' hG) _ _ _ _
    (coverAChart_baseChangeMap u v a₀ hu b₀ hv p s hs M G G' hG u₁ v₁ a₁ hu₁ b₁ hv₁ s₁ hs₁ G₁
      G'₁ hG₁ fA fB fL hfu hfv ha hb hfs hfG hfG')
    (coverBChart_baseChangeMap u v a₀ hu b₀ hv p s hs M G G' hG u₁ v₁ a₁ hu₁ b₁ hv₁ s₁ hs₁ G₁
      G'₁ hG₁ fA fB fL hfu hfv ha hb hfs hfG hfG')
    (isPullback_SpecMap_of_isPushout _ _ _ _
      (coverAOverlap_isPushout u a₀ hu p G u₁ a₁ hu₁ G₁ fA fL hfu ha hfG))

end Rings

end Katz.ComponentModel
