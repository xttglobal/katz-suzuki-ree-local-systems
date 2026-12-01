/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import Ladic.FiniteEtaleGeometricFiber
public import Mathlib.AlgebraicGeometry.Morphisms.OpenImmersion
public import Mathlib.AlgebraicGeometry.Morphisms.ClosedImmersion
public import Mathlib.AlgebraicGeometry.Noetherian
public import Mathlib.Topology.NoetherianSpace
public import Mathlib.Topology.LocallyConstant.Basic
public import Mathlib.Topology.ContinuousMap.Basic

/-! Continuous coefficient sections on affine Noetherian finite-etale
neighborhoods are preserved by every geometric-fiber automorphism. A
finite-etale clopen neighborhood is produced from the section's value. This
is the local geometric input for identifying the coefficient sheaf's
finite-etale geometric stalk. -/

@[expose] public noncomputable section
namespace Ladic
open CategoryTheory AlgebraicGeometry AlgebraicGeometry.Scheme TopologicalSpace
universe u v
set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true

private theorem nativeNoetherianContinuous_locallyConstant
    {A : Type u} [TopologicalSpace A] [NoetherianSpace A]
    {K : Type v} [TopologicalSpace K] [T2Space K] (s : C(A, K)) :
    IsLocallyConstant (s : A → K) := by
  letI : NoetherianSpace (Set.range (s : A → K)) :=
    NoetherianSpace.range s s.continuous
  letI : DiscreteTopology (Set.range (s : A → K)) := NoetherianSpace.discrete
  exact ((IsLocallyConstant.iff_continuous (Set.rangeFactorization (s : A → K))).mpr
    (s.continuous.subtype_mk _)).comp Subtype.val

/-- Every continuous section value admits a constructed finite-etale clopen
neighborhood containing the original geometric point. -/
theorem finiteEtaleNativeContinuousSection_constantNeighborhood
    {X : Scheme.{u}} {Ω : Type u} [Field Ω]
    (η : Spec (.of Ω) ⟶ X) (Y : FiniteEtaleOver X)
    [IsAffine Y.left] [NoetherianSpace Y.left]
    {K : Type v} [TopologicalSpace K] [T2Space K]
    (s : C(Y.left, K)) (p : (finiteEtaleGeometricFiber η).obj Y) :
    ∃ (Z : FiniteEtaleOver X) (a : Z ⟶ Y)
      (q : (finiteEtaleGeometricFiber η).obj Z),
      (finiteEtaleGeometricFiber η).map a q = p ∧
      ∀ z : Z.left, s (a.hom.left z) = s (p.val default) := by
  classical
  letI : IsFinite Y.hom := Y.prop.1
  letI : Etale Y.hom := Y.prop.2
  let R := Γ(Y.left, ⊤)
  let e : Y.left ≅ Spec R := Y.left.isoSpec
  let t : C(Spec R, K) := s.comp e.inv.base.hom
  let point : Spec (.of Ω) ⟶ Spec R := p.val ≫ e.hom
  letI : NoetherianSpace (Spec R) :=
    noetherianSpace_of_surjective e.hom e.hom.continuous
      (homeoOfIso e).surjective
  let U : Set (PrimeSpectrum R) := (t : Spec R → K) ⁻¹' {t (point default)}
  have hU : IsClopen U := ⟨isClosed_singleton.preimage t.continuous,
    (nativeNoetherianContinuous_locallyConstant t).isOpen_fiber _⟩
  obtain ⟨c, hc, hzero⟩ := PrimeSpectrum.isClopen_iff_zeroLocus.mp hU
  let I : Ideal R := Ideal.span {c}
  let f : Spec (.of (R ⧸ I)) ⟶ Spec R :=
    Spec.map (CommRingCat.ofHom (Ideal.Quotient.mk I))
  letI : IsOpenImmersion f :=
    (isOpenImmersion_SpecMap_iff_of_surjective
      (CommRingCat.ofHom (Ideal.Quotient.mk I)) Ideal.Quotient.mk_surjective).mpr
        ⟨c, hc, Ideal.mk_ker⟩
  have hf : Set.range f = U := by
    change Set.range (PrimeSpectrum.comap (Ideal.Quotient.mk I)) = U
    rw [range_comap_of_surjective _ _ Ideal.Quotient.mk_surjective]
    simpa only [Ideal.mk_ker, I, PrimeSpectrum.zeroLocus_span] using hzero.symm
  have hp : Set.range point ⊆ Set.range f := by
    rintro _ ⟨x, rfl⟩
    rw [hf]
    change t (point x) = t (point default)
    rw [Subsingleton.elim x default]
  let q₀ := IsOpenImmersion.lift f point hp
  have hq₀ : q₀ ≫ f = point := IsOpenImmersion.lift_fac f point hp
  let Z : FiniteEtaleOver X := MorphismProperty.Over.mk ⊤
    (f ≫ e.inv ≫ Y.hom) ⟨inferInstance, inferInstance⟩
  let a : Z ⟶ Y := MorphismProperty.Over.homMk (f ≫ e.inv) (by
    change (f ≫ e.inv) ≫ Y.hom = f ≫ e.inv ≫ Y.hom
    exact Category.assoc _ _ _)
  have he : point ≫ e.inv = p.val :=
    (Category.assoc p.val e.hom e.inv).trans
      ((congrArg (fun a : Y.left ⟶ Y.left => p.val ≫ a) e.hom_inv_id).trans
        (Category.comp_id p.val))
  let hY : Y.left ⟶ X := Y.hom
  have hpY : p.val ≫ hY = η := p.property
  let q : (finiteEtaleGeometricFiber η).obj Z := ⟨q₀, by
    change q₀ ≫ (f ≫ e.inv ≫ hY) = η
    exact (Category.assoc q₀ f (e.inv ≫ hY)).symm.trans
      ((congrArg (fun a => a ≫ e.inv ≫ hY) hq₀).trans
        ((Category.assoc point e.inv hY).symm.trans
          ((congrArg (fun a => a ≫ hY) he).trans hpY)))⟩
  refine ⟨Z, a, q, ?_, ?_⟩
  · apply Subtype.ext
    change q₀ ≫ (f ≫ e.inv) = p.val
    rw [← Category.assoc, hq₀]
    change (p.val ≫ e.hom) ≫ e.inv = p.val
    rw [Category.assoc, Iso.hom_inv_id, Category.comp_id]
  · intro z
    have hz : f z ∈ U := hf ▸ Set.mem_range_self z
    change t (f z) = t (point default) at hz
    change s (e.inv (f z)) = s (p.val default)
    change t (f z) = _
    rw [hz]
    change s (e.inv (e.hom (p.val default))) = s (p.val default)
    exact congrArg s ((homeoOfIso e).symm_apply_apply (p.val default))

/-- Every fundamental-group automorphism preserves the value of every
continuous coefficient section at its original geometric point. -/
theorem finiteEtaleNativeContinuousSection_action
    {X : Scheme.{u}} {Ω : Type u} [Field Ω] [IsSepClosed Ω]
    (η : Spec (.of Ω) ⟶ X) (α : FiniteEtaleFundamentalGroup η)
    (Y : FiniteEtaleOver X) [IsAffine Y.left] [NoetherianSpace Y.left]
    {K : Type v} [TopologicalSpace K] [T2Space K]
    (s : C(Y.left, K)) (p : (finiteEtaleGeometricFiber η).obj Y) :
    s ((α.hom.app Y p).val default) = s (p.val default) := by
  obtain ⟨Z, a, q, hq, hs⟩ :=
    finiteEtaleNativeContinuousSection_constantNeighborhood η Y s p
  have hn := ConcreteCategory.congr_hom (α.hom.naturality a) q
  change α.hom.app Y ((finiteEtaleGeometricFiber η).map a q) =
    (finiteEtaleGeometricFiber η).map a (α.hom.app Z q) at hn
  rw [hq] at hn
  have hv := congrArg (fun z => z.val default) hn
  change (α.hom.app Y p).val default = a.hom.left ((α.hom.app Z q).val default) at hv
  rw [hv]
  exact hs _

end Ladic
