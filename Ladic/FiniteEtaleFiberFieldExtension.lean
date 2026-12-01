/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import Ladic.FiniteEtaleGeometricFiber
public import Mathlib.AlgebraicGeometry.AlgClosed.Basic
public import Mathlib.AlgebraicGeometry.Morphisms.QuasiFinite

/-! Geometric fiber comparison along an extension of algebraically closed
fields. Finite-etale fibers over the smaller field have discrete closed
points with residue field equal to that field. This proves every
component of the geometric fiber map bijective. -/

@[expose] public noncomputable section
namespace Ladic
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry
universe u
set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true

private theorem finiteOverField_discrete {Ω : Type u} [Field Ω]
    {Z : Scheme.{u}} (f : Z ⟶ Spec (.of Ω)) [IsFinite f] : DiscreteTopology Z := by
  have h := f.isDiscrete_preimage_singleton (IsLocalRing.closedPoint Ω)
  have he : f ⁻¹' {IsLocalRing.closedPoint Ω} = Set.univ := by
    ext z
    simp only [Set.mem_preimage, Set.mem_singleton_iff, Set.mem_univ, iff_true]
    exact Subsingleton.elim _ _
  rw [he] at h
  exact isDiscrete_univ_iff.mp h

theorem finiteOverAlgClosedField_point_extension_bijective
    {Ω Ω' : Type u} [Field Ω] [Field Ω'] [IsAlgClosed Ω]
    {Z : Scheme.{u}} (f : Z ⟶ Spec (.of Ω)) [IsFinite f]
    (ι : CommRingCat.of Ω ⟶ CommRingCat.of Ω') :
    Function.Bijective (fun p : {p : Spec (.of Ω) ⟶ Z // p ≫ f = 𝟙 _} =>
      (⟨Spec.map ι ≫ p.val, by rw [Category.assoc, p.property, Category.comp_id]⟩ :
        {q : Spec (.of Ω') ⟶ Z // q ≫ f = Spec.map ι})) := by
  constructor
  · intro p q h
    apply Subtype.ext
    apply ext_of_apply_closedPoint_eq f p.property q.property
    have hv := congrArg (fun t => t.val (IsLocalRing.closedPoint Ω')) h
    change p.val (Spec.map ι (IsLocalRing.closedPoint Ω')) =
      q.val (Spec.map ι (IsLocalRing.closedPoint Ω')) at hv
    simpa only [Subsingleton.elim (Spec.map ι (IsLocalRing.closedPoint Ω'))
      (IsLocalRing.closedPoint Ω)] using hv
  · intro q
    obtain ⟨⟨z, a⟩, hq⟩ := (Scheme.SpecToEquivOfField Ω' Z).symm.surjective q.val
    letI := finiteOverField_discrete f
    have hz : IsClosed ({z} : Set Z) := isClosed_singleton
    let r := residueFieldIsoBase f z hz
    have ha : r.inv ≫ a = ι := by
      apply Spec.map_injective
      rw [Spec.map_comp]
      change Spec.map a ≫ Spec.map (residueFieldIsoBase f z hz).inv = _
      rw [SpecMap_residueFieldIsoBase_inv, ← Category.assoc]
      exact (congrArg (fun t => t ≫ f) hq).trans q.property
    have hb : a = r.hom ≫ ι := by
      rw [← ha, ← Category.assoc, r.hom_inv_id, Category.id_comp]
    refine ⟨⟨pointOfClosedPoint f z hz, pointOfClosedPoint_comp f z hz⟩, ?_⟩
    apply Subtype.ext
    rw [← hq]
    change Spec.map ι ≫ (Spec.map r.hom ≫ Z.fromSpecResidueField z) =
      Spec.map a ≫ Z.fromSpecResidueField z
    rw [← Category.assoc, ← Spec.map_comp, ← hb]

def finiteEtaleFiberExtension {X : Scheme.{u}} {Ω Ω' : Type u}
    [Field Ω] [Field Ω'] (ξ : Spec (.of Ω) ⟶ X)
    (ι : CommRingCat.of Ω ⟶ CommRingCat.of Ω') :
    finiteEtaleGeometricFiber ξ ⟶ finiteEtaleGeometricFiber (Spec.map ι ≫ ξ) where
  app Y := TypeCat.ofHom (fun p => ⟨Spec.map ι ≫ p.val, by
    rw [Category.assoc, p.property]⟩)
  naturality {Y Z} f := by
    apply ConcreteCategory.hom_ext
    intro p
    apply Subtype.ext
    exact (Category.assoc _ _ _).symm

theorem finiteEtaleFiberExtension_bijective {X : Scheme.{u}} {Ω Ω' : Type u}
    [Field Ω] [Field Ω'] [IsAlgClosed Ω] (ξ : Spec (.of Ω) ⟶ X)
    (ι : CommRingCat.of Ω ⟶ CommRingCat.of Ω') (Y : FiniteEtaleOver X) :
    Function.Bijective ((finiteEtaleFiberExtension ξ ι).app Y) := by
  letI : IsFinite Y.hom := Y.prop.1
  let f := pullback.snd Y.hom ξ
  have h := finiteOverAlgClosedField_point_extension_bijective f ι
  constructor
  · intro p q hpq
    let a : {a : Spec (.of Ω) ⟶ pullback Y.hom ξ // a ≫ f = 𝟙 _} :=
      ⟨pullback.lift p.val (𝟙 _) (by simpa using p.property), by simp [f]⟩
    let b : {a : Spec (.of Ω) ⟶ pullback Y.hom ξ // a ≫ f = 𝟙 _} :=
      ⟨pullback.lift q.val (𝟙 _) (by simpa using q.property), by simp [f]⟩
    have hab : a = b := h.1 (by
      apply Subtype.ext
      apply pullback.hom_ext
      · have hv := congrArg Subtype.val hpq
        change Spec.map ι ≫ p.val = Spec.map ι ≫ q.val at hv
        simpa [a, b] using hv
      · simp [a, b])
    apply Subtype.ext
    have hv := congrArg (fun t => t.val ≫ pullback.fst Y.hom ξ) hab
    simpa [a, b] using hv
  · intro q
    let a : {a : Spec (.of Ω') ⟶ pullback Y.hom ξ // a ≫ f = Spec.map ι} :=
      ⟨pullback.lift q.val (Spec.map ι) q.property, by simp [f]⟩
    obtain ⟨p, hp⟩ := h.2 a
    refine ⟨⟨p.val ≫ pullback.fst Y.hom ξ, ?_⟩, ?_⟩
    · rw [Category.assoc, pullback.condition, ← Category.assoc, p.property, Category.id_comp]
    · apply Subtype.ext
      change Spec.map ι ≫ (p.val ≫ pullback.fst Y.hom ξ) = q.val
      have hv := congrArg (fun t => t.val ≫ pullback.fst Y.hom ξ) hp
      simpa [a, Category.assoc] using hv

def finiteEtaleFiberExtensionIso {X : Scheme.{u}} {Ω Ω' : Type u}
    [Field Ω] [Field Ω'] [IsAlgClosed Ω] (ξ : Spec (.of Ω) ⟶ X)
    (ι : CommRingCat.of Ω ⟶ CommRingCat.of Ω') :
    finiteEtaleGeometricFiber ξ ≅ finiteEtaleGeometricFiber (Spec.map ι ≫ ξ) :=
  NatIso.ofComponents (fun Y => Equiv.toIso
    (Equiv.ofBijective ((finiteEtaleFiberExtension ξ ι).app Y)
      (finiteEtaleFiberExtension_bijective ξ ι Y)))
    (fun f => (finiteEtaleFiberExtension ξ ι).naturality f)

end Ladic
