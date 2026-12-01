/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Ladic.RelativeNormalizationAffineModel
import Ladic.RelativeNormalizationFunctoriality
import Ladic.NormalizationGlobalFiber

/-! The open chart on a relative normalization, including its projection
to the original affine base and the resulting identification of every
point fibre with the primes lying over the specified prime ideal. -/
noncomputable section
namespace Katz.NormalizedCurve
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry Ladic
set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true
universe u
variable {R F : Type u} [CommRing R] [CommRing F] (φ : R →+* F)

private theorem affineCancel {A B C : Type u} [CommRing A] [CommRing B] [CommRing C]
    (ι : A →+* B) (hinj : Function.Injective ι) (f g : Spec (.of A) ⟶ Spec (.of C))
    (h : Spec.map (CommRingCat.ofHom ι) ≫ f = Spec.map (CommRingCat.ofHom ι) ≫ g) : f = g := by
  obtain ⟨f,rfl : Spec.map f = _⟩ := Spec.homEquiv.symm.surjective f
  obtain ⟨g,rfl : Spec.map g = _⟩ := Spec.homEquiv.symm.surjective g
  rw [← Spec.map_comp, ← Spec.map_comp, Spec.map_inj] at h
  apply congrArg Spec.map
  apply CommRingCat.hom_ext
  apply RingHom.ext
  intro c
  exact hinj (ConcreteCategory.congr_hom h c)

theorem affineModel_projection :
    letI := φ.toAlgebra
    (specRelativeNormalizationModel φ).inv ≫ (Spec.map (CommRingCat.ofHom φ)).fromNormalization =
      Spec.map (CommRingCat.ofHom (algebraMap R (integralClosure R F))) := by
  letI := φ.toAlgebra
  let N := integralClosure R F
  let f := Spec.map (CommRingCat.ofHom φ)
  let e := specRelativeNormalizationModel φ
  apply affineCancel N.val.toRingHom Subtype.val_injective
  calc
    _ = (f.toNormalization ≫ e.hom) ≫ e.inv ≫ f.fromNormalization := by rw [specRelativeNormalizationModel_generic]
    _ = f := by simp
    _ = _ := by rw [← Spec.map_comp]; rfl

variable {Y : Scheme.{u}} (j : Spec (.of R) ⟶ Y) [IsOpenImmersion j]
  (f : Spec (.of F) ⟶ Y) [QuasiCompact f] [QuasiSeparated f]
  (fac : Spec.map (CommRingCat.ofHom φ) ≫ j = f)

private def chartIso :
    letI := φ.toAlgebra
    Spec (.of (integralClosure R F)) ≅ pullback f.fromNormalization j := by
  let p := Spec.map (CommRingCat.ofHom φ)
  have hp : IsPullback (𝟙 _) p f j := IsPullback.of_horiz_isIso_mono ⟨by simpa using fac.symm⟩
  let e := hp.isoPullback
  exact (specRelativeNormalizationModel φ).symm ≪≫
    (relativeNormalizationSourceIso (pullback.snd f j) p e.symm hp.isoPullback_inv_snd).symm ≪≫
    asIso (f.normalizationPullback j)

private theorem chartIso_snd :
    letI := φ.toAlgebra
    (chartIso φ j f fac).hom ≫ pullback.snd f.fromNormalization j =
      Spec.map (CommRingCat.ofHom (algebraMap R (integralClosure R F))) := by
  letI := φ.toAlgebra
  let p := Spec.map (CommRingCat.ofHom φ)
  have hp : IsPullback (𝟙 _) p f j := IsPullback.of_horiz_isIso_mono ⟨by simpa using fac.symm⟩
  let e := hp.isoPullback
  let a := relativeNormalizationSourceIso (pullback.snd f j) p e.symm hp.isoPullback_inv_snd
  change ((specRelativeNormalizationModel φ).inv ≫ a.inv ≫ f.normalizationPullback j) ≫ _ = _
  rw [Category.assoc, Category.assoc, f.normalizationPullback_snd]
  change (specRelativeNormalizationModel φ).inv ≫
    relativeNormalizationMap p (pullback.snd f j) e.hom hp.isoPullback_hom_snd ≫ (pullback.snd f j).fromNormalization = _
  rw [relativeNormalizationMap_projection, affineModel_projection]

def affineChart :
    letI := φ.toAlgebra
    Spec (.of (integralClosure R F)) ⟶ f.normalization :=
  (chartIso φ j f fac).hom ≫ pullback.fst _ _

instance affineChart_open : IsOpenImmersion (affineChart φ j f fac) := by
  unfold affineChart
  infer_instance

theorem affineChart_over :
    letI := φ.toAlgebra
    affineChart φ j f fac ≫ f.fromNormalization =
      Spec.map (CommRingCat.ofHom (algebraMap R (integralClosure R F))) ≫ j := by
  unfold affineChart
  rw [Category.assoc, pullback.condition, ← Category.assoc, chartIso_snd]

@[reassoc] theorem affineChart_generic :
    letI := φ.toAlgebra
    Spec.map (CommRingCat.ofHom (integralClosure R F).val.toRingHom) ≫
      affineChart φ j f fac = f.toNormalization := by
  letI := φ.toAlgebra
  let p := Spec.map (CommRingCat.ofHom φ)
  have hp : IsPullback (𝟙 _) p f j := IsPullback.of_horiz_isIso_mono ⟨by simpa using fac.symm⟩
  let e := hp.isoPullback
  change Spec.map _ ≫ (specRelativeNormalizationModel φ).inv ≫
    relativeNormalizationMap p (pullback.snd f j) e.hom hp.isoPullback_hom_snd ≫
    f.normalizationPullback j ≫ pullback.fst _ _ = f.toNormalization
  rw [← specRelativeNormalizationModel_generic, Category.assoc, Iso.hom_inv_id_assoc,
    relativeNormalizationMap_generic_assoc, Scheme.Hom.toNormalization_normalizationPullback_fst,
    ← Category.assoc, hp.isoPullback_hom_fst, Category.id_comp]

theorem affineChart_range (x : f.normalization) :
    (∃ z, affineChart φ j f fac z = x) ↔ ∃ y, j y = f.fromNormalization x := by
  change x ∈ Set.range (affineChart φ j f fac) ↔ f.fromNormalization x ∈ Set.range j
  have h : Set.range (affineChart φ j f fac) = Set.range (pullback.fst f.fromNormalization j) := by
    exact (chartIso φ j f fac).hom.surjective.range_comp _
  rw [h, IsOpenImmersion.range_pullbackFst]
  rfl

def fibre (p : PrimeSpectrum R) :
    letI := φ.toAlgebra
    p.asIdeal.primesOver (integralClosure R F) ≃ {x : f.normalization // f.fromNormalization x = j p} :=
  normalizationFiberEquiv f.fromNormalization j (affineChart φ j f fac)
    (affineChart_over φ j f fac) (affineChart_range φ j f fac) p

/-- Lifts of a field-valued point on the affine base are precisely the
ring maps out of its integral closure extending that point. -/
def fieldPointLifts {k : Type u} [Field k] (ρ : R →+* k) :
    letI := φ.toAlgebra
    {ψ : integralClosure R F →+* k // ψ.comp (algebraMap R (integralClosure R F)) = ρ} ≃
      {a : Spec (.of k) ⟶ f.normalization // a ≫ f.fromNormalization = Spec.map (CommRingCat.ofHom ρ) ≫ j} := by
  letI := φ.toAlgebra
  let N := integralClosure R F
  let i := affineChart φ j f fac
  let liftPoint (ψ : N →+* k) := Spec.map (CommRingCat.ofHom ψ) ≫ i
  have base (ψ : N →+* k) : liftPoint ψ ≫ f.fromNormalization =
      Spec.map (CommRingCat.ofHom (ψ.comp (algebraMap R N))) ≫ j := by
    change (Spec.map (CommRingCat.ofHom ψ) ≫ i) ≫ _ = _
    rw [Category.assoc, show i ≫ f.fromNormalization = _ from affineChart_over φ j f fac,
      ← Category.assoc, ← Spec.map_comp]; rfl
  refine Equiv.ofBijective (fun t => ⟨liftPoint t.val, (base t.val).trans (by rw [t.property])⟩) ⟨?_,?_⟩
  · intro a b e
    have eq := (cancel_mono i).mp (congrArg Subtype.val e)
    exact Subtype.ext (congrArg CommRingCat.Hom.hom (Spec.map_injective eq))
  · rintro ⟨a,ha⟩
    have range : Set.range a ⊆ Set.range i := by
      rintro _ ⟨x,rfl⟩
      exact (affineChart_range φ j f fac _).mpr ⟨_,(congrArg (fun g : Spec (.of k) ⟶ Y => g x) ha).symm⟩
    let b := IsOpenImmersion.lift i a range
    have hb : b ≫ i = a := IsOpenImmersion.lift_fac i a range
    obtain ⟨τ,hτ : Spec.map τ = b⟩ := Spec.homEquiv.symm.surjective b
    have hτa : liftPoint τ.hom = a := (congrArg (fun g => g ≫ i) hτ).trans hb
    have e := (base τ.hom).symm.trans ((congrArg (fun g => g ≫ f.fromNormalization) hτa).trans ha)
    exact ⟨⟨τ.hom, congrArg CommRingCat.Hom.hom (Spec.map_injective ((cancel_mono j).mp e))⟩, Subtype.ext hτa⟩

end Katz.NormalizedCurve
