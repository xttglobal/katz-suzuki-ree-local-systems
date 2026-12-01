/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import Ladic.CommAlgSpecReflection
public import Mathlib.AlgebraicGeometry.Morphisms.Etale

@[expose] public section
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry AlgebraicGeometry.Scheme
universe u
namespace Ladic
set_option backward.isDefEq.respectTransparency false

/-- A finite affine Zariski cover of a filtered algebra colimit descends
to one stage, with scalar-compatible pushout squares. -/
theorem commAlg_finite_zariskiCover_descends (R : Type u) [CommRing R]
    {J : Type u} [SmallCategory J] [IsFiltered J]
    (F : J ⥤ CommAlgCat.{u} R) (c : Cocone F) (hc : IsColimit c)
    {K : Type u} [Finite K] (T : K → CommAlgCat.{u} R) (g : ∀ k, c.pt ⟶ T k)
    (hcover : Presieve.ofArrows
      (fun k => Spec (.of (T k)))
      (fun k => Spec.map (CommRingCat.ofHom (g k).hom.toRingHom)) ∈
        zariskiPrecoverage (Spec (.of c.pt))) :
    ∃ (i : J) (A : K → CommAlgCat.{u} R) (q : ∀ k, F.obj i ⟶ A k)
      (t : ∀ k, A k ⟶ T k),
      (Presieve.ofArrows (fun k => Spec (.of (A k)))
        (fun k => Spec.map (CommRingCat.ofHom (q k).hom.toRingHom)) ∈
          zariskiPrecoverage (Spec (.of (F.obj i)))) ∧
      ∀ k, IsPushout (c.ι.app i) (q k) (g k) (t k) := by
  let D := (F ⋙ forget₂ (CommAlgCat R) CommRingCat).op ⋙ Scheme.Spec
  let d := Scheme.Spec.mapCone ((forget₂ (CommAlgCat R) CommRingCat).mapCocone c).op
  have hd : IsLimit d := isLimitOfPreserves Scheme.Spec
    (isColimitOfPreserves (forget₂ (CommAlgCat R) CommRingCat) hc).op
  haveI (i : Jᵒᵖ) : IsAffine (D.obj i) := inferInstanceAs
    (IsAffine (Spec (.of (F.obj i.unop))))
  haveI {i j : Jᵒᵖ} (f : i ⟶ j) : IsAffineHom (D.map f) := by infer_instance
  have hh := (ofArrows_mem_precoverage_iff _).mp hcover
  let U : (Spec (.of c.pt)).OpenCover := Cover.mkOfCovers K
    (fun k => Spec (.of (T k)))
    (fun k => Spec.map (CommRingCat.ofHom (g k).hom.toRingHom))
    (fun x => by simpa only [Set.mem_range] using hh.1 x) hh.2
  haveI (k : U.I₀) : IsAffine (U.X k) := inferInstanceAs (IsAffine (Spec (.of (T k))))
  haveI : Finite U.I₀ := inferInstanceAs (Finite K)
  obtain ⟨i, A₀, q₀, hq₀, t₀, hp⟩ :=
    Scheme.OpenCover.exists_of_isCofiltered_of_finite D d hd U
  let p (k : K) : CommRingCat.of (F.obj i.unop) ⟶ A₀ k :=
    (Scheme.Spec.preimage (q₀ k)).unop
  letI (k : K) : Algebra (F.obj i.unop) (A₀ k) := (p k).hom.toAlgebra
  letI (k : K) : Algebra R (A₀ k) := Algebra.compHom (A₀ k) (algebraMap R (F.obj i.unop))
  let A (k : K) : CommAlgCat R := .of R (A₀ k)
  let q (k : K) : F.obj i.unop ⟶ A k := CommAlgCat.ofHom
    { (p k).hom with commutes' := fun _ => rfl }
  have hq (k : K) : Spec.map (CommRingCat.ofHom (q k).hom.toRingHom) = q₀ k :=
    Scheme.Spec.map_preimage (q₀ k)
  have hw (k : K) : t₀ k ≫ ((commAlgSpecOver R).obj (.op (A k))).hom =
      ((commAlgSpecOver R).obj (.op (T k))).hom := by
    change t₀ k ≫ Spec.map (CommRingCat.ofHom (algebraMap R (A₀ k))) =
      Spec.map (CommRingCat.ofHom (algebraMap R (T k)))
    have hs : Spec.map (CommRingCat.ofHom (algebraMap R (A₀ k))) =
        q₀ k ≫ Spec.map (CommRingCat.ofHom (algebraMap R (F.obj i.unop))) := by
      rw [← hq k, ← Spec.map_comp]
      rfl
    rw [hs, ← Category.assoc, (hp k).w, Category.assoc]
    change Spec.map (CommRingCat.ofHom (g k).hom.toRingHom) ≫
      (Spec.map (CommRingCat.ofHom (c.ι.app i.unop).hom.toRingHom) ≫
        Spec.map (CommRingCat.ofHom (algebraMap R (F.obj i.unop)))) = _
    rw [← Spec.map_comp, ← Spec.map_comp]
    congr 1
    apply CommRingCat.hom_ext
    exact (congrArg ((g k).hom.toRingHom.comp)
      (c.ι.app i.unop).hom.comp_algebraMap).trans (g k).hom.comp_algebraMap
  let t (k : K) : A k ⟶ T k := commAlgHomOfSpec R (A := A k) (B := T k) (t₀ k) (hw k)
  refine ⟨i.unop, A, q, t, ?_, fun k => ?_⟩
  · change Presieve.ofArrows (fun k => Spec (A₀ k))
      (fun k => Spec.map (CommRingCat.ofHom (q k).hom.toRingHom)) ∈
        zariskiPrecoverage (D.obj i)
    simp_rw [hq]
    exact hq₀
  · apply commAlg_isPushout_of_spec R
    have ht : Spec.map (CommRingCat.ofHom (t k).hom.toRingHom) = t₀ k :=
      commAlgHomOfSpec_map R (A := A k) (B := T k) (t₀ k) (hw k)
    change IsPullback (Spec.map (CommRingCat.ofHom (t k).hom.toRingHom))
      (Spec.map (CommRingCat.ofHom (g k).hom.toRingHom))
      (Spec.map (CommRingCat.ofHom (q k).hom.toRingHom))
      (Spec.map (CommRingCat.ofHom (c.ι.app i.unop).hom.toRingHom))
    rw [ht, hq]
    exact hp k

end Ladic
