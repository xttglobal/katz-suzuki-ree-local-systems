/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import Ladic.EtaleKanFiniteZariski
public import Ladic.SheafMultifork
public import Ladic.EtaleKanSheafCover

@[expose] public section
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry AlgebraicGeometry.Scheme
universe u
namespace Ladic
set_option backward.isDefEq.respectTransparency false

/-- The overlap of two étale maps over an étale base algebra is étale over R. -/
theorem etale_pushout_pair (R : Type u) [CommRing R]
    {A B C : CommAlgCat.{u} R} (f : A ⟶ B) (g : A ⟶ C)
    (hB : Algebra.Etale R B) (hg : g.hom.toRingHom.Etale) :
    Algebra.Etale R (pushout f g : CommAlgCat R) := by
  have hp := (forget₂ (CommAlgCat R) CommRingCat).map_isPushout
    (IsPushout.of_hasPushout f g)
  haveI : (RingHom.toMorphismProperty @RingHom.Etale).IsStableUnderCobaseChange :=
    RingHom.isStableUnderCobaseChange_toMorphismProperty_iff.mpr
      RingHom.Etale.isStableUnderBaseChange
  have ht : (pushout.inl f g).hom.toRingHom.Etale :=
    MorphismProperty.of_isPushout (P := RingHom.toMorphismProperty @RingHom.Etale) hp hg
  have hh := RingHom.Etale.stableUnderComposition (algebraMap R B)
    (pushout.inl f g).hom.toRingHom (RingHom.etale_algebraMap.mpr hB) ht
  rw [AlgHom.toRingHom_eq_coe, AlgHom.comp_algebraMap] at hh
  exact RingHom.etale_algebraMap.mp hh

/-- A small étale sheaf supplies the classical Zariski family cone of
its affine presheaf extension, with all overlap maps. -/
noncomputable def etaleKan_classical_zariski_isLimit
    (R : Type u) [CommRing R]
    (S : Sheaf (smallEtaleTopology (Spec (.of R))) (Type (u + 1)))
    (A : CommAlgCat.{u} R) (hA : Algebra.Etale R A)
    {K : Type u} (B : K → CommAlgCat.{u} R) (hB : ∀ k, Algebra.Etale R (B k))
    (q : ∀ k, A ⟶ B k)
    (hcover : Presieve.ofArrows (fun k => Spec (.of (B k)))
      (fun k => Spec.map (CommRingCat.ofHom (q k).hom.toRingHom)) ∈
        zariskiPrecoverage (Spec (.of A))) :
    IsLimit (((etaleAlgebraInclusion R).leftKanExtension (etaleAffinePresheaf R S)).mapCone
      (familyCechCone q)) := by
  let X : EtaleAlgebra R := ⟨A, hA⟩
  let Y (k : K) : EtaleAlgebra R := ⟨B k, hB k⟩
  let Z (k : K × K) : EtaleAlgebra R :=
    ⟨pushout (q k.1) (q k.2), etale_pushout_pair R _ _ (hB k.1)
      ((commAlg_zariskiCover_etale R hA B q hcover k.2).2)⟩
  let qE (k : K) : X ⟶ Y k := ObjectProperty.homMk (q k)
  let I : MulticospanIndex (MulticospanShape.prod K) (EtaleAlgebra R) :=
    { left := Y, right := Z,
      fst := fun k => ObjectProperty.homMk (pushout.inl (q k.1) (q k.2)),
      snd := fun k => ObjectProperty.homMk (pushout.inr (q k.1) (q k.2)) }
  let d : Multifork I := Multifork.ofι I X qE
    (fun k => ObjectProperty.hom_ext _ (pushout.condition (f := q k.1) (g := q k.2)))
  let E := etaleAlgebraSpec R
  have hp (k : K × K) : IsPullback (E.map (I.fst k).op) (E.map (I.snd k).op)
      (E.map (qE k.1).op) (E.map (qE k.2).op) :=
    (etaleAlgebraSpec_isPullback R (qE k.1) (qE k.2) (I.fst k) (I.snd k)
      (IsPushout.of_hasPushout (q k.1) (q k.2))).flip
  have hcov : Sieve.ofArrows (fun k => E.obj (.op (Y k)))
      (fun k => E.map (qE k).op) ∈ smallEtaleTopology _ (E.obj (.op X)) := by
    apply (ofArrows_mem_smallEtaleTopology_iff _).mpr
    apply Set.eq_univ_of_forall
    intro x
    obtain ⟨k, hk⟩ := ((ofArrows_mem_precoverage_iff _).mp hcover).1 x
    exact Set.mem_iUnion.mpr ⟨k, hk⟩
  have hs := ((isSheaf_iff_isSheaf_of_type _ _).mp S.property).isSheafFor _ hcov
  have hP : IsLimit ((etaleAffinePresheaf R S).mapCone d) :=
    sheaf_multifork_isLimit S.obj (I.multicospan ⋙ E.rightOp) (E.rightOp.mapCone d) hp hs
  let η := (etaleAlgebraInclusion R).leftKanExtensionUnit (etaleAffinePresheaf R S)
  haveI (T : EtaleAlgebra R) : IsIso (η.app T) := etaleKanUnit_isIso R _ T
  let e : etaleAffinePresheaf R S ≅ etaleAlgebraInclusion R ⋙
      (etaleAlgebraInclusion R).leftKanExtension (etaleAffinePresheaf R S) :=
    NatIso.ofComponents (fun T => asIso (η.app T)) (fun f => η.naturality f)
  have ht := IsLimit.mapConeEquiv e hP
  let Q := (etaleAlgebraInclusion R).leftKanExtension (etaleAffinePresheaf R S)
  let w : I.multicospan ⋙ etaleAlgebraInclusion R ⋙ Q ≅
      (familyCechIndex q).multicospan ⋙ Q :=
    WalkingMulticospan.functorExt (fun _ => Iso.refl _) (fun _ => Iso.refl _)
      (fun _ => by simp only [Iso.refl_hom, Category.comp_id, Category.id_comp]; rfl)
      (fun _ => by simp only [Iso.refl_hom, Category.comp_id, Category.id_comp]; rfl)
  refine IsLimit.equivOfNatIsoOfIso w _ (Q.mapCone (familyCechCone q))
    (Cone.ext (Iso.refl _) ?_) ht
  rintro (k | k)
  · change Q.map (q k) ≫ 𝟙 _ = 𝟙 _ ≫ Q.map (q k)
    simp
  · change Q.map (q k.1 ≫ pushout.inl _ _) ≫ 𝟙 _ =
      𝟙 _ ≫ Q.map (q k.1 ≫ pushout.inl _ _)
    simp

/-- The affine extension of an étale sheaf satisfies the full finite
affine Zariski covering limit, with no classical-family hypothesis. -/
noncomputable def etaleKan_finite_zariski_isLimit
    (R : Type u) [CommRing R]
    (S : Sheaf (smallEtaleTopology (Spec (.of R))) (Type (u + 1)))
    {J : Type u} [SmallCategory J] [IsFiltered J]
    (F : J ⥤ CommAlgCat.{u} R) (hF : ∀ j, Algebra.Etale R (F.obj j))
    (c : Cocone F) (hc : IsColimit c)
    {K : Type u} [Finite K] (T : K → CommAlgCat.{u} R) (g : ∀ k, c.pt ⟶ T k)
    (hcover : Presieve.ofArrows (fun k => Spec (.of (T k)))
      (fun k => Spec.map (CommRingCat.ofHom (g k).hom.toRingHom)) ∈
        zariskiPrecoverage (Spec (.of c.pt))) :
    IsLimit (((etaleAlgebraInclusion R).leftKanExtension (etaleAffinePresheaf R S)).mapCone
      (familyCechCone g)) :=
  etaleKan_finite_zariskiCover_from_classical R (etaleAffinePresheaf R S) F hF c hc T g hcover
    (fun A hA B hB q hq => etaleKan_classical_zariski_isLimit R S A hA B hB q hq)

/-- The finite affine Zariski covering theorem on an ind-étale algebra,
with its filtered presentation supplied by ind-étaleness. -/
noncomputable def etaleKan_indEtale_finite_zariski_isLimit
    (R : Type u) [CommRing R]
    (S : Sheaf (smallEtaleTopology (Spec (.of R))) (Type (u + 1)))
    (B : CommAlgCat.{u} R) (hB : IsIndEtale R B)
    {K : Type u} [Finite K] (T : K → CommAlgCat.{u} R) (g : ∀ k, B ⟶ T k)
    (hcover : Presieve.ofArrows (fun k => Spec (.of (T k)))
      (fun k => Spec.map (CommRingCat.ofHom (g k).hom.toRingHom)) ∈
        zariskiPrecoverage (Spec (.of B))) :
    IsLimit (((etaleAlgebraInclusion R).leftKanExtension (etaleAffinePresheaf R S)).mapCone
      (familyCechCone g)) := by
  apply Classical.choice
  obtain ⟨J, hJ, hf, F, hF, ⟨e⟩⟩ := hB
  letI := hJ
  haveI := hf
  exact ⟨etaleKan_finite_zariski_isLimit R S F hF
    ((colimit.cocone F).extend e.hom)
    (IsColimit.extendIso e.hom (colimit.isColimit F)) T g hcover⟩

end Ladic
