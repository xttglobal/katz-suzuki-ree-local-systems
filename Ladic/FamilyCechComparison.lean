/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import Ladic.PushoutCechComparison
public import Mathlib.CategoryTheory.Limits.Shapes.FiniteMultiequalizer

@[expose] public section
open CategoryTheory CategoryTheory.Limits
universe u v w
namespace Ladic
set_option backward.isDefEq.respectTransparency false

/-- The finite-family Čech diagram uses all pairwise pushouts. -/
noncomputable def familyCechIndex {C : Type v} [Category.{u} C] [HasPushouts C]
    {K : Type w} {A : C} {B : K → C} (f : ∀ k, A ⟶ B k) :
    MulticospanIndex (MulticospanShape.prod K) C where
  left := B
  right k := pushout (f k.1) (f k.2)
  fst k := pushout.inl (f k.1) (f k.2)
  snd k := pushout.inr (f k.1) (f k.2)

/-- The original covering maps form the augmented Čech cone. -/
noncomputable def familyCechCone {C : Type v} [Category.{u} C] [HasPushouts C]
    {K : Type w} {A : C} {B : K → C} (f : ∀ k, A ⟶ B k) :
    Multifork (familyCechIndex f) :=
  Multifork.ofι _ A f (fun _ => pushout.condition)

/-- A pushout-preserving functor preserves the Čech diagram
up to its canonical overlap comparisons, including both overlap maps. -/
noncomputable def familyCechCone_mapIsLimitEquiv
    {C : Type v} [Category.{u} C] [HasPushouts C]
    {D : Type*} [Category* D] [HasPushouts D]
    {E : Type*} [Category* E] (Q : D ⥤ E) (G : C ⥤ D)
    {K : Type w} {A : C} {B : K → C} (f : ∀ k, A ⟶ B k)
    [∀ k l, PreservesColimit (span (f k) (f l)) G] :
    IsLimit ((G ⋙ Q).mapCone (familyCechCone f)) ≃
      IsLimit (Q.mapCone (familyCechCone (fun k => G.map (f k)))) := by
  let e : (familyCechIndex f).multicospan ⋙ G ⋙ Q ≅
      (familyCechIndex (fun k => G.map (f k))).multicospan ⋙ Q :=
    WalkingMulticospan.functorExt (fun _ => Iso.refl _)
      (fun k => Q.mapIso (PreservesPushout.iso G (f k.1) (f k.2)).symm)
      (fun k => by
        change Q.map (G.map (pushout.inl _ _)) ≫ Q.map _ = 𝟙 _ ≫ Q.map _
        rw [Category.id_comp, ← Q.map_comp]
        exact congrArg Q.map (PreservesPushout.inl_iso_inv G _ _))
      (fun k => by
        change Q.map (G.map (pushout.inr _ _)) ≫ Q.map _ = 𝟙 _ ≫ Q.map _
        rw [Category.id_comp, ← Q.map_comp]
        exact congrArg Q.map (PreservesPushout.inr_iso_inv G _ _))
  refine IsLimit.equivOfNatIsoOfIso e _ _ (Cone.ext (Iso.refl _) ?_)
  rintro (k | k)
  · simp [e, familyCechCone, familyCechIndex]
  · symm
    change 𝟙 _ ≫ Q.map (G.map (f k.1) ≫ pushout.inl _ _) =
      Q.map (G.map (f k.1 ≫ pushout.inl _ _)) ≫
        Q.map (PreservesPushout.iso G (f k.1) (f k.2)).inv
    rw [Category.id_comp, G.map_comp, ← Q.map_comp, Category.assoc,
      PreservesPushout.inl_iso_inv]

/-- Čech descent is invariant under commuting isomorphisms of a whole family. -/
noncomputable def familyCechCone_isoIsLimitEquiv
    {C : Type v} [Category.{u} C] [HasPushouts C]
    {D : Type*} [Category* D] (Q : C ⥤ D)
    {K : Type w} {A A' : C} {B B' : K → C}
    (f : ∀ k, A ⟶ B k) (f' : ∀ k, A' ⟶ B' k)
    (eA : A ≅ A') (eB : ∀ k, B k ≅ B' k)
    (h : ∀ k, eA.hom ≫ f' k = f k ≫ (eB k).hom) :
    IsLimit (Q.mapCone (familyCechCone f)) ≃
      IsLimit (Q.mapCone (familyCechCone f')) := by
  let eP (k : K × K) := asIso (pushout.map (f k.1) (f k.2) (f' k.1) (f' k.2)
    (eB k.1).hom (eB k.2).hom eA.hom (h k.1).symm (h k.2).symm)
  let e : (familyCechIndex f).multicospan ⋙ Q ≅
      (familyCechIndex f').multicospan ⋙ Q :=
    WalkingMulticospan.functorExt (fun k => Q.mapIso (eB k)) (fun k => Q.mapIso (eP k))
      (fun k => by
        change Q.map _ ≫ Q.map _ = Q.map _ ≫ Q.map _
        rw [← Q.map_comp, ← Q.map_comp]
        congr 1
        simp [eP, familyCechIndex, MulticospanShape.prod])
      (fun k => by
        change Q.map _ ≫ Q.map _ = Q.map _ ≫ Q.map _
        rw [← Q.map_comp, ← Q.map_comp]
        congr 1
        simp [eP, familyCechIndex, MulticospanShape.prod])
  refine IsLimit.equivOfNatIsoOfIso e _ _ (Cone.ext (Q.mapIso eA) ?_)
  rintro (k | k)
  · symm
    change Q.map eA.hom ≫ Q.map (f' k) = Q.map (f k) ≫ Q.map (eB k).hom
    simpa only [← Q.map_comp] using congrArg Q.map (h k)
  · symm
    change Q.map eA.hom ≫ Q.map (f' k.1 ≫ pushout.inl _ _) =
      Q.map (f k.1 ≫ pushout.inl _ _) ≫ Q.map (eP k).hom
    rw [← Q.map_comp, ← Q.map_comp]
    congr 1
    simp [eP]
    rw [← Category.assoc, h, Category.assoc]

end Ladic
