/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import Mathlib.CategoryTheory.Presentable.Finite
public import Mathlib.CategoryTheory.Functor.KanExtension.Adjunction

@[expose] public section
open CategoryTheory CategoryTheory.Limits
universe w
namespace Ladic
set_option backward.isDefEq.respectTransparency false

/-- A pointwise left Kan extension along finitely presentable objects
preserves small filtered colimit cocones. -/
noncomputable def pointwiseLeftKan_isColimit_of_finitelyPresentable
    {C D H : Type*} [Category* C] [Category* D] [Category* H]
    (L : C ⥤ D) (P : C ⥤ H) (Q : D ⥤ H) (α : P ⟶ L ⋙ Q)
    (hQ : (Functor.LeftExtension.mk Q α).IsPointwiseLeftKanExtension)
    [∀ X, IsFinitelyPresentable.{w} (L.obj X)]
    {J : Type w} [SmallCategory J] [IsFiltered J]
    {F : J ⥤ D} (c : Cocone F) (hc : IsColimit c) :
    IsColimit (Q.mapCocone c) := by
  classical
  have hind (s : Cocone (F ⋙ Q)) (X : C) {i j : J}
      (f : L.obj X ⟶ F.obj i) (g : L.obj X ⟶ F.obj j)
      (h : f ≫ c.ι.app i = g ≫ c.ι.app j) :
      α.app X ≫ Q.map f ≫ s.ι.app i = α.app X ≫ Q.map g ≫ s.ι.app j := by
    obtain ⟨k, u, v, huv⟩ := IsFinitelyPresentable.exists_eq_of_isColimit hc f g h
    have ht {i k : J} (u : i ⟶ k) (f : L.obj X ⟶ F.obj i) :
        α.app X ≫ Q.map (f ≫ F.map u) ≫ s.ι.app k =
          α.app X ≫ Q.map f ≫ s.ι.app i := by
      rw [Q.map_comp]
      simp only [Category.assoc]
      rw [show Q.map (F.map u) ≫ s.ι.app k = s.ι.app i from s.w u]
    exact (ht u f).symm.trans ((congrArg
      (fun a => α.app X ≫ Q.map a ≫ s.ι.app k) huv).trans (ht v g))
  choose j f hf using fun N : CostructuredArrow L c.pt =>
    IsFinitelyPresentable.exists_hom_of_isColimit hc N.hom
  have hn {X Y : C} (k : X ⟶ Y) {Z : D} (g : L.obj Y ⟶ Z) :
      P.map k ≫ α.app Y ≫ Q.map g = α.app X ≫ Q.map (L.map k ≫ g) := by
    rw [← Category.assoc, α.naturality]
    simp only [Functor.comp_map, Q.map_comp, Category.assoc]
  let t (s : Cocone (F ⋙ Q)) : Cocone (CostructuredArrow.proj L c.pt ⋙ P) :=
    { pt := s.pt
      ι :=
        { app N := α.app N.left ≫ Q.map (f N) ≫ s.ι.app (j N)
          naturality N M k := by
            change P.map k.left ≫ (α.app M.left ≫ Q.map (f M) ≫ s.ι.app (j M)) =
              (α.app N.left ≫ Q.map (f N) ≫ s.ι.app (j N)) ≫ 𝟙 s.pt
            calc
              _ = α.app N.left ≫ Q.map (L.map k.left ≫ f M) ≫ s.ι.app (j M) := by
                simpa only [Category.assoc] using
                  congrArg (fun a => a ≫ s.ι.app (j M)) (hn k.left (f M))
              _ = _ := (hind s N.left (i := j M) (j := j N)
                (L.map k.left ≫ f M) (f N)
                ((Category.assoc _ _ _).trans
                  ((congrArg (L.map k.left ≫ ·) (hf M)).trans
                    ((CostructuredArrow.w k).trans (hf N).symm)))).trans
                      (Category.comp_id _).symm } }
  refine
    { desc := fun s => (hQ c.pt).desc (t s)
      fac := ?_
      uniq := ?_ }
  · intro s i
    apply (hQ (F.obj i)).hom_ext
    intro N
    let M : CostructuredArrow L c.pt := .mk (N.hom ≫ c.ι.app i)
    change (α.app N.left ≫ Q.map N.hom) ≫
      (Q.map (c.ι.app i) ≫ (hQ c.pt).desc (t s)) =
        (α.app N.left ≫ Q.map N.hom) ≫ s.ι.app i
    calc
      _ = (t s).ι.app M := by
        have h := (hQ c.pt).fac (t s) M
        change (α.app N.left ≫ Q.map (N.hom ≫ c.ι.app i)) ≫
          (hQ c.pt).desc (t s) = (t s).ι.app M at h
        simpa only [Q.map_comp, Category.assoc] using h
      _ = _ := by
        change α.app N.left ≫ Q.map (f M) ≫ s.ι.app (j M) =
          (α.app N.left ≫ Q.map N.hom) ≫ s.ι.app i
        simpa only [Category.assoc] using hind s N.left (f M) N.hom (hf M)
  · intro s m hm
    apply (hQ c.pt).hom_ext
    intro N
    change (α.app N.left ≫ Q.map N.hom) ≫ m =
      (α.app N.left ≫ Q.map N.hom) ≫ (hQ c.pt).desc (t s)
    calc
      _ = (t s).ι.app N := by
        change (α.app N.left ≫ Q.map N.hom) ≫ m =
          α.app N.left ≫ Q.map (f N) ≫ s.ι.app (j N)
        rw [← hf N, Q.map_comp]
        simp only [Category.assoc]
        rw [show Q.map (c.ι.app (j N)) ≫ m = s.ι.app (j N) from hm (j N)]
      _ = _ := ((hQ c.pt).fac (t s) N).symm

end Ladic
