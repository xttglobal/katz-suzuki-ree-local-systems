/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import Ladic.IndEtaleNeighborhoodUniversal

@[expose] public section
open CategoryTheory CategoryTheory.Limits
universe u
namespace Ladic
set_option backward.isDefEq.respectTransparency false

/-- A unique lifting property tested on étale algebras extends to their
filtered colimits. The target map is arbitrary. -/
theorem indEtale_test_maps_bijective (R : Type u) [CommRing R]
    (B C : CommAlgCat.{u} R) (k : B ⟶ C)
    (h : ∀ A : CommAlgCat.{u} R, [Algebra.Etale R A] →
      Function.Bijective (fun f : A ⟶ B => f ≫ k))
    (A : CommAlgCat.{u} R) (hA : IsIndEtale R A) :
    Function.Bijective (fun f : A ⟶ B => f ≫ k) := by
  classical
  obtain ⟨J, hJ, hfiltered, F, hF, ⟨e⟩⟩ := hA
  letI := hJ
  haveI := hfiltered
  haveI := hF
  have hc : Function.Bijective (fun f : colimit F ⟶ B => f ≫ k) := by
    constructor
    · intro f g hfg
      apply colimit.hom_ext
      intro j
      apply (h (F.obj j)).injective
      simpa only [Category.assoc] using congrArg (colimit.ι F j ≫ ·) hfg
    · intro f
      choose g hg using fun j => (h (F.obj j)).surjective (colimit.ι F j ≫ f)
      change ∀ j, g j ≫ k = colimit.ι F j ≫ f at hg
      let c : Cocone F :=
        { pt := B
          ι :=
            { app := g
              naturality := by
                intro i j a
                have hh : F.map a ≫ g j = g i := by
                  apply (h (F.obj i)).injective
                  change (F.map a ≫ g j) ≫ k = g i ≫ k
                  rw [Category.assoc, hg j, hg i, ← Category.assoc, colimit.w F a]
                exact hh.trans (Category.comp_id _).symm } }
      refine ⟨colimit.desc F c, ?_⟩
      apply colimit.hom_ext
      intro j
      rw [← Category.assoc, colimit.ι_desc c j]
      exact hg j
  constructor
  · intro f g hfg
    apply (cancel_epi e.hom).mp
    apply hc.injective
    simpa only [Category.assoc] using congrArg (e.hom ≫ ·) hfg
  · intro f
    obtain ⟨g, hg⟩ := hc.surjective (e.hom ≫ f)
    refine ⟨e.inv ≫ g, ?_⟩
    exact (Category.assoc _ _ _).trans
      ((congrArg (e.inv ≫ ·) hg).trans (e.inv_hom_id_assoc f))

/-- Algebra-map interface for the same test on ind-étale sources. -/
theorem indEtale_test_algHom_bijective (R B C A : Type u)
    [CommRing R] [CommRing B] [CommRing C] [CommRing A]
    [Algebra R B] [Algebra R C] [Algebra R A] (k : B →ₐ[R] C)
    (h : ∀ (T : Type u) [CommRing T] [Algebra R T] [Algebra.Etale R T],
      Function.Bijective (fun f : T →ₐ[R] B => k.comp f))
    (hA : IsIndEtale R A) : Function.Bijective (fun f : A →ₐ[R] B => k.comp f) := by
  have hp (T : CommAlgCat.{u} R) [Algebra.Etale R T] :
      Function.Bijective (fun f : T ⟶ CommAlgCat.of R B => f ≫ CommAlgCat.ofHom k) := by
    constructor
    · intro f g he
      apply CommAlgCat.hom_ext
      exact (h T).injective (congrArg CommAlgCat.Hom.hom he)
    · intro f
      obtain ⟨g, hg⟩ := (h T).surjective f.hom
      exact ⟨CommAlgCat.ofHom g, CommAlgCat.hom_ext hg⟩
  have hh := indEtale_test_maps_bijective R (CommAlgCat.of R B) (CommAlgCat.of R C)
    (CommAlgCat.ofHom k) hp (CommAlgCat.of R A) hA
  constructor
  · intro f g he
    exact congrArg CommAlgCat.Hom.hom
      (hh.injective (a₁ := CommAlgCat.ofHom f) (a₂ := CommAlgCat.ofHom g)
        (CommAlgCat.hom_ext he))
  · intro f
    obtain ⟨g, hg⟩ := hh.surjective (CommAlgCat.ofHom f)
    exact ⟨g.hom, congrArg CommAlgCat.Hom.hom hg⟩

end Ladic
