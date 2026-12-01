/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import Mathlib.RingTheory.Flat.EquationalCriterion
public import Mathlib.RingTheory.RingHom.Flat
public import Mathlib.Algebra.Category.Ring.FilteredColimits
public import Mathlib.CategoryTheory.Limits.ConcreteCategory.Basic

@[expose] public section
open CategoryTheory CategoryTheory.Limits
universe u
namespace Ladic
set_option backward.isDefEq.respectTransparency false

/-- The equational criterion stated directly for a ring homomorphism. -/
theorem ringHom_flat_iff_relations {R S : Type*} [CommRing R] [CommRing S] (f : R →+* S) :
    f.Flat ↔ ∀ {l : ℕ} {a : Fin l → R} {x : Fin l → S},
      ∑ i, f (a i) * x i = 0 →
      ∃ (k : ℕ) (b : Fin l → Fin k → R) (y : Fin k → S),
        (∀ i, x i = ∑ j, f (b i j) * y j) ∧ (∀ j, ∑ i, a i * b i j = 0) := by
  letI : Algebra R S := f.toAlgebra
  change Module.Flat R S ↔ _
  simpa only [Module.IsTrivialRelation, Algebra.smul_def, RingHom.algebraMap_toAlgebra] using
    (Module.Flat.iff_forall_isTrivialRelation (R := R) (M := S))

variable {J : Type u} [SmallCategory J] [IsFiltered J]

/-- Finitely many elements of a filtered ring colimit have representatives at one stage. -/
theorem ringColimit_finite_representatives (F : J ⥤ CommRingCat.{u})
    (c : Cocone F) (hc : IsColimit c) {ι : Type*} [Fintype ι] (x : ι → c.pt) :
    ∃ j, ∃ y : ι → F.obj j, ∀ i, c.ι.app j (y i) = x i := by
  classical
  choose j y hy using fun i => Concrete.isColimit_exists_rep F hc (x i)
  obtain ⟨k, hk⟩ := IsFiltered.sup_objs_exists (Finset.univ.image j)
  let a (i : ι) : j i ⟶ k := (hk (Finset.mem_image_of_mem j (Finset.mem_univ i))).some
  refine ⟨k, fun i => F.map (a i) (y i), fun i => ?_⟩
  exact (ConcreteCategory.congr_hom (c.w (a i)) (y i)).trans (hy i)

/-- Flat ring maps remain flat under filtered colimits, allowing both rings to vary. -/
theorem flat_ring_colimit {F G : J ⥤ CommRingCat.{u}} (α : F ⟶ G)
    (c : Cocone F) (d : Cocone G) (hc : IsColimit c) (hd : IsColimit d)
    (φ : c.pt ⟶ d.pt) (hφ : ∀ j, α.app j ≫ d.ι.app j = c.ι.app j ≫ φ)
    (hflat : ∀ j, (α.app j).hom.Flat) : φ.hom.Flat := by
  classical
  apply (ringHom_flat_iff_relations φ.hom).mpr
  intro l a x hx
  obtain ⟨i, a₀, ha₀⟩ := ringColimit_finite_representatives F c hc a
  obtain ⟨j, x₀, hx₀⟩ := ringColimit_finite_representatives G d hd x
  let k := IsFiltered.max i j
  let a₁ (n : Fin l) : F.obj k := F.map (IsFiltered.leftToMax i j) (a₀ n)
  let x₁ (n : Fin l) : G.obj k := G.map (IsFiltered.rightToMax i j) (x₀ n)
  have ha₁ (n) : c.ι.app k (a₁ n) = a n :=
    (ConcreteCategory.congr_hom (c.w (IsFiltered.leftToMax i j)) (a₀ n)).trans (ha₀ n)
  have hx₁ (n) : d.ι.app k (x₁ n) = x n :=
    (ConcreteCategory.congr_hom (d.w (IsFiltered.rightToMax i j)) (x₀ n)).trans (hx₀ n)
  have hsquare (j) (r : F.obj j) : d.ι.app j (α.app j r) = φ (c.ι.app j r) :=
    ConcreteCategory.congr_hom (hφ j) r
  have hz : d.ι.app k (∑ n, α.app k (a₁ n) * x₁ n) = d.ι.app k 0 := by
    simpa only [map_sum, map_mul, hsquare, ha₁, hx₁, map_zero] using hx
  obtain ⟨k', t, t', ht⟩ := Concrete.isColimit_exists_of_rep_eq G hd _ _ hz
  let a₂ (n : Fin l) : F.obj k' := F.map t (a₁ n)
  let x₂ (n : Fin l) : G.obj k' := G.map t (x₁ n)
  have hn (r : F.obj k) : G.map t (α.app k r) = α.app k' (F.map t r) :=
    (ConcreteCategory.congr_hom (α.naturality t) r).symm
  have hrel : ∑ n, α.app k' (a₂ n) * x₂ n = 0 := by
    simpa only [map_sum, map_mul, hn, map_zero] using ht
  obtain ⟨m, b, y, hxy, hab⟩ := (ringHom_flat_iff_relations (α.app k').hom).mp
    (hflat k') hrel
  have ha₂ (n) : c.ι.app k' (a₂ n) = a n :=
    (ConcreteCategory.congr_hom (c.w t) (a₁ n)).trans (ha₁ n)
  have hx₂ (n) : d.ι.app k' (x₂ n) = x n :=
    (ConcreteCategory.congr_hom (d.w t) (x₁ n)).trans (hx₁ n)
  refine ⟨m, fun n q => c.ι.app k' (b n q), fun q => d.ι.app k' (y q), ?_, ?_⟩
  · intro n
    simpa only [map_sum, map_mul, hsquare, hx₂] using congrArg (d.ι.app k') (hxy n)
  · intro q
    simpa only [map_sum, map_mul, ha₂, map_zero] using congrArg (c.ι.app k') (hab q)

end Ladic
