/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import Ladic.AbelianSheafTorsor
public import Mathlib.CategoryTheory.Sites.Subsheaf
public import Mathlib.CategoryTheory.Sites.EpiMono
public import Mathlib.CategoryTheory.Sites.Abelian
public import Mathlib.CategoryTheory.Sites.LeftExact
public import Mathlib.Algebra.Category.Grp.AB
public import Mathlib.Algebra.Homology.ShortComplex.Ab
public import Mathlib.CategoryTheory.Limits.Preserves.Shapes.Kernels

/-! Fibers of an epimorphism in a short exact sequence of abelian
sheaves are locally nonempty torsors for its kernel. This is the fiber
construction in the proof of Stacks 03AG, Lemma 21.4.3. -/

@[expose] public noncomputable section
open CategoryTheory CategoryTheory.Limits Opposite
universe u v
namespace Ladic
variable {C : Type u} [Category.{v} C] {J : GrothendieckTopology C}
  (S : ShortComplex (Sheaf J Ab.{max u v})) (hS : S.ShortExact)

include hS in
private theorem shortExactSheaf_sections_exact (U : Cᵒᵖ) :
    Function.Exact (S.f.hom.app U) (S.g.hom.app U) := by
  let E : Sheaf J Ab.{max u v} ⥤ Ab.{max u v} :=
    sheafToPresheaf J Ab.{max u v} ⋙ (evaluation Cᵒᵖ Ab.{max u v}).obj U
  have h := hS.exact.map_of_mono_of_preservesKernel E hS.mono_f inferInstance
  rw [ShortComplex.ab_exact_iff_function_exact] at h
  exact h

include hS in
private theorem shortExactSheaf_sections_injective (U : Cᵒᵖ) :
    Function.Injective (S.f.hom.app U) := by
  let E : Sheaf J Ab.{max u v} ⥤ Ab.{max u v} :=
    sheafToPresheaf J Ab.{max u v} ⋙ (evaluation Cᵒᵖ Ab.{max u v}).obj U
  letI : Mono S.f := hS.mono_f
  haveI : Mono (E.map S.f) := inferInstance
  exact (AddCommGrpCat.mono_iff_injective (E.map S.f)).mp inferInstance

variable (q : ∀ U : Cᵒᵖ, S.X₃.obj.obj U)
  (hq : ∀ {U V : Cᵒᵖ} (f : U ⟶ V), S.X₃.obj.map f (q U) = q V)

/-- The fiber over the specified compatible family of sections. -/
def shortExactSheafFiberSubfunctor : Subfunctor (S.X₂.obj ⋙ forget Ab.{max u v}) where
  obj U := {a | S.g.hom.app U a = q U}
  map {U V} f {a} ha := by
    change S.g.hom.app V (S.X₂.obj.map f a) = q V
    calc
      S.g.hom.app V (S.X₂.obj.map f a) = S.X₃.obj.map f (S.g.hom.app U a) :=
        ConcreteCategory.congr_hom (S.g.hom.naturality f) a
      _ = q V := by rw [ha]; exact hq f

/-- The fiber satisfies descent because equality of its images can be
checked locally in the quotient sheaf. -/
def shortExactSheafFiber : Sheaf J (Type (max u v)) := by
  let P := shortExactSheafFiberSubfunctor S q hq
  refine ⟨P.toFunctor, ?_⟩
  rw [isSheaf_iff_isSheaf_of_type]
  have hI : Presieve.IsSheaf J (S.X₂.obj ⋙ forget Ab.{max u v}) :=
    (isSheaf_iff_isSheaf_of_type J _).mp
      ((sheafCompose J (forget Ab.{max u v})).obj S.X₂).property
  have hQ : Presieve.IsSheaf J (S.X₃.obj ⋙ forget Ab.{max u v}) :=
    (isSheaf_iff_isSheaf_of_type J _).mp
      ((sheafCompose J (forget Ab.{max u v})).obj S.X₃).property
  apply (Subfunctor.isSheaf_iff P hI).mpr
  intro U a ha
  change S.g.hom.app U a = q U
  apply (hQ _ ha).isSeparatedFor.ext
  intro V f hf
  change S.X₃.obj.map f.op (S.g.hom.app U a) = S.X₃.obj.map f.op (q U)
  calc
    S.X₃.obj.map f.op (S.g.hom.app U a) = S.g.hom.app (op V) (S.X₂.obj.map f.op a) :=
      (ConcreteCategory.congr_hom (S.g.hom.naturality f.op) a).symm
    _ = q (op V) := hf
    _ = S.X₃.obj.map f.op (q U) := (hq f.op).symm

/-- Translation in the injective or extension sheaf restricts to the
fiber precisely because the acting sheaf is the kernel. -/
def shortExactSheafFiberAct {U : Cᵒᵖ} (a : S.X₁.obj.obj U)
    (p : (shortExactSheafFiber S q hq).obj.obj U) :
    (shortExactSheafFiber S q hq).obj.obj U := by
  change {b : S.X₂.obj.obj U // S.g.hom.app U b = q U} at p ⊢
  refine ⟨S.f.hom.app U a + p.val, ?_⟩
  change (S.g.hom.app U).hom (S.f.hom.app U a + p.val) = q U
  have hz : (S.g.hom.app U).hom (S.f.hom.app U a) = 0 :=
    ConcreteCategory.congr_hom (congrArg (fun f => f.hom.app U) S.zero) a
  calc
    _ = (S.g.hom.app U).hom (S.f.hom.app U a) + (S.g.hom.app U).hom p.val :=
      (S.g.hom.app U).hom.map_add _ _
    _ = 0 + q U := congrArg₂ (fun b c => b + c) hz p.property
    _ = q U := zero_add _

/-- The fiber torsor. Global sections of the fiber are; its local sections
are proved from the quotient epimorphism. -/
def shortExactSheafFiberTorsor : AbelianSheafTorsor S.X₁ where
  carrier := shortExactSheafFiber S q hq
  act := shortExactSheafFiberAct S q hq
  zero_act {U} p := by
    change {b : S.X₂.obj.obj U // S.g.hom.app U b = q U} at p
    apply Subtype.ext
    change S.f.hom.app _ 0 + p.val = p.val
    rw [map_zero, zero_add]
  add_act {U} a b p := by
    change {c : S.X₂.obj.obj U // S.g.hom.app U c = q U} at p
    apply Subtype.ext
    change S.f.hom.app _ (a + b) + p.val =
      S.f.hom.app _ a + (S.f.hom.app _ b + p.val)
    rw [map_add, add_assoc]
  act_naturality {U V} f a p := by
    change {b : S.X₂.obj.obj U // S.g.hom.app U b = q U} at p
    apply Subtype.ext
    change S.X₂.obj.map f (S.f.hom.app _ a + p.val) =
      S.f.hom.app _ (S.X₁.obj.map f a) + S.X₂.obj.map f p.val
    rw [map_add]
    exact congrArg (fun z => z + S.X₂.obj.map f p.val)
      (ConcreteCategory.congr_hom (S.f.hom.naturality f) a).symm
  existsUnique_act {U} p r := by
    change {b : S.X₂.obj.obj U // S.g.hom.app U b = q U} at p r
    have hd : (S.g.hom.app U).hom (r.val - p.val) = 0 := by
      rw [map_sub, r.property, p.property, sub_self]
    obtain ⟨a, ha⟩ := (shortExactSheaf_sections_exact S hS U (r.val - p.val)).mp hd
    refine ⟨a, ?_, ?_⟩
    · apply Subtype.ext
      change S.f.hom.app U a + p.val = r.val
      rw [ha, sub_add_cancel]
    · intro b hb
      apply shortExactSheaf_sections_injective S hS U
      have hb' := congrArg Subtype.val hb
      change S.f.hom.app U b + p.val = r.val at hb'
      exact (eq_sub_iff_add_eq.mpr hb').trans ha.symm
  locally_nonempty U := by
    have hg : Sheaf.IsLocallySurjective S.g :=
      (Sheaf.isLocallySurjective_iff_epi' Ab.{max u v} S.g).mpr hS.epi_g
    apply J.superset_covering _ (hg.imageSieve_mem (q (op U)))
    intro V f hf
    obtain ⟨a, ha⟩ := hf
    exact ⟨⟨a, ha.trans (hq f.op)⟩⟩

end Ladic
