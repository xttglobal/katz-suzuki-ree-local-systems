/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import Mathlib.Algebra.Category.Grp.Basic
public import Mathlib.Algebra.Category.Grp.Adjunctions
public import Mathlib.CategoryTheory.Sites.LocallyBijective
public import Mathlib.CategoryTheory.Sites.Whiskering

@[expose] public noncomputable section
open CategoryTheory Opposite
universe u v w
namespace Ladic
variable {C : Type u} [Category.{v} C] {J : GrothendieckTopology C}

/-- The sieve of refinements on which the given sheaf has a section. -/
def sheafSectionsSieve (P : Sheaf J (Type w)) (U : C) : Sieve U where
  arrows V _ := Nonempty (P.obj.obj (op V))
  downward_closed := by
    intro V W f h g
    exact h.map (P.obj.map g.op)

/-- A torsor for an abelian sheaf: local sections and a natural, simply
transitive action. No global section is part of the data. This is the
classical definition in Stacks 03AG, Definition 21.4.1. -/
structure AbelianSheafTorsor (F : Sheaf J Ab.{w}) where
  carrier : Sheaf J (Type w)
  act {U : Cᵒᵖ} : F.obj.obj U → carrier.obj.obj U → carrier.obj.obj U
  zero_act {U : Cᵒᵖ} (p : carrier.obj.obj U) : act 0 p = p
  add_act {U : Cᵒᵖ} (a b : F.obj.obj U) (p : carrier.obj.obj U) :
    act (a + b) p = act a (act b p)
  act_naturality {U V : Cᵒᵖ} (f : U ⟶ V) (a : F.obj.obj U)
      (p : carrier.obj.obj U) :
    carrier.obj.map f (act a p) = act (F.obj.map f a) (carrier.obj.map f p)
  existsUnique_act {U : Cᵒᵖ} (p q : carrier.obj.obj U) : ∃! a, act a p = q
  locally_nonempty (U : C) : sheafSectionsSieve carrier U ∈ J U

namespace AbelianSheafTorsor
variable {F : Sheaf J Ab.{w}}

theorem act_injective (P : AbelianSheafTorsor F) {U : Cᵒᵖ}
    (p : P.carrier.obj.obj U) : Function.Injective (fun a => P.act a p) := by
  intro a b hab
  exact (P.existsUnique_act p (P.act a p)).unique rfl hab.symm

/-- A morphism is a morphism of the underlying sheaves compatible with
their actions. -/
structure Hom (P Q : AbelianSheafTorsor F) where
  hom : P.carrier ⟶ Q.carrier
  equivariant {U : Cᵒᵖ} (a : F.obj.obj U) (p : P.carrier.obj.obj U) :
    hom.hom.app U (P.act a p) = Q.act a (hom.hom.app U p)

theorem Hom.app_injective {P Q : AbelianSheafTorsor F} (f : Hom P Q)
    (U : Cᵒᵖ) : Function.Injective (f.hom.hom.app U) := by
  intro p q hpq
  obtain ⟨a, ha, _⟩ := P.existsUnique_act p q
  have h : Q.act a (f.hom.hom.app U p) = Q.act 0 (f.hom.hom.app U p) := by
    rw [← f.equivariant, ha, Q.zero_act, hpq]
  have ha0 : a = 0 := Q.act_injective _ h
  simpa only [ha0, P.zero_act] using ha

theorem Hom.locallySurjective {P Q : AbelianSheafTorsor F} (f : Hom P Q) :
    Sheaf.IsLocallySurjective f.hom where
  imageSieve_mem {U} q := by
    apply J.superset_covering _ (P.locally_nonempty U)
    intro V g hg
    obtain ⟨p⟩ := hg
    obtain ⟨a, ha, _⟩ := Q.existsUnique_act (f.hom.hom.app (op V) p)
      (Q.carrier.obj.map g.op q)
    exact ⟨P.act a p, (f.equivariant a p).trans ha⟩

/-- Equivariant maps between locally nonempty torsors are isomorphisms.
Local surjectivity is derived from torsor sections. -/
theorem Hom.isIso {P Q : AbelianSheafTorsor F} (f : Hom P Q) : IsIso f.hom :=
  (Sheaf.isLocallyBijective_iff_isIso f.hom).mp
    ⟨(Sheaf.isLocallyInjective_iff_injective f.hom).mpr f.app_injective,
      f.locallySurjective⟩

def Hom.toIso {P Q : AbelianSheafTorsor F} (f : Hom P Q) : P.carrier ≅ Q.carrier :=
  letI := f.isIso
  asIso f.hom

/-- The sheaf itself with its translation action. -/
def trivial (F : Sheaf J Ab.{w}) : AbelianSheafTorsor F where
  carrier := ⟨F.obj ⋙ forget Ab.{w},
    Presheaf.isSheaf_comp_of_isSheaf J F.obj (forget Ab.{w}) F.property⟩
  act {U} a p := by
    change F.obj.obj U at p ⊢
    exact a + p
  zero_act {U} p := by
    change F.obj.obj U at p
    change (0 : F.obj.obj U) + p = p
    exact zero_add p
  add_act {U} a b p := by
    change F.obj.obj U at p
    change (a + b) + p = a + (b + p)
    exact add_assoc a b p
  act_naturality {U V} f a p := by
    change F.obj.obj U at p
    change (F.obj.map f).hom (a + p) = (F.obj.map f).hom a + (F.obj.map f).hom p
    exact (F.obj.map f).hom.map_add a p
  existsUnique_act {U} p q := by
    change F.obj.obj U at p q
    change ∃! a : F.obj.obj U, a + p = q
    exact ⟨q - p, sub_add_cancel q p, fun a ha => eq_sub_iff_add_eq.mpr ha⟩
  locally_nonempty U := by
    have h : sheafSectionsSieve
        (⟨F.obj ⋙ forget Ab.{w},
          Presheaf.isSheaf_comp_of_isSheaf J F.obj (forget Ab.{w}) F.property⟩) U = ⊤ := by
      apply le_antisymm le_top
      intro V f _
      exact ⟨(0 : F.obj.obj (op V))⟩
    rw [h]
    exact J.top_mem U

/-- A compatible family of sections gives the usual orbit
trivialization; its inverse exists by the torsor axioms. -/
def orbitHom (P : AbelianSheafTorsor F)
    (p : ∀ U : Cᵒᵖ, P.carrier.obj.obj U)
    (hp : ∀ {U V : Cᵒᵖ} (f : U ⟶ V), P.carrier.obj.map f (p U) = p V) :
    Hom (trivial F) P where
  hom := ObjectProperty.homMk {
    app U := ↾fun (a : F.obj.obj U) => P.act a (p U)
    naturality {U V} f := by
      ext a
      change F.obj.obj U at a
      change P.act (F.obj.map f a) (p V) = P.carrier.obj.map f (P.act a (p U))
      rw [P.act_naturality, hp] }
  equivariant {U} a b := by
    change F.obj.obj U at b
    change P.act (a + b) (p U) = P.act a (P.act b (p U))
    exact P.add_act a b (p U)

def trivializationOfSection (P : AbelianSheafTorsor F)
    (p : ∀ U : Cᵒᵖ, P.carrier.obj.obj U)
    (hp : ∀ {U V : Cᵒᵖ} (f : U ⟶ V), P.carrier.obj.map f (p U) = p V) :
    (trivial F).carrier ≅ P.carrier :=
  (orbitHom P p hp).toIso

end AbelianSheafTorsor
end Ladic
