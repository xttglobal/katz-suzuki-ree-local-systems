/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import Ladic.CanonicalQuotientForwardTransport
public import Mathlib.CategoryTheory.Functor.Category

/-! A specified geometric forward morphism acts on a specified cohomology
functor via its direct-image comparison. Naturality retains the original
forward morphism and its intertwining equation. -/

@[expose] public noncomputable section
namespace Ladic
open CategoryTheory
universe u v w t
variable {C : Type u} [Category.{v} C] {D : Type w} [Category.{t} D]
  (P : C ⥤ C) (G : C ⥤ D) (ε : P ⋙ G ≅ G)

def forwardGlobalCohomologyTransport {M : C} (f : M ⟶ P.obj M) :
    G.obj M ⟶ G.obj M :=
  G.map f ≫ ε.hom.app M

theorem forwardGlobalCohomologyTransport_naturality
    {M N : C} (f : M ⟶ P.obj M) (g : N ⟶ P.obj N) (φ : M ⟶ N)
    (h : f ≫ P.map φ = φ ≫ g) :
    forwardGlobalCohomologyTransport P G ε f ≫ G.map φ =
      G.map φ ≫ forwardGlobalCohomologyTransport P G ε g := by
  dsimp only [forwardGlobalCohomologyTransport]
  have ht : G.map (P.map φ) ≫ ε.hom.app N = ε.hom.app M ≫ G.map φ :=
    ε.hom.naturality φ
  calc
    (G.map f ≫ ε.hom.app M) ≫ G.map φ =
        G.map f ≫ (ε.hom.app M ≫ G.map φ) := Category.assoc _ _ _
    _ = G.map f ≫ (G.map (P.map φ) ≫ ε.hom.app N) :=
      congrArg (fun q => G.map f ≫ q) ht.symm
    _ = (G.map f ≫ G.map (P.map φ)) ≫ ε.hom.app N :=
      (Category.assoc _ _ _).symm
    _ = G.map (f ≫ P.map φ) ≫ ε.hom.app N :=
      congrArg (fun q => q ≫ ε.hom.app N) (G.map_comp f (P.map φ)).symm
    _ = G.map (φ ≫ g) ≫ ε.hom.app N :=
      congrArg (fun q => G.map q ≫ ε.hom.app N) h
    _ = G.map φ ≫ (G.map g ≫ ε.hom.app N) := by
      rw [G.map_comp, Category.assoc]

theorem forwardGlobalCohomologyTransport_canonicalQuotient
    {M N : C} (e : M ≅ N) (g : N ⟶ P.obj N) :
    forwardGlobalCohomologyTransport P G ε
        (canonicalQuotientForwardTransport P e g) ≫ G.map e.hom =
      G.map e.hom ≫ forwardGlobalCohomologyTransport P G ε g := by
  apply forwardGlobalCohomologyTransport_naturality
  dsimp only [canonicalQuotientForwardTransport]
  rw [Category.assoc, Category.assoc, ← P.map_comp, Iso.inv_hom_id, P.map_id,
    Category.comp_id]

end Ladic
