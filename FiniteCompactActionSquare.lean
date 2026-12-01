/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Ladic.ForwardGlobalCohomologyTransport

/-! Two functoriality lemmas for an action on an extension-by-zero
subsheaf and its action on global cohomology. -/
noncomputable section
namespace Katz.FiniteCompact
open CategoryTheory Ladic
set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true
variable {C D V : Type*} [Category* C] [Category* D] [Category* V]
  (A : C ⥤ C) (B : D ⥤ D) (P Q : C ⥤ D) (d : A ⋙ Q ⟶ P ⋙ B)

theorem actionOnSubobject {M N : C} {S T : D} (u : N ⟶ M) (v : T ⟶ S) [Mono (B.map v)]
    (α : M ⟶ A.obj M) (α' : N ⟶ A.obj N) (β : S ⟶ B.obj S) (β' : T ⟶ B.obj T)
    (cp : P.obj N ⟶ T) (cq : Q.obj N ⟶ T) (pp : P.obj M ⟶ S) (pq : Q.obj M ⟶ S)
    (ambient : Q.map α ≫ d.app M ≫ B.map pp = pq ≫ β)
    (hu : α' ≫ A.map u = u ≫ α) (hv : β' ≫ B.map v = v ≫ β)
    (hp : cp ≫ v = P.map u ≫ pp) (hq : cq ≫ v = Q.map u ≫ pq) :
    Q.map α' ≫ d.app N ≫ B.map cp = cq ≫ β' := by
  apply (cancel_mono (B.map v)).mp
  simp only [Category.assoc]
  rw [← B.map_comp,hp,B.map_comp,← Category.assoc (d.app N)]
  have nat : Q.map (A.map u) ≫ d.app M = d.app N ≫ B.map (P.map u) := d.naturality u
  rw [← nat,Category.assoc,← Category.assoc (Q.map α'),← Q.map_comp,hu,Q.map_comp,
    Category.assoc,ambient,hv,← Category.assoc,← hq,Category.assoc]

variable (H : C ⥤ V) (K : D ⥤ V) (a : A ⋙ H ≅ H) (b : B ⋙ K ≅ K)
  (pr : H ⟶ P ⋙ K) (qr : H ⟶ Q ⋙ K)

theorem cohomologyActionSquare {M : C} {N : D} (α : M ⟶ A.obj M) (β : N ⟶ B.obj N)
    (cp : P.obj M ⟶ N) (cq : Q.obj M ⟶ N)
    (square : a.hom.app M ≫ pr.app M = qr.app (A.obj M) ≫ K.map (d.app M) ≫ b.hom.app (P.obj M))
    (compatible : Q.map α ≫ d.app M ≫ B.map cp = cq ≫ β) :
    forwardGlobalCohomologyTransport A H a α ≫ pr.app M ≫ K.map cp =
      (qr.app M ≫ K.map cq) ≫ forwardGlobalCohomologyTransport B K b β := by
  have hn : H.map α ≫ qr.app (A.obj M) = qr.app M ≫ K.map (Q.map α) := qr.naturality α
  have bn : K.map (B.map cp) ≫ b.hom.app N = b.hom.app (P.obj M) ≫ K.map cp := b.hom.naturality cp
  unfold forwardGlobalCohomologyTransport
  rw [Category.assoc,← Category.assoc (a.hom.app M),square]
  simp only [Category.assoc]
  rw [← bn,← Category.assoc (H.map α),hn,Category.assoc]
  have hk := congrArg (fun f => K.map f) compatible
  simp only [Functor.map_comp] at hk
  rw [← Category.assoc (K.map (d.app M)) (K.map (B.map cp)),← Category.assoc (K.map (Q.map α)),hk]
  simp only [Category.assoc]

end Katz.FiniteCompact
