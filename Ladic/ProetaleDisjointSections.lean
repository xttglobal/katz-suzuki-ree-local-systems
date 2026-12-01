/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import Ladic.ProetaleCover
public import Mathlib.CategoryTheory.Sites.IsSheafFor

@[expose] public section
open CategoryTheory Opposite AlgebraicGeometry AlgebraicGeometry.Scheme
universe u v w
namespace Ladic
set_option backward.isDefEq.respectTransparency false
variable {X : Scheme.{u}} (F : Sheaf (ProEt.topology X) (Type v))

/-- A sheaf has at most one section on any empty small-site object. -/
theorem proetaleSheaf_empty_subsingleton (U : X.ProEt) [IsEmpty U.left] :
    Subsingleton (F.obj.obj (op U)) := by
  have h := (isSheaf_iff_isSheaf_of_type _ _).mp F.property
  have he := (h _ (ProEt.bot_mem_topology U)).isSeparatedFor
  exact ⟨fun a b => he.ext (fun Y f hf => False.elim hf)⟩

/-- On a disjoint open cover, any sections are compatible and glue uniquely.
The index family may be empty. -/
theorem proetaleSheaf_disjoint_glue {I : Type w} {V : I → X.ProEt} {U : X.ProEt}
    (f : ∀ i, V i ⟶ U) [∀ i, Mono (f i)]
    (hc : Sieve.ofArrows V f ∈ ProEt.topology X U)
    (hd : Pairwise fun i j => Disjoint (Set.range (f i).left) (Set.range (f j).left))
    (s : ∀ i, F.obj.obj (op (V i))) :
    ∃! t : F.obj.obj (op U), ∀ i, F.obj.map (f i).op t = s i := by
  have h := (isSheaf_iff_isSheaf_of_type _ _).mp F.property
  apply (Presieve.isSheafFor_arrows_iff _ _).mp (h.isSheafFor _ hc) s
  intro i j Z gi gj he
  by_cases hij : i = j
  · subst j
    have hg : gi = gj := (cancel_mono (f i)).mp he
    rw [hg]
  · haveI : IsEmpty Z.left := ⟨fun z =>
      Set.disjoint_iff_forall_ne.mp (hd hij) ⟨gi.left z, rfl⟩ ⟨gj.left z, rfl⟩
        (congrArg (fun g => g.left z) he)⟩
    exact (proetaleSheaf_empty_subsingleton F Z).elim _ _

end Ladic
