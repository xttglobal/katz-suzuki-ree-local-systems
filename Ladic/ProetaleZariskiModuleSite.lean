/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Mathlib.AlgebraicGeometry.Sites.Proetale
public import Mathlib.CategoryTheory.Sites.CoverPreserving
public import Mathlib.CategoryTheory.Limits.Lattice
public import Mathlib.Topology.Sheaves.SheafCondition.Sites

/-! The inclusion of Zariski opens in the pro-etale site is continuous.
Intersection squares are scheme pullbacks, and topological open covers are
pro-etale covers. -/

@[expose] public noncomputable section
universe u
namespace Ladic
open CategoryTheory CategoryTheory.Limits Opposite AlgebraicGeometry AlgebraicGeometry.Scheme
  TopologicalSpace
set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true

variable (X : Scheme.{u})

/-- An open subscheme is an object of the small pro-etale site. -/
def opensToProetale : X.Opens ⥤ X.ProEt where
  obj U := ProEt.mk U.ι
  map f := MorphismProperty.Over.homMk (X.homOfLE f.le) (by simp)
  map_id U := by
    apply MorphismProperty.Over.Hom.ext
    exact Scheme.homOfLE_rfl X U
  map_comp f g := by
    apply MorphismProperty.Over.Hom.ext
    exact (X.homOfLE_homOfLE f.le g.le).symm

/-- Open intersections remain pullbacks after passing to the small site. -/
instance opensToProetale_preservesPullbacks :
    PreservesLimitsOfShape WalkingCospan (opensToProetale X) := by
  apply preservesLimitsOfShape_walkingCospan_of_forall_isPullback
  intro U V W f g _
  refine ⟨U ⊓ V, homOfLE inf_le_left, homOfLE inf_le_right, ?_, ?_⟩
  · refine ⟨⟨Subsingleton.elim _ _⟩, ⟨?_⟩⟩
    exact PullbackCone.IsLimit.mk _
      (fun s => homOfLE (le_inf s.fst.le s.snd.le))
      (fun _ => Subsingleton.elim _ _)
      (fun _ => Subsingleton.elim _ _)
      (fun _ _ _ _ => Subsingleton.elim _ _)
  · apply IsPullback.of_map_of_faithful (ProEt.forget X)
    apply IsPullback.of_map_of_faithful (Over.forget X)
    exact isPullback_opens_inf_le f.le g.le

/-- A covering sieve of opens contains a family whose open subschemes form a
pro-etale covering family. -/
theorem opensToProetale_coverPreserving :
    CoverPreserving (Opens.grothendieckTopology X) (ProEt.topology X)
      (opensToProetale X) := by
  constructor
  intro U S hS
  let I := Σ V : X.Opens, {f : V ⟶ U // S f}
  let V : I → X.ProEt := fun i => (opensToProetale X).obj i.1
  let q : ∀ i, V i ⟶ (opensToProetale X).obj U :=
    fun i => (opensToProetale X).map i.2.val
  have hc : Presieve.ofArrows V q ∈ ProEt.precoverage X ((opensToProetale X).obj U) := by
    change (Presieve.ofArrows V q).map (ProEt.forget X ⋙ Over.forget X) ∈
      Scheme.proetalePrecoverage (Scheme.Opens.toScheme (X := X) U)
    rw [Presieve.map_ofArrows]
    apply Scheme.zariskiPrecoverage_le_propQCPrecoverage (P := @WeaklyEtale)
    let E : PreZeroHypercover (Scheme.Opens.toScheme (X := X) U) :=
      { I₀ := I
        X := fun i => (Scheme.Opens.toScheme (X := X) i.1)
        f := fun i => X.homOfLE i.2.val.le }
    change E.presieve₀ ∈ Scheme.zariskiPrecoverage (Scheme.Opens.toScheme (X := X) U)
    rw [Scheme.presieve₀_mem_precoverage_iff]
    refine ⟨?_, fun i => inferInstanceAs (IsOpenImmersion (X.homOfLE i.2.val.le))⟩
    intro x
    obtain ⟨W, f, hf, hx⟩ := hS x.val x.property
    refine ⟨⟨W, f, hf⟩, ⟨x.val, hx⟩, ?_⟩
    apply Subtype.ext
    exact Scheme.homOfLE_apply (X := X) f.le ⟨x.val, hx⟩
  apply (ProEt.topology X).superset_covering (S := Sieve.ofArrows V q)
  · rw [Sieve.ofArrows, Sieve.generate_le_iff]
    rintro _ _ ⟨i⟩
    exact Sieve.image_mem_functorPushforward (F := opensToProetale X) S i.2.property
  · exact Precoverage.generate_mem_toGrothendieck hc

/-- Restricting a pro-etale sheaf to open subschemes gives a Zariski sheaf.
Continuity is deduced from covers and intersections. -/
instance opensToProetale_isContinuous :
    (opensToProetale X).IsContinuous (Opens.grothendieckTopology X) (ProEt.topology X) := by
  letI : Functor.PreservesOneHypercovers.{u} (opensToProetale X)
      (Opens.grothendieckTopology X) (ProEt.topology X) :=
    Functor.PreservesOneHypercovers.of_coverPreserving (opensToProetale_coverPreserving X)
  exact Functor.isContinuous_of_preservesOneHypercovers.{u} _ _ _

end Ladic
