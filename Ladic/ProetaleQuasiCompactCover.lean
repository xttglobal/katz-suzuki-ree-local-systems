/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import Ladic.ProetaleCover
public import Ladic.ProetaleSliceEquivalence

@[expose] public section
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry AlgebraicGeometry.Scheme
universe u
namespace Ladic
set_option backward.isDefEq.respectTransparency false
variable {X : Scheme.{u}}

/-- A quasi-compact surjective arrow is a singleton cover in the small
pro-étale topology. Its weak étaleness follows from the source and
target being objects of the small site. -/
theorem proetale_quasiCompact_surjective_cover {U V : X.ProEt} (f : U ⟶ V)
    [QuasiCompact f.left] [Surjective f.left] :
    Sieve.generate (Presieve.singleton f) ∈ ProEt.topology X V := by
  apply Precoverage.generate_mem_toGrothendieck
  change (Presieve.singleton f).map (ProEt.forget X ⋙ Over.forget X) ∈
    Scheme.proetalePrecoverage V.left
  rw [Presieve.map_singleton]
  change Presieve.singleton f.left ∈ Scheme.propQCPrecoverage (@WeaklyEtale) V.left
  exact Scheme.Hom.singleton_mem_propQCPrecoverage
    (inferInstanceAs (WeaklyEtale f.left))

/-- Quasi-compact surjective pro-étale objects cover the terminal
sheaf: their pullbacks cover every object of the small site. -/
theorem proetale_quasiCompact_surjective_coversTop (U : X.ProEt)
    [QuasiCompact U.hom] [Surjective U.hom] :
    (ProEt.topology X).CoversTop (fun _ : Unit => U) := by
  intro V
  haveI : QuasiCompact (prod.snd : U ⨯ V ⟶ V).left := by
    rw [← proetaleProdIsoPullback_hom_snd]
    infer_instance
  haveI : Surjective (prod.snd : U ⨯ V ⟶ V).left := by
    rw [← proetaleProdIsoPullback_hom_snd]
    infer_instance
  have hc : Sieve.ofArrows (fun _ : Unit => U ⨯ V)
      (fun _ => (prod.snd : U ⨯ V ⟶ V)) ∈ ProEt.topology X V := by
    change Sieve.generate (Presieve.ofArrows _ _) ∈ _
    rw [Presieve.ofArrows_of_unique]
    exact proetale_quasiCompact_surjective_cover _
  apply (ProEt.topology X).superset_covering _ hc
  rintro T f ⟨W, g, h, ⟨i⟩, rfl⟩
  exact ⟨(), ⟨g ≫ prod.fst⟩⟩

end Ladic
