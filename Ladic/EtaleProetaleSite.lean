/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import Ladic.ProetaleCover
public import Mathlib.CategoryTheory.Sites.Pullback
public import Mathlib.CategoryTheory.Sites.ConstantSheaf

@[expose] public section
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry AlgebraicGeometry.Scheme
universe u
namespace Ladic
set_option backward.isDefEq.respectTransparency false
variable (X : Scheme.{u})

/-- The inclusion of small étale objects into small pro-étale objects. -/
def etaleToProetale : X.Etale ⥤ X.ProEt :=
  MorphismProperty.Over.changeProp X (show @Etale ≤ @WeaklyEtale from
    fun _ _ f hf => by letI := hf; infer_instance) le_rfl

def etaleToProetaleForgetIso :
    etaleToProetale X ⋙ ProEt.forget X ≅ Etale.forget X := Iso.refl _

instance etaleToProetale_preservesFiniteLimits : PreservesFiniteLimits (etaleToProetale X) := by
  haveI : PreservesFiniteLimits (etaleToProetale X ⋙ ProEt.forget X) :=
    preservesFiniteLimits_of_natIso (etaleToProetaleForgetIso X).symm
  exact preservesFiniteLimits_of_reflects_of_preserves _ (ProEt.forget X)

instance etaleToProetale_flat : RepresentablyFlat (etaleToProetale X) :=
  flat_of_preservesFiniteLimits _

theorem etaleToProetale_coverPreserving :
    CoverPreserving (smallEtaleTopology X) (ProEt.topology X) (etaleToProetale X) := by
  refine ⟨fun {V} S hS => ?_⟩
  obtain ⟨𝒰, hOver, hEt, hle⟩ := (mem_smallGrothendieckTopology V S).mp hS
  letI := hOver
  let U (i : 𝒰.I₀) : X.Etale := (𝒰.X i).asOverProp X (hEt i)
  let f (i : 𝒰.I₀) : U i ⟶ V := (𝒰.f i).asOverProp X
  haveI (i : 𝒰.I₀) : Etale ((etaleToProetale X).map (f i)).left :=
    inferInstanceAs (Etale (𝒰.f i))
  have hc := proetale_etale_family_cover (fun i => (etaleToProetale X).map (f i))
    (fun x => by obtain ⟨i, y, hy⟩ := 𝒰.exists_eq x; exact ⟨i, y, hy⟩)
  apply (ProEt.topology X).superset_covering _ hc
  apply (Sieve.generate_le_iff _ _).mpr
  rintro T g ⟨i⟩
  exact ⟨U i, f i, 𝟙 _, hle _ _ ⟨i⟩, (Category.id_comp _).symm⟩

instance etaleToProetale_continuous :
    (etaleToProetale X).IsContinuous (smallEtaleTopology X) (ProEt.topology X) :=
  Functor.isContinuous_iff_coverPreserving.mpr (etaleToProetale_coverPreserving X)

end Ladic
