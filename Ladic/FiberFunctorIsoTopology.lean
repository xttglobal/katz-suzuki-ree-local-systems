/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import Ladic.FiberFunctorProfiniteTopology

/-! An isomorphism between set-valued fiber functors identifies their
automorphism groups as topological groups in their component topologies. -/

@[expose] public noncomputable section
namespace Ladic
open CategoryTheory Topology
open scoped Ladic
universe u v w
variable {C : Type u} [Category.{v} C] {F G : C ⥤ Type w}
set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true

local instance fiberIsoComponentTopology (A : Type w) : TopologicalSpace (Aut A) := ⊥
local instance fiberIsoComponentDiscrete (A : Type w) : DiscreteTopology (Aut A) := ⟨rfl⟩

theorem fiberFunctorIso_aut_continuous (E : F ≅ G) :
    Continuous (Aut.autMulEquivOfIso E) := by
  rw [(fiberAutEmbedding_isInducing G).continuous_iff]
  apply continuous_pi
  intro Y
  letI : TopologicalSpace (Aut (F.obj Y)) := ⊥
  letI : DiscreteTopology (Aut (F.obj Y)) := ⟨rfl⟩
  letI : TopologicalSpace (Aut (G.obj Y)) := ⊥
  letI : DiscreteTopology (Aut (G.obj Y)) := ⟨rfl⟩
  have hc : @Continuous (Aut F) (Aut (F.obj Y))
      (fiberFunctorAutomorphismTopology F) ⊥ (fun α => α.app Y) :=
    fiberAut_component_continuous F Y
  have he : @Continuous (Aut (F.obj Y)) (Aut (G.obj Y)) ⊥ ⊥
      (Aut.autMulEquivOfIso (E.app Y)) :=
    continuous_of_discreteTopology
  exact he.comp hc

theorem fiberFunctorIso_aut_symm_continuous (E : F ≅ G) :
    Continuous (Aut.autMulEquivOfIso E).symm :=
  fiberFunctorIso_aut_continuous E.symm

def fiberFunctorIsoAutHomeomorph (E : F ≅ G) : Aut F ≃ₜ* Aut G where
  __ := Aut.autMulEquivOfIso E
  continuous_toFun := fiberFunctorIso_aut_continuous E
  continuous_invFun := fiberFunctorIso_aut_symm_continuous E

end Ladic
