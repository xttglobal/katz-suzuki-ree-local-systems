/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import Ladic.AbelianSheafTorsor

/-! Transport a sheaf torsor along an isomorphism of its carrier. -/

@[expose] public noncomputable section
open CategoryTheory Opposite
universe u v w
namespace Ladic
variable {C : Type u} [Category.{v} C] {J : GrothendieckTopology C}

def sheafIsoAppEquiv {P Q : Sheaf J (Type w)} (e : P ≅ Q) (U : Cᵒᵖ) :
    P.obj.obj U ≃ Q.obj.obj U :=
  (((sheafToPresheaf J (Type w)).mapIso e).app U).toEquiv

theorem sheafIsoAppEquiv_naturality {P Q : Sheaf J (Type w)} (e : P ≅ Q)
    {U V : Cᵒᵖ} (f : U ⟶ V) (p : P.obj.obj U) :
    Q.obj.map f (sheafIsoAppEquiv e U p) =
      sheafIsoAppEquiv e V (P.obj.map f p) :=
  (ConcreteCategory.congr_hom (e.hom.hom.naturality f) p).symm

namespace AbelianSheafTorsor
variable {A : Sheaf J Ab.{w}}

/-- Change only the carrier through a sheaf isomorphism. -/
def transportCarrier (P : AbelianSheafTorsor A) {Q : Sheaf J (Type w)}
    (e : P.carrier ≅ Q) : AbelianSheafTorsor A where
  carrier := Q
  act {U} a p := sheafIsoAppEquiv e U (P.act a ((sheafIsoAppEquiv e U).symm p))
  zero_act {U} p := by
    rw [P.zero_act, Equiv.apply_symm_apply]
  add_act {U} a b p := by
    rw [Equiv.symm_apply_apply, P.add_act]
  act_naturality {U V} f a p := by
    rw [sheafIsoAppEquiv_naturality, P.act_naturality]
    have hi : P.carrier.obj.map f ((sheafIsoAppEquiv e U).symm p) =
        (sheafIsoAppEquiv e V).symm (Q.obj.map f p) :=
      sheafIsoAppEquiv_naturality e.symm f p
    rw [hi]
  existsUnique_act {U} p q := by
    let E := sheafIsoAppEquiv e U
    obtain ⟨a, ha, hu⟩ := P.existsUnique_act (E.symm p) (E.symm q)
    refine ⟨a, ?_, ?_⟩
    · change E (P.act a (E.symm p)) = q
      rw [ha, E.apply_symm_apply]
    · intro b hb
      apply hu b
      apply E.injective
      exact hb.trans (E.apply_symm_apply q).symm
  locally_nonempty U := by
    apply J.superset_covering _ (P.locally_nonempty U)
    intro V f hf
    exact hf.map (e.hom.hom.app (op V))

/-- The carrier isomorphism is itself equivariant for the transported action. -/
def transportCarrierHom (P : AbelianSheafTorsor A) {Q : Sheaf J (Type w)}
    (e : P.carrier ≅ Q) : Hom P (P.transportCarrier e) where
  hom := e.hom
  equivariant {U} a p := by
    change sheafIsoAppEquiv e U (P.act a p) =
      sheafIsoAppEquiv e U (P.act a ((sheafIsoAppEquiv e U).symm
        (sheafIsoAppEquiv e U p)))
    rw [Equiv.symm_apply_apply]

end AbelianSheafTorsor
end Ladic
