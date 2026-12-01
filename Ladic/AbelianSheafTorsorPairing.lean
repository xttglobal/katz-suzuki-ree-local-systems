/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import Ladic.AbelianSheafTorsor

@[expose] public noncomputable section

universe u v w
namespace Ladic.AbelianSheafTorsor
open CategoryTheory Opposite
variable {C : Type u} [Category.{v} C] {J : GrothendieckTopology C}
  {F : Sheaf J Ab.{w}}

/-- A natural pairing of torsors which adds their acting sections. For
structural units this is multiplicative in the two torsor variables. -/
structure Pairing (P Q T : AbelianSheafTorsor F) where
  app {U : Cᵒᵖ} : P.carrier.obj.obj U → Q.carrier.obj.obj U → T.carrier.obj.obj U
  naturality {U V : Cᵒᵖ} (f : U ⟶ V)
      (p : P.carrier.obj.obj U) (q : Q.carrier.obj.obj U) :
    T.carrier.obj.map f (app p q) =
      app (P.carrier.obj.map f p) (Q.carrier.obj.map f q)
  equivariant {U : Cᵒᵖ} (a b : F.obj.obj U)
      (p : P.carrier.obj.obj U) (q : Q.carrier.obj.obj U) :
    app (P.act a p) (Q.act b q) = T.act (a + b) (app p q)

namespace Pairing
variable {P Q T T' : AbelianSheafTorsor F} (b : Pairing P Q T)

theorem equivariant_left {U : Cᵒᵖ} (a : F.obj.obj U)
    (p : P.carrier.obj.obj U) (q : Q.carrier.obj.obj U) :
    b.app (P.act a p) q = T.act a (b.app p q) := by
  simpa only [Q.zero_act, add_zero] using b.equivariant a 0 p q

theorem equivariant_right {U : Cᵒᵖ} (a : F.obj.obj U)
    (p : P.carrier.obj.obj U) (q : Q.carrier.obj.obj U) :
    b.app p (Q.act a q) = T.act a (b.app p q) := by
  simpa only [P.zero_act, zero_add] using b.equivariant 0 a p q

/-- Postcomposition with an equivariant morphism retains the pairing. -/
def postcomp (h : Hom T T') : Pairing P Q T' where
  app p q := h.hom.hom.app _ (b.app p q)
  naturality f p q :=
    (ConcreteCategory.congr_hom (h.hom.hom.naturality f) (b.app p q)).symm.trans
      (congrArg (h.hom.hom.app _) (b.naturality f p q))
  equivariant a c p q :=
    (congrArg (h.hom.hom.app _) (b.equivariant a c p q)).trans
      (h.equivariant (a + c) (b.app p q))

/-- A pairing is locally onto its target torsor. -/
def imageSieve {U : C} (t : T.carrier.obj.obj (op U)) : Sieve U where
  arrows V f := ∃ p : P.carrier.obj.obj (op V),
    ∃ q : Q.carrier.obj.obj (op V), b.app p q = T.carrier.obj.map f.op t
  downward_closed := by
    intro V W f hf g
    obtain ⟨p, q, hpq⟩ := hf
    refine ⟨P.carrier.obj.map g.op p, Q.carrier.obj.map g.op q, ?_⟩
    exact (b.naturality g.op p q).symm.trans
      ((congrArg (T.carrier.obj.map g.op) hpq).trans
        (T.carrier.obj.map_comp_apply f.op g.op t).symm)

theorem imageSieve_mem {U : C} (t : T.carrier.obj.obj (op U)) :
    b.imageSieve t ∈ J U := by
  apply J.superset_covering _
    (J.intersection_covering (P.locally_nonempty U) (Q.locally_nonempty U))
  intro V f hf
  obtain ⟨p⟩ := hf.1
  obtain ⟨q⟩ := hf.2
  obtain ⟨a, ha, _⟩ := T.existsUnique_act (b.app p q) (T.carrier.obj.map f.op t)
  exact ⟨P.act a p, q, (b.equivariant_left a p q).trans ha⟩

end Pairing
end Ladic.AbelianSheafTorsor
