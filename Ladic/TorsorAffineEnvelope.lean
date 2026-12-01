/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import Mathlib.GroupTheory.FreeAbelianGroup
public import Mathlib.GroupTheory.QuotientGroup.Defs
public import Mathlib.Algebra.Group.Subgroup.Basic
public import Mathlib.Tactic.Abel

/-! The affine envelope of an additive torsor. Relations identify
[ a + p ] with a + [ p ]. A local torsor point gives a retraction onto
the acting group, which is the local injectivity needed by the
injective-sheaf proof of the H1-torsor correspondence (Stacks 03AG). -/

@[expose] public noncomputable section
universe u v w
namespace Ladic
namespace TorsorAffineEnvelope
variable (A : Type u) [AddCommGroup A] (T : Type v) (act : A → T → T)

/-- The action relations in A ⊕ ℤ[T]. -/
def relations : AddSubgroup (A × FreeAbelianGroup T) :=
  AddSubgroup.closure (Set.range fun ap : A × T =>
    (ap.1, FreeAbelianGroup.of ap.2 - FreeAbelianGroup.of (act ap.1 ap.2)))

/-- The quotient by the action relations; no point of T is chosen. -/
abbrev Envelope := (A × FreeAbelianGroup T) ⧸ relations A T act

/-- The canonical copy of the acting group. -/
def inclusion : A →+ Envelope A T act :=
  (QuotientAddGroup.mk' (relations A T act)).comp
    { toFun := fun a => (a, 0)
      map_zero' := rfl
      map_add' := fun _ _ => by ext <;> simp }

/-- The canonical affine embedding of the torsor's points. -/
def point (p : T) : Envelope A T act :=
  QuotientAddGroup.mk' (relations A T act) (0, FreeAbelianGroup.of p)

/-- An equivariant map into an additive group extends over the envelope. -/
def preLift {B : Type w} [AddCommGroup B] (f : A →+ B) (g : T → B) :
    A × FreeAbelianGroup T →+ B :=
  { toFun := fun z => f z.1 + FreeAbelianGroup.lift g z.2
    map_zero' := by simp
    map_add' := by intro x y; simp only [Prod.fst_add, Prod.snd_add, map_add]; abel }

theorem relations_le_ker {B : Type w} [AddCommGroup B]
    (f : A →+ B) (g : T → B) (hg : ∀ a p, g (act a p) = f a + g p) :
    relations A T act ≤ (preLift A T f g).ker := by
  apply (AddSubgroup.closure_le _).mpr
  rintro _ ⟨⟨a, p⟩, rfl⟩
  change f a + FreeAbelianGroup.lift g
    (FreeAbelianGroup.of p - FreeAbelianGroup.of (act a p)) = 0
  rw [map_sub, FreeAbelianGroup.lift_apply_of, FreeAbelianGroup.lift_apply_of, hg]
  abel

/-- Universal extension of an equivariant map. -/
def lift {B : Type w} [AddCommGroup B]
    (f : A →+ B) (g : T → B) (hg : ∀ a p, g (act a p) = f a + g p) :
    Envelope A T act →+ B :=
  QuotientAddGroup.lift (relations A T act) (preLift A T f g)
    (relations_le_ker A T act f g hg)

@[simp] theorem lift_inclusion {B : Type w} [AddCommGroup B]
    (f : A →+ B) (g : T → B) (hg : ∀ a p, g (act a p) = f a + g p) (a : A) :
    lift A T act f g hg (inclusion A T act a) = f a := by
  change preLift A T f g (a, 0) = f a
  simp [preLift]

@[simp] theorem lift_point {B : Type w} [AddCommGroup B]
    (f : A →+ B) (g : T → B) (hg : ∀ a p, g (act a p) = f a + g p) (p : T) :
    lift A T act f g hg (point A T act p) = g p := by
  change preLift A T f g (0, FreeAbelianGroup.of p) = g p
  simp [preLift]

/-- The relation in the quotient is precisely the desired equivariance. -/
theorem point_act (a : A) (p : T) :
    point A T act (act a p) = inclusion A T act a + point A T act p := by
  have hz : QuotientAddGroup.mk' (relations A T act)
      (a, FreeAbelianGroup.of p - FreeAbelianGroup.of (act a p)) = 0 := by
    change (a, FreeAbelianGroup.of p - FreeAbelianGroup.of (act a p)) ∈
      (QuotientAddGroup.mk' (relations A T act)).ker
    rw [QuotientAddGroup.ker_mk']
    exact AddSubgroup.subset_closure ⟨(a, p), rfl⟩
  have he : (a, FreeAbelianGroup.of p - FreeAbelianGroup.of (act a p)) =
      (a, (0 : FreeAbelianGroup T)) + (0, FreeAbelianGroup.of p) -
        (0, FreeAbelianGroup.of (act a p)) := by ext <;> simp
  rw [he, map_sub, map_add] at hz
  exact (sub_eq_zero.mp hz).symm

/-- The free summand maps to the envelope. -/
def freeInclusion : FreeAbelianGroup T →+ Envelope A T act :=
  (QuotientAddGroup.mk' (relations A T act)).comp
    { toFun := fun z => (0, z)
      map_zero' := rfl
      map_add' := fun _ _ => by ext <;> simp }

/-- Additive morphisms out of the envelope are determined on the acting
sheaf and on the torsor points. -/
theorem hom_ext {B : Type w} [AddCommGroup B]
    (f g : Envelope A T act →+ B)
    (hA : ∀ a, f (inclusion A T act a) = g (inclusion A T act a))
    (hT : ∀ p, f (point A T act p) = g (point A T act p)) : f = g := by
  have hfree : f.comp (freeInclusion A T act) = g.comp (freeInclusion A T act) :=
    FreeAbelianGroup.lift_ext _ _ hT
  apply AddMonoidHom.ext
  intro z
  obtain ⟨⟨a, t⟩, rfl⟩ := QuotientAddGroup.mk'_surjective (relations A T act) z
  have he : QuotientAddGroup.mk' (relations A T act) (a, t) =
      inclusion A T act a + freeInclusion A T act t := by
    change _ = QuotientAddGroup.mk' (relations A T act) (a, 0) +
      QuotientAddGroup.mk' (relations A T act) (0, t)
    rw [← map_add]
    congr 1
    ext <;> simp
  have hfree_t : f (freeInclusion A T act t) = g (freeInclusion A T act t) :=
    DFunLike.congr_fun hfree t
  rw [he, map_add, map_add, hA]
  exact congrArg (fun z => g (inclusion A T act a) + z) hfree_t

/-- Functoriality in an equivariant map of actions. -/
def map {B : Type w} [AddCommGroup B] {Q : Type v}
    (actB : B → Q → Q) (f : A →+ B) (g : T → Q)
    (hg : ∀ a p, g (act a p) = actB (f a) (g p)) :
    Envelope A T act →+ Envelope B Q actB :=
  lift A T act ((inclusion B Q actB).comp f) (fun p => point B Q actB (g p))
    (fun a p => by rw [hg, point_act]; rfl)

@[simp] theorem map_inclusion {B : Type w} [AddCommGroup B] {Q : Type v}
    (actB : B → Q → Q) (f : A →+ B) (g : T → Q)
    (hg : ∀ a p, g (act a p) = actB (f a) (g p)) (a : A) :
    map A T act actB f g hg (inclusion A T act a) = inclusion B Q actB (f a) :=
  lift_inclusion A T act _ _ _ a

@[simp] theorem map_point {B : Type w} [AddCommGroup B] {Q : Type v}
    (actB : B → Q → Q) (f : A →+ B) (g : T → Q)
    (hg : ∀ a p, g (act a p) = actB (f a) (g p)) (p : T) :
    map A T act actB f g hg (point A T act p) = point B Q actB (g p) :=
  lift_point A T act _ _ _ p

variable (hadd : ∀ a b p, act (a + b) p = act a (act b p))
  (htrans : ∀ p q, ∃! a, act a p = q)

/-- Displacement relative to a specified local point. -/
def displacement (p q : T) : A := (htrans p q).choose

@[simp] theorem displacement_act (p q : T) :
    act (displacement A T act htrans p q) p = q := (htrans p q).choose_spec.1

include hadd in
theorem displacement_act_right (p q : T) (a : A) :
    displacement A T act htrans p (act a q) = a + displacement A T act htrans p q := by
  apply (htrans p (act a q)).unique
  · exact displacement_act A T act htrans p (act a q)
  · rw [hadd, displacement_act A T act htrans p q]

/-- Any local torsor point splits the canonical additive-group embedding. -/
def retract (p : T) : Envelope A T act →+ A :=
  lift A T act (AddMonoidHom.id A) (displacement A T act htrans p)
    (fun a q => displacement_act_right A T act hadd htrans p q a)

@[simp] theorem retract_inclusion (p : T) (a : A) :
    retract A T act hadd htrans p (inclusion A T act a) = a :=
  lift_inclusion A T act _ _ _ a

include hadd htrans in
/-- The envelope embedding is injective wherever the torsor has a point. -/
theorem inclusion_injective (p : T) : Function.Injective (inclusion A T act) := by
  intro a b h
  have := congrArg (retract A T act hadd htrans p) h
  simpa only [retract_inclusion] using this

end TorsorAffineEnvelope
end Ladic
