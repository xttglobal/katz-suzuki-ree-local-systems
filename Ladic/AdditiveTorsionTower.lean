/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import Mathlib.Algebra.Group.Subgroup.Ker
public import Mathlib.Algebra.Group.Equiv.Basic

/-! Torsion and inverse limits as subgroups of the underlying abelian
groups. -/

@[expose] public noncomputable section
universe u v
namespace Ladic

def additiveTorsionSubgroup (A : Type u) [AddCommGroup A] (n : ℕ) : AddSubgroup A :=
  (nsmulAddMonoidHom n : A →+ A).ker

def additiveTorsionImageEquiv {A : Type u} {B : Type v}
    [AddCommGroup A] [AddCommGroup B] (n : ℕ) (f : A →+ B)
    (hi : Function.Injective f)
    (hs : ∀ x : B, (∃ y, f y = x) ↔ n • x = 0) :
    A ≃+ additiveTorsionSubgroup B n :=
  AddEquiv.ofBijective
    (f.codRestrict (additiveTorsionSubgroup B n)
      (fun x => (hs (f x)).mp ⟨x, rfl⟩))
    ⟨fun _ _ h => hi (congrArg Subtype.val h), by
      intro x
      obtain ⟨y, hy⟩ := (hs x.val).mpr x.property
      exact ⟨y, Subtype.ext hy⟩⟩

theorem additiveTorsionImageEquiv_val {A : Type u} {B : Type v}
    [AddCommGroup A] [AddCommGroup B] (n : ℕ) (f : A →+ B)
    (hi : Function.Injective f)
    (hs : ∀ x : B, (∃ y, f y = x) ↔ n • x = 0) (x : A) :
    (additiveTorsionImageEquiv n f hi hs x).val = f x := rfl

def additiveTorsionTransition (A : Type u) [AddCommGroup A] (ℓ r : ℕ) :
    additiveTorsionSubgroup A (ℓ ^ (r + 1)) →+
      additiveTorsionSubgroup A (ℓ ^ r) where
  toFun x := ⟨ℓ • x.val, by
    change (ℓ ^ r) • (ℓ • x.val) = 0
    rw [← mul_nsmul]
    exact (congrArg (fun k : ℕ => k • (x.val : A))
      (show ℓ ^ (r + 1) = ℓ * ℓ ^ r from Nat.pow_succ').symm).trans x.property⟩
  map_zero' := Subtype.ext (nsmul_zero ℓ)
  map_add' x y := Subtype.ext (nsmul_add x.val y.val ℓ)

def compatibleSequenceSubgroup (A : ℕ → Type u) [∀ r, AddCommGroup (A r)]
    (d : ∀ r, A (r + 1) →+ A r) : AddSubgroup (∀ r, A r) where
  carrier := {x | ∀ r, d r (x (r + 1)) = x r}
  zero_mem' := fun r => (d r).map_zero
  add_mem' := by
    intro x y hx hy r
    exact ((d r).map_add _ _).trans (congrArg₂ (· + ·) (hx r) (hy r))
  neg_mem' := by
    intro x hx r
    exact ((d r).map_neg _).trans (congrArg Neg.neg (hx r))

/-- The torsion Tate system of the specified abelian group. -/
def additiveTorsionTate (A : Type u) [AddCommGroup A] (ℓ : ℕ) :
    AddSubgroup (∀ r, additiveTorsionSubgroup A (ℓ ^ r)) :=
  compatibleSequenceSubgroup (fun r => additiveTorsionSubgroup A (ℓ ^ r))
    (additiveTorsionTransition A ℓ)

/-- Compatible levelwise additive equivalences induce an equivalence of
the compatible-sequence inverse-limit groups. -/
def compatibleSequenceEquiv
    {A : ℕ → Type u} {B : ℕ → Type v}
    [∀ r, AddCommGroup (A r)] [∀ r, AddCommGroup (B r)]
    (d : ∀ r, A (r + 1) →+ A r) (t : ∀ r, B (r + 1) →+ B r)
    (e : ∀ r, A r ≃+ B r)
    (he : ∀ r x, e r (d r x) = t r (e (r + 1) x)) :
    compatibleSequenceSubgroup A d ≃+ compatibleSequenceSubgroup B t where
  toFun x := ⟨fun r => e r (x.val r), fun r =>
    (he r (x.val (r + 1))).symm.trans (congrArg (e r) (x.property r))⟩
  invFun y := ⟨fun r => (e r).symm (y.val r), by
    intro r
    apply (e r).injective
    simp only [he, AddEquiv.apply_symm_apply]
    exact y.property r⟩
  left_inv x := by
    apply Subtype.ext
    funext r
    exact (e r).symm_apply_apply (x.val r)
  right_inv y := by
    apply Subtype.ext
    funext r
    exact (e r).apply_symm_apply (y.val r)
  map_add' x y := by
    apply Subtype.ext
    funext r
    exact (e r).map_add (x.val r) (y.val r)

theorem compatibleSequenceEquiv_apply
    {A : ℕ → Type u} {B : ℕ → Type v}
    [∀ r, AddCommGroup (A r)] [∀ r, AddCommGroup (B r)]
    (d : ∀ r, A (r + 1) →+ A r) (t : ∀ r, B (r + 1) →+ B r)
    (e : ∀ r, A r ≃+ B r)
    (he : ∀ r x, e r (d r x) = t r (e (r + 1) x))
    (x : compatibleSequenceSubgroup A d) (r : ℕ) :
    (compatibleSequenceEquiv d t e he x).val r = e r (x.val r) := rfl

end Ladic
