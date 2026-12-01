/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import Ladic.AbelianSheafTorsorPairing

@[expose] public noncomputable section
universe u v w
namespace Ladic.AbelianSheafTorsor.Pairing
open CategoryTheory Opposite
variable {C : Type u} [Category.{v} C] {J : GrothendieckTopology C}
  {F : Sheaf J Ab.{w}} {P Q T T' : AbelianSheafTorsor F}
  (b : Pairing P Q T) (c : Pairing P Q T')

/-- Two additive torsor pairings have the same fibers. -/
theorem same_fiber {U : Cᵒᵖ}
    (p p' : P.carrier.obj.obj U) (q q' : Q.carrier.obj.obj U)
    (h : b.app p q = b.app p' q') : c.app p q = c.app p' q' := by
  obtain ⟨a, ha, _⟩ := P.existsUnique_act p p'
  obtain ⟨d, hd, _⟩ := Q.existsUnique_act q q'
  have hz : a + d = 0 := T.act_injective (b.app p q) (by
    change T.act (a + d) (b.app p q) = T.act 0 (b.app p q)
    rw [← b.equivariant, ha, hd, T.zero_act]
    exact h.symm)
  rw [← ha, ← hd, c.equivariant, hz, T'.zero_act]

/-- A target section is determined by the values of another pairing on
all local presentations under the first pairing. -/
theorem existsUnique_compare {U : C} (t : T.carrier.obj.obj (op U)) :
    ∃! z : T'.carrier.obj.obj (op U),
      ∀ (V : C) (f : V ⟶ U) (p : P.carrier.obj.obj (op V))
        (q : Q.carrier.obj.obj (op V)),
        b.app p q = T.carrier.obj.map f.op t →
          T'.carrier.obj.map f.op z = c.app p q := by
  classical
  let S := b.imageSieve t
  have hS : S ∈ J U := b.imageSieve_mem t
  have hT' : Presieve.IsSheaf J T'.carrier.obj :=
    (isSheaf_iff_isSheaf_of_type J T'.carrier.obj).mp T'.carrier.property
  let a : Presieve.FamilyOfElements T'.carrier.obj (S : Presieve U) :=
    fun _ _ hf => c.app (Classical.choose hf) (Classical.choose (Classical.choose_spec hf))
  have hav {V : C} (f : V ⟶ U) (hf : S f)
      (p : P.carrier.obj.obj (op V)) (q : Q.carrier.obj.obj (op V))
      (h : b.app p q = T.carrier.obj.map f.op t) : a f hf = c.app p q :=
    same_fiber b c _ p _ q ((Classical.choose_spec (Classical.choose_spec hf)).trans h.symm)
  have ha : a.Compatible := by
    intro V W Z g h f k hf hk hfk
    let p := Classical.choose hf
    let q := Classical.choose (Classical.choose_spec hf)
    let p' := Classical.choose hk
    let q' := Classical.choose (Classical.choose_spec hk)
    have hpq : b.app p q = T.carrier.obj.map f.op t :=
      Classical.choose_spec (Classical.choose_spec hf)
    have hpq' : b.app p' q' = T.carrier.obj.map k.op t :=
      Classical.choose_spec (Classical.choose_spec hk)
    change T'.carrier.obj.map g.op (c.app p q) = T'.carrier.obj.map h.op (c.app p' q')
    rw [c.naturality, c.naturality]
    apply same_fiber b c
    rw [← b.naturality, ← b.naturality, hpq, hpq']
    rw [← Functor.map_comp_apply, ← Functor.map_comp_apply, ← op_comp, ← op_comp, hfk]
  let z := (hT' S hS).amalgamate a ha
  refine ⟨z, ?_, ?_⟩
  · intro V f p q h
    exact ((hT' S hS).valid_glue ha f ⟨p, q, h⟩).trans (hav f ⟨p, q, h⟩ p q h)
  · intro z' hz'
    apply (hT' S hS).isSeparatedFor.ext
    intro V f hf
    exact (hz' V f _ _ (Classical.choose_spec (Classical.choose_spec hf))).trans
      ((hT' S hS).valid_glue ha f hf).symm

def compareApp {U : Cᵒᵖ} (t : T.carrier.obj.obj U) : T'.carrier.obj.obj U :=
  (existsUnique_compare b c t).choose

theorem compareApp_restrict_value {U V : C} (f : V ⟶ U)
    (t : T.carrier.obj.obj (op U))
    (p : P.carrier.obj.obj (op V)) (q : Q.carrier.obj.obj (op V))
    (h : b.app p q = T.carrier.obj.map f.op t) :
    T'.carrier.obj.map f.op (compareApp b c t) = c.app p q :=
  (existsUnique_compare b c t).choose_spec.1 V f p q h

theorem compareApp_naturality {U V : Cᵒᵖ} (f : U ⟶ V)
    (t : T.carrier.obj.obj U) :
    T'.carrier.obj.map f (compareApp b c t) =
      compareApp b c (T.carrier.obj.map f t) := by
  apply (existsUnique_compare b c (T.carrier.obj.map f t)).choose_spec.2
  intro W g p q hpq
  rw [← Functor.map_comp_apply] at hpq
  rw [← Functor.map_comp_apply]
  exact compareApp_restrict_value b c (g ≫ f.unop) t p q hpq

theorem compareApp_pair {U : Cᵒᵖ}
    (p : P.carrier.obj.obj U) (q : Q.carrier.obj.obj U) :
    compareApp b c (b.app p q) = c.app p q := by
  have h := compareApp_restrict_value b c (𝟙 U.unop) (b.app p q) p q
    (by simp)
  change T'.carrier.obj.map (𝟙 U) (compareApp b c (b.app p q)) = c.app p q at h
  exact (ConcreteCategory.congr_hom (T'.carrier.obj.map_id U)
    (compareApp b c (b.app p q))).symm.trans h

theorem compareApp_equivariant {U : Cᵒᵖ}
    (a : F.obj.obj U) (t : T.carrier.obj.obj U) :
    compareApp b c (T.act a t) = T'.act a (compareApp b c t) := by
  have hT' : Presieve.IsSheaf J T'.carrier.obj :=
    (isSheaf_iff_isSheaf_of_type J T'.carrier.obj).mp T'.carrier.property
  apply (hT' (b.imageSieve t) (b.imageSieve_mem t)).isSeparatedFor.ext
  intro V f hf
  obtain ⟨p, q, hpq⟩ := hf
  rw [T'.act_naturality]
  have hshift : b.app (P.act (F.obj.map f.op a) p) q =
      T.carrier.obj.map f.op (T.act a t) := by
    rw [b.equivariant_left, hpq, T.act_naturality]
  exact (compareApp_restrict_value b c f (T.act a t) _ q hshift).trans
    ((c.equivariant_left _ p q).trans
      (congrArg (T'.act (F.obj.map f.op a)) (compareApp_restrict_value b c f t p q hpq).symm))

/-- The equivariant comparison of two targets of additive torsor pairings.
Local sections provide descent; no global trivialization is used. -/
def compareHom : AbelianSheafTorsor.Hom T T' where
  hom := ⟨{
    app := fun _ => ↾fun t => compareApp b c t
    naturality := by
      intro U V f
      apply ConcreteCategory.ext_apply
      intro t
      exact (compareApp_naturality b c f t).symm }⟩
  equivariant := compareApp_equivariant b c

end Ladic.AbelianSheafTorsor.Pairing
