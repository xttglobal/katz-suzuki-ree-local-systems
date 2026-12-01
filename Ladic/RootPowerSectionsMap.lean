/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import Mathlib.Algebra.Category.Grp.Basic
public import Mathlib.Algebra.Category.Ring.Basic
public import Mathlib.RingTheory.RootsOfUnity.Basic

/-! Power transitions transported through abstract natural section
isomorphisms. This proof does not unfold any categorical sheaf kernel. -/

@[expose] public noncomputable section
open CategoryTheory Opposite
universe u v w
namespace Ladic
/-- The root-group power transition exists over every commutative ring,
not only the base field used to choose primitive roots. -/
def ringRootPowerTransition (A : Type w) [CommRing A] (ℓ r : ℕ) :
    rootsOfUnity (ℓ ^ (r + 1)) A →* rootsOfUnity (ℓ ^ r) A where
  toFun x := ⟨x.1 ^ ℓ, by
    change (x.1 ^ ℓ) ^ (ℓ ^ r) = 1
    rw [← pow_mul, ← pow_succ']
    exact x.2⟩
  map_one' := by apply Subtype.ext; exact one_pow ℓ
  map_mul' x y := by apply Subtype.ext; exact mul_pow x.1 y.1 ℓ

variable {C : Type u} [Category.{v} C]

/-- Conjugating the root power by natural section isomorphisms produces
a natural transformation between arbitrary abelian presheaves. -/
def rootPowerSectionsMap (A : Cᵒᵖ ⥤ CommRingCat.{w}) (S T : Cᵒᵖ ⥤ Ab.{w}) (ℓ r : ℕ)
    (eS : ∀ U, S.obj U ≅ AddCommGrpCat.of (Additive (rootsOfUnity (ℓ ^ (r + 1)) (A.obj U))))
    (eT : ∀ U, T.obj U ≅ AddCommGrpCat.of (Additive (rootsOfUnity (ℓ ^ r) (A.obj U))))
    (hS : ∀ {U V : Cᵒᵖ} (f : U ⟶ V) (z : S.obj U),
      ((eS V).hom (S.map f z)).toMul.val = Units.map (A.map f).hom ((eS U).hom z).toMul.val)
    (hT : ∀ {U V : Cᵒᵖ} (f : U ⟶ V) (z : T.obj U),
      ((eT V).hom (T.map f z)).toMul.val = Units.map (A.map f).hom ((eT U).hom z).toMul.val) :
    S ⟶ T where
  app U := (eS U).hom ≫ AddCommGrpCat.ofHom (ringRootPowerTransition (A.obj U) ℓ r).toAdditive ≫
    (eT U).inv
  naturality {U V} f := by
    ext z
    apply (eT V).addCommGroupIsoToAddEquiv.injective
    apply Additive.ext
    apply Subtype.ext
    change ((eT V).hom ((eT V).inv
        (Additive.ofMul (ringRootPowerTransition (A.obj V) ℓ r
          ((eS V).hom (S.map f z)).toMul)))).toMul.val =
      ((eT V).hom (T.map f ((eT U).inv
        (Additive.ofMul (ringRootPowerTransition (A.obj U) ℓ r ((eS U).hom z).toMul))))).toMul.val
    rw [hT]
    simp only [Iso.inv_hom_id_apply]
    change (((eS V).hom (S.map f z)).toMul.val) ^ ℓ =
      Units.map (A.map f).hom ((((eS U).hom z).toMul.val) ^ ℓ)
    rw [hS, map_pow]

/-- The inverse coordinate map respects an abstract inclusion into units. -/
theorem rootSections_inclusion_inverse (A : CommRingCat.{w}) (n : ℕ) (S : Ab.{w})
    (e : S ≅ AddCommGrpCat.of (Additive (rootsOfUnity n A)))
    (i : S ⟶ AddCommGrpCat.of (Additive Aˣ))
    (hi : ∀ z, ((e.hom z).toMul).val = (i z).toMul)
    (b : Additive (rootsOfUnity n A)) :
    (i (e.inv b)).toMul = b.toMul.val := by
  rw [← hi, Iso.inv_hom_id_apply]
  rfl

/-- Inclusion compatibility of the conjugated transition, before
specialization to any chosen kernel sheaves. -/
theorem rootPowerSectionsMap_inclusion
    (A : Cᵒᵖ ⥤ CommRingCat.{w}) (S T G : Cᵒᵖ ⥤ Ab.{w}) (ℓ r : ℕ)
    (eS : ∀ U, S.obj U ≅ AddCommGrpCat.of (Additive (rootsOfUnity (ℓ ^ (r + 1)) (A.obj U))))
    (eT : ∀ U, T.obj U ≅ AddCommGrpCat.of (Additive (rootsOfUnity (ℓ ^ r) (A.obj U))))
    (hS : ∀ {U V : Cᵒᵖ} (f : U ⟶ V) (z : S.obj U),
      ((eS V).hom (S.map f z)).toMul.val = Units.map (A.map f).hom ((eS U).hom z).toMul.val)
    (hT : ∀ {U V : Cᵒᵖ} (f : U ⟶ V) (z : T.obj U),
      ((eT V).hom (T.map f z)).toMul.val = Units.map (A.map f).hom ((eT U).hom z).toMul.val)
    (eG : ∀ U, G.obj U ≅ AddCommGrpCat.of (Additive (A.obj U)ˣ))
    (iS : S ⟶ G) (iT : T ⟶ G) (p : G ⟶ G)
    (hiS : ∀ U z, ((eS U).hom z).toMul.val = ((eG U).hom (iS.app U z)).toMul)
    (hiT : ∀ U z, ((eT U).hom z).toMul.val = ((eG U).hom (iT.app U z)).toMul)
    (hp : ∀ U (z : G.obj U),
      let z' : Additive ((A.obj U)ˣ) := (eG U).hom z
      let p' : Additive ((A.obj U)ˣ) := (eG U).hom (p.app U z)
      p'.toMul = z'.toMul ^ ℓ) :
    rootPowerSectionsMap A S T ℓ r eS eT hS hT ≫ iT = iS ≫ p := by
  apply NatTrans.ext
  funext U
  apply AddCommGrpCat.ext
  intro z
  let src : Additive (rootsOfUnity (ℓ ^ (r + 1)) (A.obj U)) := (eS U).hom z
  let image : T.obj U := (rootPowerSectionsMap A S T ℓ r eS eT hS hT).app U z
  let tgt : Additive (rootsOfUnity (ℓ ^ r) (A.obj U)) := (eT U).hom image
  let left : Additive ((A.obj U)ˣ) := (eG U).hom (iT.app U image)
  let right : Additive ((A.obj U)ˣ) := (eG U).hom (p.app U (iS.app U z))
  let base : Additive ((A.obj U)ˣ) := (eG U).hom (iS.app U z)
  have hleft : tgt.toMul.val = left.toMul := hiT U image
  have hbase : src.toMul.val = base.toMul := hiS U z
  have hright : right.toMul = base.toMul ^ ℓ := hp U (iS.app U z)
  have htgt : tgt = Additive.ofMul (ringRootPowerTransition (A.obj U) ℓ r src.toMul) := by
    change (eT U).hom ((eT U).inv _) = _
    exact Iso.inv_hom_id_apply (eT U) _
  have hvalue : tgt.toMul.val = src.toMul.val ^ ℓ :=
    congrArg (fun b : Additive (rootsOfUnity (ℓ ^ r) (A.obj U)) => b.toMul.val) htgt
  apply (eG U).addCommGroupIsoToAddEquiv.injective
  change left = right
  apply (Additive.toMul (α := (A.obj U)ˣ)).injective
  calc
    left.toMul = tgt.toMul.val := hleft.symm
    _ = src.toMul.val ^ ℓ := hvalue
    _ = base.toMul ^ ℓ := congrArg (fun a : (A.obj U)ˣ => a ^ ℓ) hbase
    _ = right.toMul := hright.symm

/-- Naturality of the constant-root insertion with respect to power,
proved in abstract coordinates without concrete sheaf kernel expansion. -/
theorem rootPowerSectionsMap_constant_square
    (A : Cᵒᵖ ⥤ CommRingCat.{w}) (S T : Cᵒᵖ ⥤ Ab.{w}) (ℓ r : ℕ)
    (eS : ∀ U, S.obj U ≅ AddCommGrpCat.of (Additive (rootsOfUnity (ℓ ^ (r + 1)) (A.obj U))))
    (eT : ∀ U, T.obj U ≅ AddCommGrpCat.of (Additive (rootsOfUnity (ℓ ^ r) (A.obj U))))
    (hS : ∀ {U V : Cᵒᵖ} (f : U ⟶ V) (z : S.obj U),
      ((eS V).hom (S.map f z)).toMul.val = Units.map (A.map f).hom ((eS U).hom z).toMul.val)
    (hT : ∀ {U V : Cᵒᵖ} (f : U ⟶ V) (z : T.obj U),
      ((eT V).hom (T.map f z)).toMul.val = Units.map (A.map f).hom ((eT U).hom z).toMul.val)
    (K : Type w) [CommRing K] (c : ∀ U, K →+* A.obj U)
    (a : (Functor.const Cᵒᵖ).obj (AddCommGrpCat.of (Additive (rootsOfUnity (ℓ ^ (r + 1)) K))) ⟶ S)
    (b : (Functor.const Cᵒᵖ).obj (AddCommGrpCat.of (Additive (rootsOfUnity (ℓ ^ r) K))) ⟶ T)
    (ha : ∀ U (z : Additive (rootsOfUnity (ℓ ^ (r + 1)) K)),
      ((eS U).hom (a.app U z)).toMul.val = Units.map (c U).toMonoidHom z.toMul.val)
    (hb : ∀ U (z : Additive (rootsOfUnity (ℓ ^ r) K)),
      ((eT U).hom (b.app U z)).toMul.val = Units.map (c U).toMonoidHom z.toMul.val) :
    (Functor.const Cᵒᵖ).map (AddCommGrpCat.ofHom (ringRootPowerTransition K ℓ r).toAdditive) ≫ b =
      a ≫ rootPowerSectionsMap A S T ℓ r eS eT hS hT := by
  apply NatTrans.ext
  funext U
  apply AddCommGrpCat.ext
  intro z
  let z' : Additive (rootsOfUnity (ℓ ^ (r + 1)) K) := z
  apply (eT U).addCommGroupIsoToAddEquiv.injective
  apply Additive.ext
  apply Subtype.ext
  change ((eT U).hom (b.app U (Additive.ofMul (ringRootPowerTransition K ℓ r z'.toMul)))).toMul.val =
    ((eT U).hom ((eT U).inv (Additive.ofMul
      (ringRootPowerTransition (A.obj U) ℓ r ((eS U).hom (a.app U z')).toMul)))).toMul.val
  rw [hb, Iso.inv_hom_id_apply]
  change Units.map (c U).toMonoidHom (z'.toMul.val ^ ℓ) =
    (((eS U).hom (a.app U z')).toMul.val) ^ ℓ
  rw [ha, map_pow]

/-- The concrete unit-coordinate inclusion is injective, without any
categorical kernel instance search. -/
theorem rootSections_inclusion_injective (A : CommRingCat.{w}) (n : ℕ) (S : Ab.{w})
    (e : S ≅ AddCommGrpCat.of (Additive (rootsOfUnity n A)))
    (i : S ⟶ AddCommGrpCat.of (Additive Aˣ))
    (hi : ∀ z, ((e.hom z).toMul).val = (i z).toMul) : Function.Injective i := by
  intro x y h
  apply e.addCommGroupIsoToAddEquiv.injective
  apply Additive.ext
  apply Subtype.ext
  exact (hi x).trans ((congrArg (Additive.toMul (α := Aˣ)) h).trans (hi y).symm)

/-- Verify a constant-root square through its monomorphic inclusion. The
transition itself stays an abstract morphism throughout. -/
theorem rootConstantSquare_of_inclusion
    (A : Cᵒᵖ ⥤ CommRingCat.{w}) (S T G : Cᵒᵖ ⥤ Ab.{w})
    (K : Type w) [CommRing K] (m n ℓ : ℕ)
    (c : ∀ U, K →+* A.obj U)
    (d : Additive (rootsOfUnity m K) →+ Additive (rootsOfUnity n K))
    (hd : ∀ z, (d z).toMul.val = z.toMul.val ^ ℓ)
    (a : (Functor.const Cᵒᵖ).obj (AddCommGrpCat.of (Additive (rootsOfUnity m K))) ⟶ S)
    (b : (Functor.const Cᵒᵖ).obj (AddCommGrpCat.of (Additive (rootsOfUnity n K))) ⟶ T)
    (iS : S ⟶ G) (iT : T ⟶ G)
    (hiT : ∀ U, Function.Injective (iT.app U)) (t : S ⟶ T) (p : G ⟶ G)
    (ht : t ≫ iT = iS ≫ p)
    (eG : ∀ U, G.obj U ≅ AddCommGrpCat.of (Additive ((A.obj U)ˣ)))
    (ha : ∀ U (z : Additive (rootsOfUnity m K)),
      let v : Additive ((A.obj U)ˣ) := (eG U).hom (iS.app U (a.app U z))
      v.toMul = Units.map (c U).toMonoidHom z.toMul.val)
    (hb : ∀ U (z : Additive (rootsOfUnity n K)),
      let v : Additive ((A.obj U)ˣ) := (eG U).hom (iT.app U (b.app U z))
      v.toMul = Units.map (c U).toMonoidHom z.toMul.val)
    (hp : ∀ U (z : G.obj U),
      let v : Additive ((A.obj U)ˣ) := (eG U).hom z
      let v' : Additive ((A.obj U)ˣ) := (eG U).hom (p.app U z)
      v'.toMul = v.toMul ^ ℓ) :
    (Functor.const Cᵒᵖ).map (AddCommGrpCat.ofHom d) ≫ b = a ≫ t := by
  have h : ((Functor.const Cᵒᵖ).map (AddCommGrpCat.ofHom d) ≫ b) ≫ iT =
      (a ≫ iS) ≫ p := by
    apply NatTrans.ext
    funext U
    apply AddCommGrpCat.ext
    intro z
    let z' : Additive (rootsOfUnity m K) := z
    let left : Additive ((A.obj U)ˣ) := (eG U).hom (iT.app U (b.app U (d z')))
    let base : Additive ((A.obj U)ˣ) := (eG U).hom (iS.app U (a.app U z'))
    let right : Additive ((A.obj U)ˣ) := (eG U).hom (p.app U (iS.app U (a.app U z')))
    have hleft : left.toMul = Units.map (c U).toMonoidHom (d z').toMul.val := hb U (d z')
    have hbase : base.toMul = Units.map (c U).toMonoidHom z'.toMul.val := ha U z'
    have hright : right.toMul = base.toMul ^ ℓ := hp U (iS.app U (a.app U z'))
    apply (eG U).addCommGroupIsoToAddEquiv.injective
    change left = right
    apply (Additive.toMul (α := (A.obj U)ˣ)).injective
    calc
      left.toMul = Units.map (c U).toMonoidHom (d z').toMul.val := hleft
      _ = Units.map (c U).toMonoidHom (z'.toMul.val ^ ℓ) := congrArg _ (hd z')
      _ = (Units.map (c U).toMonoidHom z'.toMul.val) ^ ℓ := map_pow _ _ _
      _ = base.toMul ^ ℓ := congrArg (fun a : (A.obj U)ˣ => a ^ ℓ) hbase.symm
      _ = right.toMul := hright.symm
  have hcomp : ((Functor.const Cᵒᵖ).map (AddCommGrpCat.ofHom d) ≫ b) ≫ iT =
      (a ≫ t) ≫ iT := h.trans (by rw [Category.assoc, ← ht, ← Category.assoc])
  apply NatTrans.ext
  funext U
  apply AddCommGrpCat.ext
  intro z
  apply hiT U
  exact ConcreteCategory.congr_hom (NatTrans.congr_app hcomp U) z

end Ladic
