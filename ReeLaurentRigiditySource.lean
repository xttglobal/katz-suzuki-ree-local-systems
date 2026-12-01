/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import ReeKatzOriginalAffineEndpoint
import Ladic.FiniteEtaleFiberExtensionTransport
import Ree.ActualGenericLaurentBasepointComparison

/-! Inertia at a lifted geometric point of a finite étale cover.
A field automorphism fixing the punctured base lifts precisely when it
fixes the chosen geometric point upstairs. The proof uses all finite étale
fibers and works for the full automorphism group of the field. -/
noncomputable section
namespace Ree.RigidityInertia
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry Ladic
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 550000
universe u
variable {K L : Type u} [Field K] [IsAlgClosed K] [Field L] [IsAlgClosed L]
variable {X Y : Scheme.{u}}

def fieldLoop (b : Spec (.of K) ⟶ X) (i : CommRingCat.of K ⟶ CommRingCat.of L)
    (z : Spec (.of L) ⟶ X) (h : Spec.map i ≫ b=z)
    (s : Spec (.of L) ≅ Spec (.of L)) (hs : s.hom ≫ z=z) : FiniteEtaleFundamentalGroup b :=
  Aut.autMulEquivOfIso (finiteEtaleFiberExtensionTransport b i z h).symm
    (finiteEtaleFiberPrecompose z s hs)

theorem fieldLoop_val (b : Spec (.of K) ⟶ X) (i : CommRingCat.of K ⟶ CommRingCat.of L)
    (z : Spec (.of L) ⟶ X) (h : Spec.map i ≫ b=z)
    (s : Spec (.of L) ≅ Spec (.of L)) (hs : s.hom ≫ z=z)
    (V : FiniteEtaleOver X) (p : (finiteEtaleGeometricFiber b).obj V) :
    Spec.map i ≫ ((fieldLoop b i z h s hs).hom.app V p).val=s.hom ≫ Spec.map i ≫ p.val := by
  let e := finiteEtaleFiberExtensionTransport b i z h
  let a := finiteEtaleFiberPrecompose z s hs
  let E := (e.app V).toEquiv
  have he : e.hom.app V ((fieldLoop b i z h s hs).hom.app V p)=a.hom.app V (e.hom.app V p) := by
    change E (E.symm (a.hom.app V (E p)))=_
    exact E.apply_symm_apply _
  have eq := congrArg Subtype.val he
  rw [finiteEtaleFiberExtensionTransport_apply] at eq
  change _=s.hom ≫ (e.hom.app V p).val at eq
  rw [finiteEtaleFiberExtensionTransport_apply] at eq
  exact eq

omit [IsAlgClosed L] in
private theorem points_ext (b : Spec (.of K) ⟶ X) (i : CommRingCat.of K ⟶ CommRingCat.of L)
    (V : FiniteEtaleOver X) {p q : (finiteEtaleGeometricFiber b).obj V}
    (h : Spec.map i ≫ p.val=Spec.map i ≫ q.val) : p=q := by
  let e := finiteEtaleFiberExtensionIso b i
  apply (e.app V).toEquiv.injective
  exact Subtype.ext h

def pointedMap (f : Y ⟶ X) (b : Spec (.of K) ⟶ Y) {c : Spec (.of K) ⟶ X}
    (hc : b ≫ f=c) : FiniteEtaleFundamentalGroup b →* FiniteEtaleFundamentalGroup c :=
  (Aut.autMulEquivOfIso (eqToIso (congrArg finiteEtaleGeometricFiber hc))).toMonoidHom.comp
    (finiteEtaleBaseChangeFundamentalGroupMap f b)

theorem fieldLoop_map (f : Y ⟶ X) (b : Spec (.of K) ⟶ Y) (c : Spec (.of K) ⟶ X)
    (hc : b ≫ f=c) (i : CommRingCat.of K ⟶ CommRingCat.of L) (z : Spec (.of L) ⟶ Y)
    (hz : Spec.map i ≫ b=z) (w : Spec (.of L) ⟶ X) (hw : z ≫ f=w)
    (hdown : Spec.map i ≫ c=w) (s : Spec (.of L) ≅ Spec (.of L))
    (hs : s.hom ≫ z=z) (hsw : s.hom ≫ w=w) :
    pointedMap f b hc (fieldLoop b i z hz s hs)=fieldLoop c i w hdown s hsw := by
  subst c w
  apply Iso.ext
  apply NatTrans.ext
  funext V
  apply ConcreteCategory.hom_ext
  intro p
  apply points_ext (b ≫ f) i V
  change Spec.map i ≫ ((finiteEtaleBaseChangeFundamentalGroupMap f b (fieldLoop b i z hz s hs)).hom.app V p).val=_
  rw [fieldLoop_val,finiteEtaleBaseChangeFundamentalGroupMap_apply,←Category.assoc,fieldLoop_val]
  simp only [Category.assoc]
  change s.hom ≫ Spec.map i ≫ (pullback.lift p.val b p.property) ≫ pullback.fst V.hom f=_
  rw [pullback.lift_fst]

private def coverObject (f : Y ⟶ X) [IsFinite f] [Etale f] : FiniteEtaleOver X :=
  MorphismProperty.Over.mk ⊤ f ⟨inferInstance,inferInstance⟩

theorem pointedMap_fixed (f : Y ⟶ X) [IsFinite f] [Etale f] (b : Spec (.of K) ⟶ Y)
    (c : Spec (.of K) ⟶ X) (hc : b ≫ f=c) (a : FiniteEtaleFundamentalGroup b) :
    ((pointedMap f b hc a).hom.app (coverObject f) ⟨b,hc⟩).val=b := by
  subst c
  let U := coverObject (𝟙 Y)
  let V := coverObject f
  let d : U ⟶ (finiteEtaleBaseChange f).obj V := MorphismProperty.Over.homMk
    (pullback.lift (𝟙 Y) (𝟙 Y) (by rfl)) (by exact pullback.lift_snd _ _ _)
  let v : (finiteEtaleGeometricFiber b).obj U := ⟨b,Category.comp_id _⟩
  have one : a.hom.app U v=v := by
    apply Subtype.ext
    exact (Category.comp_id _).symm.trans (a.hom.app U v).property
  let p : (finiteEtaleGeometricFiber (b ≫ f)).obj V := ⟨b,rfl⟩
  let q := (finiteEtaleBaseChangeFiberEquiv f b V).symm p
  have diagonal : (finiteEtaleGeometricFiber b).map d v=q := by
    apply Subtype.ext
    change b ≫ pullback.lift (𝟙 Y) (𝟙 Y) _=pullback.lift b b _
    apply pullback.hom_ext <;> simp
  have fixed : a.hom.app _ q=q := by
    rw [←diagonal]
    have h := ConcreteCategory.congr_hom (a.hom.naturality d) v
    change a.hom.app _ ((finiteEtaleGeometricFiber b).map d v)=(finiteEtaleGeometricFiber b).map d (a.hom.app U v) at h
    rwa [one] at h
  change ((finiteEtaleBaseChangeFundamentalGroupMap f b a).hom.app V p).val=b
  rw [finiteEtaleBaseChangeFundamentalGroupMap_apply]
  change (a.hom.app _ q).val ≫ _=_
  rw [fixed]
  exact pullback.lift_fst _ _ _

/-- The preimage of the whole pointed-cover subgroup is precisely the
stabilizer of the lifted local point. -/
theorem fieldLoop_mem_range_iff (f : Y ⟶ X) [IsFinite f] [Etale f]
    (b : Spec (.of K) ⟶ Y) (c : Spec (.of K) ⟶ X) (hc : b ≫ f=c)
    (i : CommRingCat.of K ⟶ CommRingCat.of L) (w : Spec (.of L) ⟶ X) (hw : Spec.map i ≫ c=w)
    (s : Spec (.of L) ≅ Spec (.of L)) (hsw : s.hom ≫ w=w) :
    fieldLoop c i w hw s hsw ∈ (pointedMap f b hc).range ↔ s.hom ≫ Spec.map i ≫ b=Spec.map i ≫ b := by
  constructor
  · rintro ⟨a,ha⟩
    have fixed := pointedMap_fixed f b c hc a
    rw [ha] at fixed
    exact (fieldLoop_val c i w hw s hsw (coverObject f) ⟨b,hc⟩).symm.trans
      (congrArg (fun k => Spec.map i ≫ k) fixed)
  · intro hs
    exact ⟨fieldLoop b i _ rfl s hs,fieldLoop_map f b c hc i _ rfl w
      (by rw [Category.assoc,hc,hw]) hw s hs hsw⟩

end Ree.RigidityInertia
