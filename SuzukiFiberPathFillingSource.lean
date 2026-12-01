/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import SuzukiGrossMonodromyGeometry
import Ladic.FiniteEtaleFiberExtensionTransport

/-! Naturality of pointed finite étale fundamental groups with respect
to étale paths and extension of geometric fields. -/
noncomputable section
namespace Suzuki.GrossMonodromy
open CategoryTheory AlgebraicGeometry Ladic
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 500000

theorem pathAut_trans {V : Type*} [Category V] {X Y Z : V}
    (a : X ≅ Y) (b : Y ≅ Z) (g : Aut X) :
    Aut.autMulEquivOfIso (a ≪≫ b) g = Aut.autMulEquivOfIso b (Aut.autMulEquivOfIso a g) := by
  apply Iso.ext
  simp [Aut.autMulEquivOfIso, Category.assoc]

variable {X Y : Scheme} {L Ω : Type} [Field L] [Field Ω] [IsAlgClosed L] [IsAlgClosed Ω]
    (f : X ⟶ Y)
def fillingPointedMap {M : Type} [Field M] [IsAlgClosed M]
    (t : Spec (.of M) ⟶ X) (u : Spec (.of M) ⟶ Y) (ht : t ≫ f = u) :
    FiniteEtaleFundamentalGroup t →* FiniteEtaleFundamentalGroup u :=
  (Aut.autMulEquivOfIso (eqToIso (congrArg finiteEtaleGeometricFiber ht))).toMonoidHom.comp
    (finiteEtaleBaseChangeFundamentalGroupMap f t)

variable (t : Spec (.of L) ⟶ X) (z : Spec (.of Ω) ⟶ X)
    (u : Spec (.of L) ⟶ Y) (y : Spec (.of Ω) ⟶ Y) (ht : t ≫ f = u) (hz : z ≫ f = y)
    (path : finiteEtaleGeometricFiber t ≅ finiteEtaleGeometricFiber z)

def fillingPathImage : finiteEtaleGeometricFiber u ≅ finiteEtaleGeometricFiber y :=
  (eqToIso (congrArg finiteEtaleGeometricFiber ht)).symm ≪≫
    (finiteEtaleBaseChangeFiberIso f t).symm ≪≫ Functor.isoWhiskerLeft (finiteEtaleBaseChange f) path ≪≫
    finiteEtaleBaseChangeFiberIso f z ≪≫ eqToIso (congrArg finiteEtaleGeometricFiber hz)

theorem fillingPathImage_action (a : FiniteEtaleFundamentalGroup t) :
    fillingPointedMap f z y hz (Aut.autMulEquivOfIso path a) =
      Aut.autMulEquivOfIso (fillingPathImage f t z u y ht hz path) (fillingPointedMap f t u ht a) := by
  subst u y
  apply Iso.ext
  apply NatTrans.ext
  funext V
  change (finiteEtaleBaseChangeFiberIso f z).inv.app V ≫
    ((path.inv ≫ a.hom ≫ path.hom).app ((finiteEtaleBaseChange f).obj V)) ≫
    (finiteEtaleBaseChangeFiberIso f z).hom.app V = _
  simp [fillingPointedMap,fillingPathImage,finiteEtaleBaseChangeFundamentalGroupMap,
    Aut.autMulEquivOfIso,Functor.mapAut,Category.assoc]
  rfl

theorem fillingPointed_precompose (s : Spec (.of L) ≅ Spec (.of L)) (hs : s.hom ≫ t = t)
    (hy : s.hom ≫ u = u) :
    fillingPointedMap f t u ht (finiteEtaleFiberPrecompose t s hs) = finiteEtaleFiberPrecompose u s hy := by
  subst u
  exact finiteEtaleBaseChangeFundamentalGroupMap_precompose f t s hs

theorem fillingExtension_precompose {S : Scheme} (b : Spec (.of L) ⟶ S)
    (j : CommRingCat.of L ⟶ CommRingCat.of Ω) (x : Spec (.of Ω) ⟶ S) (hx : Spec.map j ≫ b = x)
    (s : Spec (.of L) ≅ Spec (.of L)) (r : Spec (.of Ω) ≅ Spec (.of Ω))
    (hs : s.hom ≫ b = b) (hr : r.hom ≫ x = x) (lift : r.hom ≫ Spec.map j = Spec.map j ≫ s.hom) :
    Aut.autMulEquivOfIso (finiteEtaleFiberExtensionTransport b j x hx) (finiteEtaleFiberPrecompose b s hs)
      = finiteEtaleFiberPrecompose x r hr := by
  let e := finiteEtaleFiberExtensionTransport b j x hx
  apply Iso.ext
  apply NatTrans.ext
  funext V
  apply ConcreteCategory.hom_ext
  intro p
  obtain ⟨q,rfl⟩ := (e.app V).toEquiv.surjective p
  change (e.app V).toEquiv ((finiteEtaleFiberPrecompose b s hs).hom.app V
    ((e.app V).toEquiv.symm ((e.app V).toEquiv q))) = _
  rw [Equiv.symm_apply_apply]
  apply Subtype.ext
  change (e.hom.app V _).val = r.hom ≫ (e.hom.app V q).val
  rw [finiteEtaleFiberExtensionTransport_apply,finiteEtaleFiberExtensionTransport_apply]
  change Spec.map j ≫ s.hom ≫ q.val = r.hom ≫ Spec.map j ≫ q.val
  rw [←Category.assoc r.hom,lift,Category.assoc]

end Suzuki.GrossMonodromy
