/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import Ree.ActualMarkedGmDegreeDStalkMonodromy
public import Ree.ActualGenericLaurentEmbedding
public import Ree.ActualLaurentInertiaGlobalDiagram
public import Ladic.TorsorFiberMonodromyBasepoint

/-! The original Laurent absolute Galois action is transported to the original
marked Gm geometric point and acts on the degree-D coefficient stalk. Its
torsor quotient is the produced surjective original Borel quotient. Arithmetic
Frobenius and original Fourier-sheaf comparison remain separate. -/

@[expose] public noncomputable section
namespace Ree.RationalEquationField
open CategoryTheory AlgebraicGeometry Ladic
set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true

abbrev reeMarkedGmLaurentBasePoint {n : ℕ} (hn : 1 ≤ n) :=
  reeLaurentFreePoint n ≫ reeActualMarkedGmCover hn

def reeMarkedGmLaurentFiberPoint {n : ℕ} (hn : 1 ≤ n) :
    (finiteEtaleGeometricFiber (reeMarkedGmLaurentBasePoint hn)).obj
      (reeMarkedGmFiniteEtaleObject hn) := ⟨reeLaurentFreePoint n, rfl⟩

theorem reeMarkedGmLaurentFiber_regular {n : ℕ} (hn : 1 ≤ n) :
    Function.Bijective (fun g : ReeMatrixGroup n =>
      (finiteEtaleGeometricFiber (reeMarkedGmLaurentBasePoint hn)).map
        (reeMarkedGmDeckAction hn g).hom (reeMarkedGmLaurentFiberPoint hn)) := by
  constructor
  · intro g h he
    have hv := congrArg Subtype.val he
    apply (reeFreeFiniteEtaleFiber_regular n (reeLaurentFreePoint n)).1
    apply Subtype.ext
    exact hv
  · intro r
    have hr : r.val ≫ reeFreeCover n = reeFreeFiberBasePoint n (reeLaurentFreePoint n) := by
      apply (cancel_mono (reeGmMarkedNormalization hn).openIso.hom).mp
      change (r.val ≫ reeFreeCover n) ≫ (reeGmMarkedNormalization hn).openIso.hom =
        (reeLaurentFreePoint n ≫ reeFreeCover n) ≫ (reeGmMarkedNormalization hn).openIso.hom
      rw [Category.assoc, Category.assoc]
      exact r.property
    obtain ⟨g, hg⟩ := (reeFreeFiniteEtaleFiber_regular n (reeLaurentFreePoint n)).2 ⟨r.val, hr⟩
    have hv := congrArg Subtype.val hg
    exact ⟨g, Subtype.ext hv⟩

def reeMarkedGmGenericLaurentFiberIso {n : ℕ} (hn : 1 ≤ n) :
    finiteEtaleGeometricFiber (reeMarkedGmBasePoint hn) ≅
      finiteEtaleGeometricFiber (reeMarkedGmLaurentBasePoint hn) :=
  finiteEtaleFiberExtensionTransport (reeMarkedGmBasePoint hn)
    (CommRingCat.ofHom (reeGenericToLaurentClosure n).toRingHom)
    (reeMarkedGmLaurentBasePoint hn) (by
      change (Spec.map (CommRingCat.ofHom (reeGenericToLaurentClosure n).toRingHom) ≫
        reeFreeGenericPoint n) ≫ reeActualMarkedGmCover hn = _
      rw [reeGenericToLaurentClosure_freePoint])

theorem reeMarkedGmGenericLaurentFiberIso_point {n : ℕ} (hn : 1 ≤ n) :
    (reeMarkedGmGenericLaurentFiberIso hn).hom.app (reeMarkedGmFiniteEtaleObject hn)
      (reeMarkedGmFiberPoint hn) = reeMarkedGmLaurentFiberPoint hn := by
  apply Subtype.ext
  exact (finiteEtaleFiberExtensionTransport_apply
    (reeMarkedGmBasePoint hn)
    (CommRingCat.ofHom (reeGenericToLaurentClosure n).toRingHom)
    (reeMarkedGmLaurentBasePoint hn) _
    (reeMarkedGmFiniteEtaleObject hn) (reeMarkedGmFiberPoint hn)).trans
      (reeGenericToLaurentClosure_freePoint n)

def reeMarkedGmLaurentGaloisFiberAutomorphism {n : ℕ} (hn : 1 ≤ n)
    (σ : ReeLaurentAbsoluteGaloisGroup n) :
    FiniteEtaleFundamentalGroup (reeMarkedGmLaurentBasePoint hn) :=
  finiteEtaleFiberPrecompose (reeMarkedGmLaurentBasePoint hn)
    (reeLaurentGaloisSpecIso n σ) (by
      simpa only [reeMarkedGmLaurentBasePoint, reeActualMarkedGmCover,
        reeFreeFiberBasePoint, Category.assoc] using
        congrArg (fun f => f ≫ (reeGmMarkedNormalization hn).openIso.hom)
          (reeLaurentGaloisSpecIso_freeBase n σ))

def reeMarkedGmLaurentGaloisFiberAction {n : ℕ} (hn : 1 ≤ n) :
    ReeLaurentAbsoluteGaloisGroup n →*
      FiniteEtaleFundamentalGroup (reeMarkedGmLaurentBasePoint hn) where
  toFun := reeMarkedGmLaurentGaloisFiberAutomorphism hn
  map_one' := by
    apply Iso.ext
    apply NatTrans.ext
    funext Y
    apply ConcreteCategory.hom_ext
    intro p
    apply Subtype.ext
    change Spec.map (CommRingCat.ofHom (RingHom.id (reeLaurentClosure n))) ≫ p.val = p.val
    change Spec.map (𝟙 (CommRingCat.of (reeLaurentClosure n))) ≫ p.val = p.val
    rw [Spec.map_id, Category.id_comp]
  map_mul' σ τ := by
    apply Iso.ext
    apply NatTrans.ext
    funext Y
    apply ConcreteCategory.hom_ext
    intro p
    apply Subtype.ext
    change Spec.map (CommRingCat.ofHom (σ * τ).toRingHom) ≫ p.val =
      Spec.map (CommRingCat.ofHom σ.toRingHom) ≫
        (Spec.map (CommRingCat.ofHom τ.toRingHom) ≫ p.val)
    rw [← Category.assoc]
    exact congrArg (fun f => f ≫ p.val)
      (Spec.map_comp (CommRingCat.ofHom τ.toRingHom) (CommRingCat.ofHom σ.toRingHom))

/-- This homomorphism is produced from the local absolute Galois
geometric action and the algebraic-closure embedding. -/
def reeMarkedGmLaurentInertiaToFundamentalGroup {n : ℕ} (hn : 1 ≤ n) :
    ReeLaurentAbsoluteGaloisGroup n →* FiniteEtaleFundamentalGroup (reeMarkedGmBasePoint hn) :=
  (Aut.autMulEquivOfIso (reeMarkedGmGenericLaurentFiberIso hn)).symm.toMonoidHom.comp
    (reeMarkedGmLaurentGaloisFiberAction hn)

/-- The original marked quotient, on the Laurent absolute Galois action,
is the original Borel inclusion. -/
theorem reeMarkedGmLaurentInertiaToFundamentalGroup_quotient {n : ℕ} (hn : 1 ≤ n)
    (σ : ReeLaurentAbsoluteGaloisGroup n) :
    reeMarkedGmMonodromy hn (reeMarkedGmLaurentInertiaToFundamentalGroup hn σ) =
      matrixGroupBorel n (reeLaurentInertiaQuotient n σ) := by
  let F := finiteEtaleGeometricFiber (reeMarkedGmLaurentBasePoint hn)
  let U := reeMarkedGmFiniteEtaleObject hn
  let p := reeMarkedGmLaurentFiberPoint hn
  let a := reeMarkedGmDeckAction hn
  let α := reeMarkedGmLaurentGaloisFiberAction hn σ
  have hm := torsorFiberMonodromy_iso U a (reeMarkedGmFiberPoint hn) p
    (reeMarkedGmFiber_regular hn) (reeMarkedGmLaurentFiber_regular hn)
    (reeMarkedGmGenericLaurentFiberIso hn) (reeMarkedGmGenericLaurentFiberIso_point hn) α
  refine hm.trans ?_
  let e := torsorFiberEquiv F U a p (reeMarkedGmLaurentFiber_regular hn)
  have hp : α.hom.app U p = e (matrixGroupBorel n (reeLaurentInertiaQuotient n σ))⁻¹ := by
    apply Subtype.ext
    exact reeLaurentGaloisSpecIso_freePoint n σ
  change (e.symm (α.hom.app U p))⁻¹ = _
  rw [hp, Equiv.symm_apply_apply, inv_inv]

/-- The original local boundary action on the coefficient stalk is
identified with the original Borel representation, rather than a
representation on an unrelated selected vector space. -/
theorem reeMarkedDegreeDLisseStalkAction_laurent {n ℓ : ℕ} [Fact ℓ.Prime]
    (hn : 1 ≤ n) (σ : ReeLaurentAbsoluteGaloisGroup n)
    (v : finiteEtaleCoefficientSheafGeometricStalk (reeMarkedGmBasePoint hn)
      (reeMarkedDegreeDLisseSheaf n ℓ hn)) :
    reeMarkedDegreeDLisseStalkEquivalence n ℓ hn
      (finiteEtaleCoefficientSheafGeometricStalkAction (reeMarkedGmBasePoint hn)
        (reeMarkedDegreeDLisseSheaf n ℓ hn)
          (reeMarkedGmLaurentInertiaToFundamentalGroup hn σ) v) =
      (matrixDegreeDRep (E := PadicComplex ℓ) n
        (matrixGroupBorel n (reeLaurentInertiaQuotient n σ)) :
        Matrix (Fin (D n)) (Fin (D n)) (PadicComplex ℓ)).mulVec
          (reeMarkedDegreeDLisseStalkEquivalence n ℓ hn v) := by
  rw [reeMarkedDegreeDLisseStalkEquivalence_nativeAction]
  change (matrixDegreeDRep (E := PadicComplex ℓ) n
    (reeMarkedGmMonodromy hn (reeMarkedGmLaurentInertiaToFundamentalGroup hn σ)) :
      Matrix (Fin (D n)) (Fin (D n)) (PadicComplex ℓ)).mulVec _ = _
  rw [reeMarkedGmLaurentInertiaToFundamentalGroup_quotient]

end Ree.RationalEquationField
