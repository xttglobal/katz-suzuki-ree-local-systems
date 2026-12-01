/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import SuzukiLissePointAction

/-! Realization on an affine open acts on the stalk of the ambient
sheaf. The comparison uses the point pullback composition isomorphism. -/
noncomputable section
namespace Suzuki.GrossMonodromy
open CategoryTheory AlgebraicGeometry Ladic Katz
set_option backward.isDefEq.respectTransparency false
set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 150000
set_option synthInstance.maxHeartbeats 3500

variable {E Ω : Type} [NormedField E] [Field Ω] [IsAlgClosed Ω] {X Y : Scheme}

def pointPullbackIso (f : X ⟶ Y) (x : Spec (.of Ω) ⟶ X) (y : Spec (.of Ω) ⟶ Y)
    (h : x ≫ f = y) (A : SheafOfModules (largeCoefficientRing Y E)) :
    (pointSections E x).obj ((largeCoefficientPullback E f).obj A) ≅ (pointSections E y).obj A :=
  (largeCoefficientGlobalSections E _).mapIso
    (((largeCoefficientPullbackCompIso E x f) ≪≫ eqToIso (congrArg (largeCoefficientPullback E) h)).app A)

/-- Naturality of the canonical composition isomorphism on geometric
point automorphisms. This single coherence concerns all sheaves of modules,
all morphisms, and all geometric points, independently of lissity. -/
def PointSectionPullbackCoherence (E : Type) [NormedField E] : Prop :=
  ∀ {Ω : Type} [Field Ω] [IsAlgClosed Ω] {X Y : Scheme} (f : X ⟶ Y)
    (x : Spec (.of Ω) ⟶ X) (y : Spec (.of Ω) ⟶ Y) (h : x ≫ f = y)
    (A : SheafOfModules (largeCoefficientRing Y E))
    (s : Spec (.of Ω) ≅ Spec (.of Ω)) (hs : s.hom ≫ x = x)
    (hy : s.hom ≫ y = y),
    (pointSectionsAction E x s.hom hs).app ((largeCoefficientPullback E f).obj A) ≫
      (pointPullbackIso f x y h A).hom =
    (pointPullbackIso f x y h A).hom ≫ (pointSectionsAction E y s.hom hy).app A

private theorem conjugate_of_commutes {M N : ModuleCat E} (e : M ≅ N) (a : M ⟶ M) (b : N ⟶ N)
    (commutes : a ≫ e.hom = e.hom ≫ b) : e.toLinearEquiv.conj a.hom = b.hom := by
  apply LinearMap.ext
  intro w
  have h := ConcreteCategory.congr_hom commutes (e.toLinearEquiv.symm w)
  change e.toLinearEquiv (a.hom (e.toLinearEquiv.symm w)) =
    b.hom (e.toLinearEquiv (e.toLinearEquiv.symm w)) at h
  rwa [LinearEquiv.apply_symm_apply] at h

private def transported {M N : ModuleCat E} {Γ : Type*} [Group Γ] (e : M ≅ N)
    (r : Representation E Γ M) : Representation E Γ N :=
  e.toLinearEquiv.conjRingEquiv.toMonoidHom.comp r

private def transportEquiv {M N : ModuleCat E} {Γ : Type*} [Group Γ] (e : M ≅ N)
    (r : Representation E Γ M) : Representation.Equiv r (transported e r) := by
  refine Representation.Equiv.mk e.toLinearEquiv fun g => ?_
  apply LinearMap.ext
  intro v
  change e.toLinearEquiv (r g v) = e.toLinearEquiv (r g (e.toLinearEquiv.symm (e.toLinearEquiv v)))
  rw [LinearEquiv.symm_apply_apply]

def ambientPointedAction (coherent : PointSectionPullbackCoherence E)
    (f : X ⟶ Y) (x : Spec (.of Ω) ⟶ X) (y : Spec (.of Ω) ⟶ Y) (h : x ≫ f = y)
    (A : SheafOfModules (largeCoefficientRing Y E)) (d : ℕ)
    (p : ContinuousPointedLisseAction E x ((largeCoefficientPullback E f).obj A) d) :
    LisseStalkMonodromy f x y h A where
  action := transported (pointPullbackIso f x y h A) p.action
  geometricPoint g s hs hg t ht he := by
    subst t
    refine (congrArg (transported (pointPullbackIso f x y h A) p.action) hg).trans ?_
    change (pointPullbackIso f x y h A).toLinearEquiv.conj (p.action (finiteEtaleFiberPrecompose x s hs)) = _
    exact (congrArg (pointPullbackIso f x y h A).toLinearEquiv.conj (p.atPoint s hs)).trans
      (conjugate_of_commutes _ _ _ (coherent f x y h A s hs ht))

def ambientPointedEquivalence (coherent : PointSectionPullbackCoherence E)
    (f : X ⟶ Y) (x : Spec (.of Ω) ⟶ X) (y : Spec (.of Ω) ⟶ Y) (h : x ≫ f = y)
    (A : SheafOfModules (largeCoefficientRing Y E)) (d : ℕ)
    (p : ContinuousPointedLisseAction E x ((largeCoefficientPullback E f).obj A) d) :
    Representation.Equiv p.action (ambientPointedAction coherent f x y h A d p).action :=
  transportEquiv (pointPullbackIso f x y h A) p.action

end Suzuki.GrossMonodromy
