/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import Ladic.SheafH1TorsorUniqueClass
public import Ladic.SheafH1TorsorAddition
public import Ladic.TorsorPairingComparison

@[expose] public noncomputable section
open CategoryTheory Opposite
universe u v
namespace Ladic
set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true

variable {C : Type u} [Category.{v} C] {J : GrothendieckTopology C}
  [EnoughInjectives (Sheaf J Ab.{max u v})]
  [HasExt.{max u v} (Sheaf J Ab.{max u v})]
  (F : Sheaf J Ab.{max u v})

/-- The unique cohomology class of a torsor. -/
def sheafH1TorsorClass (P : AbelianSheafTorsor F) : Sheaf.H.{max u v, max u v} F 1 :=
  (sheafH1FiberTorsor_existsUnique_class F P).choose

/-- The classification retains an equivariant comparison. -/
def sheafH1TorsorClassHom (P : AbelianSheafTorsor F) :
    AbelianSheafTorsor.Hom P (sheafH1FiberTorsor F (sheafH1TorsorClass F P)) :=
  Classical.choice (sheafH1FiberTorsor_existsUnique_class F P).choose_spec.1

theorem sheafH1TorsorClass_eq_of_hom
    (P : AbelianSheafTorsor F) (x : Sheaf.H.{max u v, max u v} F 1)
    (h : AbelianSheafTorsor.Hom P (sheafH1FiberTorsor F x)) :
    sheafH1TorsorClass F P = x :=
  sheafH1FiberTorsor_class_eq_of_hom F _ _ ((sheafH1TorsorClassHom F P).inv.comp h)

theorem sheafH1TorsorClass_fiber (x : Sheaf.H.{max u v, max u v} F 1) :
    sheafH1TorsorClass F (sheafH1FiberTorsor F x) = x :=
  sheafH1TorsorClass_eq_of_hom F _ x
    { hom := 𝟙 _, equivariant := fun _ _ => rfl }

theorem sheafH1TorsorClass_eq_of_equivariant {P Q : AbelianSheafTorsor F}
    (h : AbelianSheafTorsor.Hom P Q) :
    sheafH1TorsorClass F P = sheafH1TorsorClass F Q :=
  sheafH1TorsorClass_eq_of_hom F _ _ (h.comp (sheafH1TorsorClassHom F Q))

theorem sheafH1TorsorClass_eq_iff (P Q : AbelianSheafTorsor F) :
    sheafH1TorsorClass F P = sheafH1TorsorClass F Q ↔
      Nonempty (AbelianSheafTorsor.Hom P Q) := by
  constructor
  · intro h
    have g : AbelianSheafTorsor.Hom P
        (sheafH1FiberTorsor F (sheafH1TorsorClass F Q)) :=
      h ▸ sheafH1TorsorClassHom F P
    exact ⟨g.comp (sheafH1TorsorClassHom F Q).inv⟩
  · rintro ⟨h⟩
    exact sheafH1TorsorClass_eq_of_equivariant F h

/-- Precompose a natural additive pairing with equivariant maps. -/
def AbelianSheafTorsor.Pairing.precomp
    {P Q T P' Q' : AbelianSheafTorsor F}
    (b : AbelianSheafTorsor.Pairing P Q T)
    (h : AbelianSheafTorsor.Hom P' P) (k : AbelianSheafTorsor.Hom Q' Q) :
    AbelianSheafTorsor.Pairing P' Q' T where
  app p q := b.app (h.hom.hom.app _ p) (k.hom.hom.app _ q)
  naturality f p q := by
    rw [b.naturality]
    exact congrArg₂ (fun p q => b.app p q)
      (ConcreteCategory.congr_hom (h.hom.hom.naturality f) p).symm
      (ConcreteCategory.congr_hom (k.hom.hom.naturality f) q).symm
  equivariant a c p q := by
    rw [h.equivariant, k.equivariant, b.equivariant]

/-- An additive pairing computes addition in the H1, independently of
any choice of representatives or trivializations. -/
theorem sheafH1TorsorClass_pairing {P Q T : AbelianSheafTorsor F}
    (b : AbelianSheafTorsor.Pairing P Q T) :
    sheafH1TorsorClass F T = sheafH1TorsorClass F P + sheafH1TorsorClass F Q := by
  let c := (sheafH1TorsorAddPairing F (sheafH1TorsorClass F P)
    (sheafH1TorsorClass F Q)).precomp F
      (sheafH1TorsorClassHom F P) (sheafH1TorsorClassHom F Q)
  exact sheafH1TorsorClass_eq_of_hom F _ _ (b.compareHom c)

end Ladic
