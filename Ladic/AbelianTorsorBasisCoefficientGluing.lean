/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Ladic.AbelianTorsorLocalCoefficientOrbit
import Mathlib.Topology.Sheaves.SheafCondition.Sites

/-! Local sections with the original coefficient-compatible transition
differences produce a coefficient-equivariant map of the original torsor
sheaves. The map is glued on a basis, with its local orbit formula
retained. -/
noncomputable section
namespace Ladic
open CategoryTheory Opposite TopologicalSpace
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true
universe u
variable {X : TopCat.{u}} {ι : Type u} (B : ι → Opens X)
  (hB : Opens.IsBasis (Set.range B))
  {F G : Sheaf (Opens.grothendieckTopology X) Ab.{u}}
  (φ : F ⟶ G) (P : AbelianSheafTorsor F) (Q : AbelianSheafTorsor G)
  (p : ∀ i, P.carrier.obj.obj (op (B i)))
  (q : ∀ i, Q.carrier.obj.obj (op (B i)))
  (ht : ∀ i j (e : B j ⟶ B i),
    φ.hom.app (op (B j)) (P.difference (P.carrier.obj.map e.op (p i)) (p j)) =
      Q.difference (Q.carrier.obj.map e.op (q i)) (q j))

def torsorBasisCoefficientOrbit :
    (inducedFunctor B).op ⋙ P.carrier.obj ⟶
      (inducedFunctor B).op ⋙ Q.carrier.obj where
  app i := ↾fun x => torsorCoefficientOrbit φ P Q (p i.unop) (q i.unop) x
  naturality := by
    intro i j f
    apply ConcreteCategory.hom_ext
    intro x
    exact ((torsorCoefficientOrbit_restrict φ P Q f.unop.hom.op
      (p i.unop) (q i.unop) x).trans
      (torsorCoefficientOrbit_changeOrigin φ P Q
        (P.carrier.obj.map f.unop.hom.op (p i.unop)) (p j.unop)
        (Q.carrier.obj.map f.unop.hom.op (q i.unop)) (q j.unop)
        (ht i.unop j.unop f.unop.hom)
        (P.carrier.obj.map f.unop.hom.op x))).symm

def torsorBasisCoefficientMap : P.carrier ⟶ Q.carrier :=
  ObjectProperty.homMk (TopCat.Sheaf.restrictHomEquivHom P.carrier.obj Q.carrier hB
    (torsorBasisCoefficientOrbit B φ P Q p q ht))

theorem torsorBasisCoefficientMap_app (i : ι)
    (x : P.carrier.obj.obj (op (B i))) :
    (torsorBasisCoefficientMap B hB φ P Q p q ht).hom.app (op (B i)) x =
      torsorCoefficientOrbit φ P Q (p i) (q i) x := by
  exact ConcreteCategory.congr_hom (TopCat.Sheaf.extend_hom_app P.carrier.obj Q.carrier hB
    (torsorBasisCoefficientOrbit B φ P Q p q ht) i) x

def torsorBasisCoefficientHom : AbelianSheafTorsor.CoefficientHom φ P Q where
  hom := torsorBasisCoefficientMap B hB φ P Q p q ht
  equivariant := by
    intro U a z
    let α := torsorBasisCoefficientMap B hB φ P Q p q ht
    apply TopCat.Presheaf.IsSheaf.section_ext (F := Q.carrier.obj) Q.carrier.property
    intro x hx
    obtain ⟨V, ⟨i, rfl⟩, hi, hVU⟩ := Opens.isBasis_iff_nbhd.mp hB hx
    refine ⟨B i, hVU, hi, ?_⟩
    let f : U ⟶ op (B i) := (homOfLE hVU).op
    have hn (y : P.carrier.obj.obj U) :
        Q.carrier.obj.map f (α.hom.app U y) =
          α.hom.app (op (B i)) (P.carrier.obj.map f y) :=
      (ConcreteCategory.congr_hom (α.hom.naturality f) y).symm
    have hc : G.obj.map f (φ.hom.app U a) =
        φ.hom.app (op (B i)) (F.obj.map f a) :=
      (ConcreteCategory.congr_hom (φ.hom.naturality f) a).symm
    calc
      Q.carrier.obj.map f (α.hom.app U (P.act a z)) =
          α.hom.app (op (B i)) (P.carrier.obj.map f (P.act a z)) := hn _
      _ = α.hom.app (op (B i)) (P.act (F.obj.map f a) (P.carrier.obj.map f z)) :=
        congrArg (α.hom.app (op (B i))) (P.act_naturality f a z)
      _ = Q.act (φ.hom.app (op (B i)) (F.obj.map f a))
          (α.hom.app (op (B i)) (P.carrier.obj.map f z)) := by
        rw [torsorBasisCoefficientMap_app, torsorBasisCoefficientMap_app]
        exact torsorCoefficientOrbit_action φ P Q (p i) (q i)
          (F.obj.map f a) (P.carrier.obj.map f z)
      _ = Q.carrier.obj.map f (Q.act (φ.hom.app U a) (α.hom.app U z)) := by
        rw [Q.act_naturality, hc, hn z]

end Ladic
