/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import Ladic.TorsorAffineEnvelope
public import Ladic.AbelianSheafTorsor
public import Mathlib.Algebra.Category.Grp.AB
public import Mathlib.CategoryTheory.Sites.LeftExact
public import Mathlib.CategoryTheory.Sites.Abelian
public import Mathlib.CategoryTheory.Preadditive.Injective.Basic

/-! Every additive sheaf torsor maps equivariantly into any injective
sheaf containing its acting sheaf. The proof constructs an
affine-envelope presheaf, proves local injectivity from local torsor
points, sheafifies, and applies injectivity. -/

@[expose] public noncomputable section
open CategoryTheory CategoryTheory.Limits Opposite
universe u v
namespace Ladic
variable {C : Type u} [Category.{v} C] {J : GrothendieckTopology C}
  (F : Sheaf J Ab.{max u v}) (P : AbelianSheafTorsor F)

/-- The objectwise affine envelope, with equivariant restriction maps. -/
def torsorAffineEnvelopePresheaf : Cᵒᵖ ⥤ Ab.{max u v} where
  obj U := AddCommGrpCat.of
    (TorsorAffineEnvelope.Envelope (F.obj.obj U) (P.carrier.obj.obj U) P.act)
  map {U V} f := AddCommGrpCat.ofHom
    (TorsorAffineEnvelope.map (F.obj.obj U) (P.carrier.obj.obj U) P.act P.act
      (F.obj.map f).hom (P.carrier.obj.map f) (P.act_naturality f))
  map_id U := by
    apply AddCommGrpCat.hom_ext
    apply TorsorAffineEnvelope.hom_ext
    · intro a
      change (TorsorAffineEnvelope.map (F.obj.obj U) (P.carrier.obj.obj U) P.act P.act
          (F.obj.map (𝟙 U)).hom (P.carrier.obj.map (𝟙 U)) (P.act_naturality (𝟙 U))) (TorsorAffineEnvelope.inclusion (F.obj.obj U) (P.carrier.obj.obj U) P.act a) = TorsorAffineEnvelope.inclusion (F.obj.obj U) (P.carrier.obj.obj U) P.act a
      rw [TorsorAffineEnvelope.map_inclusion]
      simp only [CategoryTheory.Functor.map_id]
      rfl
    · intro p
      change (TorsorAffineEnvelope.map (F.obj.obj U) (P.carrier.obj.obj U) P.act P.act
          (F.obj.map (𝟙 U)).hom (P.carrier.obj.map (𝟙 U)) (P.act_naturality (𝟙 U))) (TorsorAffineEnvelope.point (F.obj.obj U) (P.carrier.obj.obj U) P.act p) = TorsorAffineEnvelope.point (F.obj.obj U) (P.carrier.obj.obj U) P.act p
      rw [TorsorAffineEnvelope.map_point]
      simp only [CategoryTheory.Functor.map_id]
      rfl
  map_comp {U V W} f g := by
    apply AddCommGrpCat.hom_ext
    apply TorsorAffineEnvelope.hom_ext
    · intro a
      change (TorsorAffineEnvelope.map (F.obj.obj U) (P.carrier.obj.obj U) P.act P.act
          (F.obj.map (f ≫ g)).hom (P.carrier.obj.map (f ≫ g)) (P.act_naturality (f ≫ g))) (TorsorAffineEnvelope.inclusion (F.obj.obj U) (P.carrier.obj.obj U) P.act a) =
        (TorsorAffineEnvelope.map (F.obj.obj V) (P.carrier.obj.obj V) P.act P.act
          (F.obj.map (g)).hom (P.carrier.obj.map (g)) (P.act_naturality (g))) ((TorsorAffineEnvelope.map (F.obj.obj U) (P.carrier.obj.obj U) P.act P.act
          (F.obj.map (f)).hom (P.carrier.obj.map (f)) (P.act_naturality (f))) (TorsorAffineEnvelope.inclusion (F.obj.obj U) (P.carrier.obj.obj U) P.act a))
      rw [TorsorAffineEnvelope.map_inclusion, TorsorAffineEnvelope.map_inclusion,
        TorsorAffineEnvelope.map_inclusion]
      simp only [CategoryTheory.Functor.map_comp]
      rfl
    · intro p
      change (TorsorAffineEnvelope.map (F.obj.obj U) (P.carrier.obj.obj U) P.act P.act
          (F.obj.map (f ≫ g)).hom (P.carrier.obj.map (f ≫ g)) (P.act_naturality (f ≫ g))) (TorsorAffineEnvelope.point (F.obj.obj U) (P.carrier.obj.obj U) P.act p) =
        (TorsorAffineEnvelope.map (F.obj.obj V) (P.carrier.obj.obj V) P.act P.act
          (F.obj.map (g)).hom (P.carrier.obj.map (g)) (P.act_naturality (g))) ((TorsorAffineEnvelope.map (F.obj.obj U) (P.carrier.obj.obj U) P.act P.act
          (F.obj.map (f)).hom (P.carrier.obj.map (f)) (P.act_naturality (f))) (TorsorAffineEnvelope.point (F.obj.obj U) (P.carrier.obj.obj U) P.act p))
      rw [TorsorAffineEnvelope.map_point, TorsorAffineEnvelope.map_point,
        TorsorAffineEnvelope.map_point]
      simp only [CategoryTheory.Functor.map_comp]
      rfl

/-- The acting sheaf embeds naturally into its affine envelope presheaf. -/
def torsorAffineEnvelopeInclusion : F.obj ⟶ torsorAffineEnvelopePresheaf F P where
  app U := AddCommGrpCat.ofHom
    (TorsorAffineEnvelope.inclusion (F.obj.obj U) (P.carrier.obj.obj U) P.act)
  naturality {U V} f := by
    ext a
    exact (TorsorAffineEnvelope.map_inclusion (F.obj.obj U) (P.carrier.obj.obj U)
      P.act P.act (F.obj.map f).hom (P.carrier.obj.map f) (P.act_naturality f) a).symm

/-- The point map into the affine envelope is a natural map of
presheaves of sets. -/
def torsorAffineEnvelopePoints :
    P.carrier.obj ⟶ torsorAffineEnvelopePresheaf F P ⋙ forget Ab.{max u v} where
  app U := ↾fun p => TorsorAffineEnvelope.point (F.obj.obj U) (P.carrier.obj.obj U) P.act p
  naturality {U V} f := by
    ext p
    exact (TorsorAffineEnvelope.map_point (F.obj.obj U) (P.carrier.obj.obj U)
      P.act P.act (F.obj.map f).hom (P.carrier.obj.map f) (P.act_naturality f) p).symm

/-- Local torsor sections imply local injectivity of the envelope inclusion. -/
instance torsorAffineEnvelopeInclusion_locallyInjective :
    Presheaf.IsLocallyInjective J (torsorAffineEnvelopeInclusion F P) where
  equalizerSieve_mem {U} a b hab := by
    apply J.superset_covering _ (P.locally_nonempty U.unop)
    intro V f hf
    obtain ⟨p⟩ := hf
    apply TorsorAffineEnvelope.inclusion_injective (F.obj.obj (op V))
      (P.carrier.obj.obj (op V)) P.act P.add_act P.existsUnique_act p
    have h := congrArg ((torsorAffineEnvelopePresheaf F P).map f.op) hab
    have ha := TorsorAffineEnvelope.map_inclusion (F.obj.obj U) (P.carrier.obj.obj U)
      P.act P.act (F.obj.map f.op).hom (P.carrier.obj.map f.op) (P.act_naturality f.op) a
    have hb := TorsorAffineEnvelope.map_inclusion (F.obj.obj U) (P.carrier.obj.obj U)
      P.act P.act (F.obj.map f.op).hom (P.carrier.obj.map f.op) (P.act_naturality f.op) b
    exact ha.symm.trans (h.trans hb)

/-- The sheafification of the affine-envelope presheaf. -/
def torsorAffineEnvelopeSheaf : Sheaf J Ab.{max u v} :=
  (presheafToSheaf J Ab.{max u v}).obj (torsorAffineEnvelopePresheaf F P)

/-- The sheaf embedding used to extend into an injective. -/
def torsorAffineEnvelopeSheafInclusion : F ⟶ torsorAffineEnvelopeSheaf F P :=
  ObjectProperty.homMk (torsorAffineEnvelopeInclusion F P ≫
    toSheafify J (torsorAffineEnvelopePresheaf F P))

instance torsorAffineEnvelopeSheafInclusion_mono :
    Mono (torsorAffineEnvelopeSheafInclusion F P) := by
  letI : Sheaf.IsLocallyInjective (torsorAffineEnvelopeSheafInclusion F P) := by
    change Presheaf.IsLocallyInjective J
      (torsorAffineEnvelopeInclusion F P ≫ toSheafify J (torsorAffineEnvelopePresheaf F P))
    infer_instance
  exact Sheaf.mono_of_isLocallyInjective (torsorAffineEnvelopeSheafInclusion F P)

variable (I : Sheaf J Ab.{max u v}) [Injective I] (i : F ⟶ I)

/-- An equivariant map of the torsor into an injective sheaf. -/
def torsorMapToInjective : P.carrier.obj ⟶ I.obj ⋙ forget Ab.{max u v} :=
  torsorAffineEnvelopePoints F P ≫
    Functor.whiskerRight (toSheafify J (torsorAffineEnvelopePresheaf F P) ≫
      (Injective.factorThru i (torsorAffineEnvelopeSheafInclusion F P)).hom)
        (forget Ab.{max u v})

/-- Its translation formula uses exactly the given homomorphism F→I. -/
theorem torsorMapToInjective_equivariant (U : Cᵒᵖ)
    (a : F.obj.obj U) (p : P.carrier.obj.obj U) :
    let v : I.obj.obj U := (torsorMapToInjective F P I i).app U p
    (torsorMapToInjective F P I i).app U (P.act a p) = i.hom.app U a + v := by
  let k : TorsorAffineEnvelope.Envelope (F.obj.obj U) (P.carrier.obj.obj U) P.act →+
      I.obj.obj U :=
    ((toSheafify J (torsorAffineEnvelopePresheaf F P) ≫
      (Injective.factorThru i (torsorAffineEnvelopeSheafInclusion F P)).hom).app U).hom
  have hi : k (TorsorAffineEnvelope.inclusion (F.obj.obj U) (P.carrier.obj.obj U) P.act a) =
      i.hom.app U a :=
    ConcreteCategory.congr_hom
      (congrArg (fun f => f.hom.app U)
        (Injective.comp_factorThru i (torsorAffineEnvelopeSheafInclusion F P))) a
  change k (TorsorAffineEnvelope.point _ _ _ (P.act a p)) =
    i.hom.app U a + k (TorsorAffineEnvelope.point _ _ _ p)
  rw [TorsorAffineEnvelope.point_act, map_add, hi]

end Ladic
