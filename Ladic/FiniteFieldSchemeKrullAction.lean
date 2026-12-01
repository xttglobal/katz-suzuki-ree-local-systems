/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import Ladic.FiniteEtaleKrullFiberAction
public import Mathlib.AlgebraicGeometry.Morphisms.Finite
public import Mathlib.AlgebraicGeometry.AffineScheme

/-! Krull continuity on the points of a finite scheme over a field. The
finite algebra is the scheme's global section ring; its scalar map is the
original morphism through the canonical affine scheme isomorphism.
-/
@[expose] public noncomputable section
namespace Ladic
open CategoryTheory AlgebraicGeometry
universe u
variable {K Ω : Type u} [Field K] [Field Ω] [Algebra K Ω]
  {Z : Scheme.{u}} (f : Z ⟶ Spec (.of K))
set_option backward.isDefEq.respectTransparency false

abbrev FiniteFieldSchemePoints :=
  {p : Spec (.of Ω) ⟶ Z // p ≫ f = Spec.map (CommRingCat.ofHom (algebraMap K Ω))}

variable [IsAffine Z]

def finiteFieldSchemeScalarHom : K →+* Γ(Z, ⊤) :=
  (Spec.preimage (Z.isoSpec.inv ≫ f)).hom

theorem finiteFieldSchemeScalarHom_fac :
    Spec.map (CommRingCat.ofHom (finiteFieldSchemeScalarHom f)) = Z.isoSpec.inv ≫ f :=
  Spec.map_preimage (Z.isoSpec.inv ≫ f)

def finiteFieldSchemeAlgebra : Algebra K Γ(Z, ⊤) :=
  (finiteFieldSchemeScalarHom f).toAlgebra

def finiteFieldSchemeAffinePointEquiv :
    letI := finiteFieldSchemeAlgebra f
    FiniteFieldSchemePoints (Ω := Ω) f ≃
      FiniteAlgebraSchemePoints (K := K) (Ω := Ω) (A := Γ(Z, ⊤)) := by
  letI := finiteFieldSchemeAlgebra f
  exact {
    toFun p := ⟨p.val ≫ Z.isoSpec.hom, by
      change (p.val ≫ Z.isoSpec.hom) ≫
        Spec.map (CommRingCat.ofHom (finiteFieldSchemeScalarHom f)) = _
      rw [finiteFieldSchemeScalarHom_fac, Category.assoc, Iso.hom_inv_id_assoc]
      exact p.property⟩
    invFun p := ⟨p.val ≫ Z.isoSpec.inv, by
      rw [Category.assoc, ← finiteFieldSchemeScalarHom_fac]
      exact p.property⟩
    left_inv p := by
      apply Subtype.ext
      change (p.val ≫ Z.isoSpec.hom) ≫ Z.isoSpec.inv = p.val
      rw [Category.assoc, Iso.hom_inv_id, Category.comp_id]
    right_inv p := by
      apply Subtype.ext
      change (p.val ≫ Z.isoSpec.inv) ≫ Z.isoSpec.hom = p.val
      rw [Category.assoc, Iso.inv_hom_id, Category.comp_id] }

def finiteFieldSchemeKrullPointAction (σ : Ω ≃ₐ[K] Ω)
    (p : FiniteFieldSchemePoints (Ω := Ω) f) : FiniteFieldSchemePoints (Ω := Ω) f := by
  letI := finiteFieldSchemeAlgebra f
  exact (finiteFieldSchemeAffinePointEquiv f).symm
    (finiteAlgebraKrullSchemePointAction σ (finiteFieldSchemeAffinePointEquiv f p))

theorem finiteFieldSchemeKrullPointAction_val (σ : Ω ≃ₐ[K] Ω)
    (p : FiniteFieldSchemePoints (Ω := Ω) f) :
    (finiteFieldSchemeKrullPointAction f σ p).val =
      Spec.map (CommRingCat.ofHom σ.toRingHom) ≫ p.val := by
  letI := finiteFieldSchemeAlgebra f
  change (finiteAlgebraKrullSchemePointAction σ (finiteFieldSchemeAffinePointEquiv f p)).val ≫
    Z.isoSpec.inv = _
  rw [finiteAlgebraKrullSchemePointAction_val]
  change (Spec.map (CommRingCat.ofHom σ.toRingHom) ≫ (p.val ≫ Z.isoSpec.hom)) ≫
    Z.isoSpec.inv = _
  rw [Category.assoc, Category.assoc, Iso.hom_inv_id, Category.comp_id]

theorem finiteFieldSchemeKrullPointAction_continuous [IsFinite f]
    [Algebra.IsIntegral K Ω] (p : FiniteFieldSchemePoints (Ω := Ω) f) :
    @Continuous (Ω ≃ₐ[K] Ω) (FiniteFieldSchemePoints (Ω := Ω) f) inferInstance ⊥
      (fun σ => finiteFieldSchemeKrullPointAction f σ p) := by
  letI := finiteFieldSchemeAlgebra f
  have hfinite : (finiteFieldSchemeScalarHom f).Finite := by
    apply (IsFinite.SpecMap_iff (CommRingCat.ofHom (finiteFieldSchemeScalarHom f))).mp
    rw [finiteFieldSchemeScalarHom_fac]
    infer_instance
  letI : Module.Finite K Γ(Z, ⊤) := hfinite
  letI : TopologicalSpace
      (FiniteAlgebraSchemePoints (K := K) (Ω := Ω) (A := Γ(Z, ⊤))) := ⊥
  letI : DiscreteTopology
      (FiniteAlgebraSchemePoints (K := K) (Ω := Ω) (A := Γ(Z, ⊤))) := ⟨rfl⟩
  letI : TopologicalSpace (FiniteFieldSchemePoints (Ω := Ω) f) := ⊥
  exact continuous_of_discreteTopology.comp
    (finiteAlgebraKrullSchemePointAction_continuous (finiteFieldSchemeAffinePointEquiv f p))

end Ladic
