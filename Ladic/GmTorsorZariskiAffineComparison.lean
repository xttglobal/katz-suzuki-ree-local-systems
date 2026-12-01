/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import Ladic.TensorOpenSectionsComparison
public import Ladic.GmTorsorZariskiModule
public import Ladic.GmTorsorGeometricAlgebraization

/-! The Zariski module of every Gm torsor on an affine scheme is the tilde
sheaf of the invertible module already obtained by effective descent. All
section comparisons respect their restriction maps. -/

@[expose] public noncomputable section
universe u
namespace Ladic
open CategoryTheory Opposite AlgebraicGeometry AlgebraicGeometry.Scheme
set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true

namespace AffineGmTorsorGeometricAlgebraization
variable {R : Type u} [CommRing R]
  {P : AbelianSheafTorsor (largeProetaleMultiplicativeGroup (Spec (.of R)))}
  (A : AffineGmTorsorGeometricAlgebraization R P)

/-- The constructed geometric recovery, restricted using the Zariski
coefficient action. -/
def zariskiLargeIso : gmTorsorZariskiLargeModule (Spec (.of R)) P ≅
    (proetaleZariskiNativeModuleRestriction (Spec (.of R))).obj
      (affineProetaleModule R A.algebraicModule) :=
  (proetaleZariskiNativeModuleRestriction (Spec (.of R))).mapIso
    (A.associatedIso ≪≫ (affineProetaleModuleGeometricIso R A.algebraicModule).symm)

/-- Categorical section comparison with the tilde sheaf of the constructed
invertible module, removing only the artificial universe lift. -/
def zariskiSectionIso (U : (Spec (.of R)).Opens) :
    (gmTorsorZariskiModule (Spec (.of R)) P).val.obj (op U) ≅
      (tilde (R := CommRingCat.of R) A.algebraicModule).val.obj (op U) :=
  smallModuleIsoOfLiftedComparison
    ((gmTorsorZariskiModule (Spec (.of R)) P).val.obj (op U))
    ((tilde (R := CommRingCat.of R) A.algebraicModule).val.obj (op U))
    ((gmTorsorZariskiLargeModule (Spec (.of R)) P).val.obj (op U))
    (((proetaleZariskiNativeModuleRestriction (Spec (.of R))).obj
      (affineProetaleModule R A.algebraicModule)).val.obj (op U))
    (gmTorsorZariskiSectionEquiv (Spec (.of R)) P U)
    ((SheafOfModules.evaluation (Spec (.of R)).ringCatSheaf (op U)).mapIso A.zariskiLargeIso)
    (affineTensorZariskiSectionsIso R A.algebraicModule U)

/-- Its forward map is precisely the original small-section comparison,
geometric recovery, and geometric open-section comparison. -/
theorem zariskiSectionIso_hom_apply (U : (Spec (.of R)).Opens)
    (x : (gmTorsorZariskiModule (Spec (.of R)) P).val.obj (op U)) :
    (A.zariskiSectionIso U).hom x =
      ((affineTensorZariskiSectionsIso R A.algebraicModule U).hom
        (A.zariskiLargeIso.hom.val.app (op U)
          (gmTorsorZariskiSectionEquiv (Spec (.of R)) P U x))).down :=
  smallModuleIsoOfLiftedComparison_hom_apply
    ((gmTorsorZariskiModule (Spec (.of R)) P).val.obj (op U))
    ((tilde (R := CommRingCat.of R) A.algebraicModule).val.obj (op U))
    ((gmTorsorZariskiLargeModule (Spec (.of R)) P).val.obj (op U))
    (((proetaleZariskiNativeModuleRestriction (Spec (.of R))).obj
      (affineProetaleModule R A.algebraicModule)).val.obj (op U))
    (gmTorsorZariskiSectionEquiv (Spec (.of R)) P U)
    ((SheafOfModules.evaluation (Spec (.of R)).ringCatSheaf (op U)).mapIso A.zariskiLargeIso)
    (affineTensorZariskiSectionsIso R A.algebraicModule U) x

/-- The categorical section comparisons respect restrictions. -/
theorem zariskiSectionIso_naturality {U V : (Spec (.of R)).Opens}
    (f : U ⟶ V) (x : (gmTorsorZariskiModule (Spec (.of R)) P).val.obj (op V)) :
    (A.zariskiSectionIso U).hom
        ((gmTorsorZariskiModule (Spec (.of R)) P).val.map f.op x) =
      (tilde (R := CommRingCat.of R) A.algebraicModule).val.map f.op ((A.zariskiSectionIso V).hom x) := by
  let y := gmTorsorZariskiSectionEquiv (Spec (.of R)) P V x
  have h₁ := gmTorsorZariskiSectionEquiv_naturality (Spec (.of R)) P f x
  have h₂ := PresheafOfModules.naturality_apply A.zariskiLargeIso.hom.val f.op y
  have h₃ := affineTensorZariskiSectionsIso_naturality R A.algebraicModule f
    (A.zariskiLargeIso.hom.val.app (op V) y)
  have hraw := (congrArg (fun z =>
    ((affineTensorZariskiSectionsIso R A.algebraicModule U).hom
      (A.zariskiLargeIso.hom.val.app (op U) z)).down) h₁).trans
      ((congrArg (fun z =>
        ((affineTensorZariskiSectionsIso R A.algebraicModule U).hom z).down) h₂).trans
          (congrArg ULift.down h₃))
  exact (A.zariskiSectionIso_hom_apply U _).trans
    (hraw.trans (congrArg (fun z => (tilde (R := CommRingCat.of R) A.algebraicModule).val.map f.op z)
      (A.zariskiSectionIso_hom_apply V x).symm))

/-- The section comparison is an isomorphism of scheme modules, rather
than merely a family of pointwise equivalences. -/
def zariskiIso : gmTorsorZariskiModule (Spec (.of R)) P ≅ tilde (R := CommRingCat.of R) A.algebraicModule :=
  (SheafOfModules.fullyFaithfulForget _).preimageIso
    (PresheafOfModules.isoMk (fun U => A.zariskiSectionIso U.unop)
      (by
        intro U V f
        ext x
        exact A.zariskiSectionIso_naturality f.unop x))

end AffineGmTorsorGeometricAlgebraization

/-- Every affine Gm torsor yields the tilde sheaf of its constructed
invertible module. No cover, frame, module or comparison data is an
additional hypothesis of this theorem. -/
def affineGmTorsorZariskiIso (R : Type u) [CommRing R]
    (P : AbelianSheafTorsor (largeProetaleMultiplicativeGroup (Spec (.of R)))) :
    gmTorsorZariskiModule (Spec (.of R)) P ≅
      tilde (R := CommRingCat.of R) (affineGmTorsorGeometricAlgebraization R P).algebraicModule :=
  (affineGmTorsorGeometricAlgebraization R P).zariskiIso

end Ladic
