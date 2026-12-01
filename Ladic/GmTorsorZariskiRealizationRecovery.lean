/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import Ladic.SchemeModuleProetaleRealization
public import Ladic.GmTorsorZariskiModule

/-! The canonical global recovery morphism from the ringed-site
realization of the scheme module back to the original associated
pro-etale line. Its transpose is the proved section comparison. -/

@[expose] public noncomputable section
universe u
namespace Ladic
open CategoryTheory Opposite AlgebraicGeometry AlgebraicGeometry.Scheme
set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true

variable (X : Scheme.{u})
  (P : AbelianSheafTorsor (largeProetaleMultiplicativeGroup X))

/-- Undoing the size reduction, after the harmless universe lift, recovers
the Zariski restriction of the original associated line. -/
def gmTorsorZariskiLiftIso :
    moduleSheafULift.{u,u,u+1} (gmTorsorZariskiModule X P) ≅
      (proetaleZariskiNativeModuleRestriction X).obj
        (proetaleTorsorAssociatedLine X P) :=
  (SheafOfModules.fullyFaithfulForget X.ringCatSheaf).preimageIso
    (PresheafOfModules.isoMk
      (fun U =>
        (ULift.moduleEquiv.trans
          (gmTorsorZariskiSectionEquiv X P U.unop)).toModuleIso)
      (by
        intro U V f
        apply ModuleCat.hom_ext
        apply LinearMap.ext
        intro x
        exact gmTorsorZariskiSectionEquiv_naturality X P f.unop x.down))

/-- The global recovery morphism, uniquely characterized as the adjoint of
the section comparison. -/
def gmTorsorZariskiRecoveryMap :
    (schemeModuleProetaleRealization X).obj (gmTorsorZariskiModule X P) ⟶
      proetaleTorsorAssociatedLine X P :=
  (schemeModuleProetaleRealizationHomEquiv X
    (gmTorsorZariskiModule X P) (proetaleTorsorAssociatedLine X P)).symm
      (gmTorsorZariskiLiftIso X P).hom

/-- Exact identification of the transpose, suitable for checking the
recovery morphism on local structural frames. -/
theorem gmTorsorZariskiRecoveryMap_transpose :
    schemeModuleProetaleRealizationHomEquiv X
      (gmTorsorZariskiModule X P) (proetaleTorsorAssociatedLine X P)
      (gmTorsorZariskiRecoveryMap X P) = (gmTorsorZariskiLiftIso X P).hom :=
  Equiv.apply_symm_apply _ _

/-- The canonical recovery intertwines the inverse-image unit and the
proved Zariski section isomorphism. -/
theorem gmTorsorZariskiRecoveryMap_unit :
    (proetaleNativeModuleAdjunction X).unit.app
        (moduleSheafULift.{u,u,u+1} (gmTorsorZariskiModule X P)) ≫
      (proetaleZariskiNativeModuleRestriction X).map (gmTorsorZariskiRecoveryMap X P) =
        (gmTorsorZariskiLiftIso X P).hom :=
  gmTorsorZariskiRecoveryMap_transpose X P

end Ladic
