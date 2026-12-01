/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Ladic.NativeBinaryOpenModuleMatching
import Ladic.NativeGeometricPicardCore
import Ladic.SchemeRankOneLocalGluing
import Ladic.ModuleLocalGeneratorsIsoTransport

/-! Effective objects for two-open line gluing. The global module is
constructed from the overlap isomorphism. Its restrictions recover both
original modules, and singleton local bases are proved on the refined
original cover. -/
noncomputable section
namespace Ladic
open CategoryTheory AlgebraicGeometry TopologicalSpace
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true
attribute [local instance] nativeLineOverWeakSheafify
universe u
variable {X : Scheme.{u}} (U V : X.Opens)
  (M : NativeGeometricLine U.toScheme) (N : NativeGeometricLine V.toScheme)
  (e : M.val.restrict (X.homOfLE (inf_le_left : U ⊓ V ≤ U)) ≅
    N.val.restrict (X.homOfLE (inf_le_right : U ⊓ V ≤ V)))
  (hcover : U ⊔ V = ⊤)

include hcover in
def nativeBinaryOpenGeometricLineGluing : NativeGeometricLine X := by
  let P := nativeBinaryOpenModuleMatching U V M.val N.val e
  let W : ULift.{u} Bool → X.Opens := fun i => if i.down then U else V
  have hW : IsOpenCover W := by
    change (⨆ i : ULift.{u} Bool, W i) = ⊤
    apply le_antisymm le_top
    rw [← hcover]
    exact sup_le (le_iSup_of_le (ULift.up true) le_rfl)
      (le_iSup_of_le (ULift.up false) le_rfl)
  refine ⟨P, scheme_exists_rankOneLocalGenerators_of_openCover P W hW ?_⟩
  intro i
  rcases i with ⟨i⟩
  cases i
  · change ∃ q : (P.restrict V.ι).LocalGeneratorsData.{u},
      q.IsLocallyFreeData ∧ ∀ a, (q.generators a).I = PUnit.{u+1}
    exact moduleSheaf_rankOneLocalGenerators_of_iso.{u, u, u, u}
      (nativeBinaryOpenModuleMatchingRightIso U V M.val N.val e).symm N.property
  · change ∃ q : (P.restrict U.ι).LocalGeneratorsData.{u},
      q.IsLocallyFreeData ∧ ∀ a, (q.generators a).I = PUnit.{u+1}
    exact moduleSheaf_rankOneLocalGenerators_of_iso.{u, u, u, u}
      (nativeBinaryOpenModuleMatchingLeftIso U V M.val N.val e).symm M.property

def nativeBinaryOpenGeometricLineGluing_left :
    (nativeBinaryOpenGeometricLineGluing U V M N e hcover).val.restrict U.ι ≅ M.val :=
  nativeBinaryOpenModuleMatchingLeftIso U V M.val N.val e

def nativeBinaryOpenGeometricLineGluing_right :
    (nativeBinaryOpenGeometricLineGluing U V M N e hcover).val.restrict V.ι ≅ N.val :=
  nativeBinaryOpenModuleMatchingRightIso U V M.val N.val e

end Ladic
