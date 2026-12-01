/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import Ladic.ModuleFrameTorsorRecoveryMap
public import Mathlib.Algebra.Category.ModuleCat.Presheaf.Sheafification

@[expose] public noncomputable section

universe u v
namespace Ladic
open CategoryTheory Opposite
set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true

variable {C : Type (max u v)} [Category.{v} C] {J : GrothendieckTopology C}
  (R : Sheaf J CommRingCat.{max u v})
  (M : SheafOfModules.{max u v} (frameCoefficientRing R))
  (q : ModuleLineTrivializationData R M)

theorem moduleFrameTorsorRecoveryMap_locallyInjective :
    Sheaf.IsLocallyInjective ((SheafOfModules.toSheaf (frameCoefficientRing R)).map
      (moduleFrameTorsorRecoveryMap R M q)) where
  equalizerSieve_mem {U} x y h := by
    apply J.superset_covering _ (moduleLineFrameSheaf_locally_nonempty R M q U.unop)
    intro V g hg
    obtain ⟨p⟩ := hg
    change (M.val.map g.op x : M.val.obj (op V)) = M.val.map g.op y
    apply (moduleFrameTorsorRecoveryMap_bijective R M q p).injective
    let N := torsorAssociatedLine R (moduleFrameTorsor R M q)
    let f := moduleFrameTorsorRecoveryMap R M q
    change f.val.app U x = f.val.app U y at h
    exact (PresheafOfModules.naturality_apply f.val g.op x).trans
      ((congrArg (fun z : N.val.obj U => (N.val.map g.op z : N.val.obj (op V))) h).trans
        (PresheafOfModules.naturality_apply f.val g.op y).symm)

theorem moduleFrameTorsorRecoveryMap_locallySurjective :
    Sheaf.IsLocallySurjective ((SheafOfModules.toSheaf (frameCoefficientRing R)).map
      (moduleFrameTorsorRecoveryMap R M q)) where
  imageSieve_mem {U} s := by
    apply J.superset_covering _ (moduleLineFrameSheaf_locally_nonempty R M q U)
    intro V g hg
    obtain ⟨p⟩ := hg
    let N := torsorAssociatedLine R (moduleFrameTorsor R M q)
    obtain ⟨m, hm⟩ := (moduleFrameTorsorRecoveryMap_bijective R M q p).surjective
      (N.val.map g.op s)
    exact ⟨m, hm⟩

/-- The canonical coordinate map is an isomorphism of module sheaves. The
local bijectivity is proved on the covering sieve of existing frames. -/
theorem moduleFrameTorsorRecoveryMap_isIso : IsIso (moduleFrameTorsorRecoveryMap R M q) := by
  let U := SheafOfModules.toSheaf (frameCoefficientRing R)
  haveI : IsIso (U.map (moduleFrameTorsorRecoveryMap R M q)) :=
    (Sheaf.isLocallyBijective_iff_isIso _).mp
      ⟨moduleFrameTorsorRecoveryMap_locallyInjective R M q,
        moduleFrameTorsorRecoveryMap_locallySurjective R M q⟩
  exact isIso_of_reflects_iso (moduleFrameTorsorRecoveryMap R M q) U

/-- Recovery of every locally trivial module line from its
structural-unit frame torsor, without an assumed descent comparison. -/
def moduleFrameTorsorAssociatedLineIso :
    torsorAssociatedLine R (moduleFrameTorsor R M q) ≅ M :=
  letI := moduleFrameTorsorRecoveryMap_isIso R M q
  (asIso (moduleFrameTorsorRecoveryMap R M q)).symm

end Ladic
