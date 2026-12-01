/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import Ladic.EtaleProetaleSite
public import Mathlib.CategoryTheory.Sites.ConstantSheaf

@[expose] public section
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry AlgebraicGeometry.Scheme
universe u
namespace Ladic
set_option backward.isDefEq.respectTransparency false

/-- étale inverse image preserves constant set-valued sheaves. -/
noncomputable def etalePullbackConstantSetIso (X : Scheme.{u}) :
    constantSheaf (smallEtaleTopology X) (Type (u + 1)) ⋙
      (etaleToProetale X).sheafPullback (Type (u + 1)) (smallEtaleTopology X) (ProEt.topology X) ≅
        constantSheaf (ProEt.topology X) (Type (u + 1)) :=
  ((constantSheafAdj (smallEtaleTopology X) (Type (u + 1))
    (terminalIsTerminal (C := X.Etale))).comp
      ((etaleToProetale X).sheafAdjunctionContinuous (Type (u + 1))
        (smallEtaleTopology X) (ProEt.topology X))).leftAdjointUniq
    (constantSheafAdj (ProEt.topology X) (Type (u + 1))
      (isLimitOfHasTerminalOfPreservesLimit (etaleToProetale X)))

/-- Every constant set-valued pro-étale sheaf is classical on any scheme. -/
theorem etaleClassical_of_isConstant (X : Scheme.{u})
    (T : Sheaf (ProEt.topology X) (Type (u + 1)))
    (hT : Sheaf.IsConstant (ProEt.topology X) T) :
    ((etaleToProetale X).sheafPullback (Type (u + 1))
      (smallEtaleTopology X) (ProEt.topology X)).essImage T := by
  obtain ⟨A, ⟨e⟩⟩ := hT.mem_essImage
  exact ⟨(constantSheaf (smallEtaleTopology X) (Type (u + 1))).obj A,
    ⟨(etalePullbackConstantSetIso X).app A ≪≫ e⟩⟩

end Ladic
