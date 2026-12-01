/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import Ladic.ProetaleSetRestriction
public import Ladic.ProetaleOpenTorsorRestrictionBasic
public import Ladic.KummerSheafExact

/-! Restriction of geometric multiplicative torsors to a weakly étale
scheme, in particular to every open subscheme. Local nonemptiness follows
from the original torsor's covering sieve by cocontinuity. -/

@[expose] public noncomputable section
open CategoryTheory CategoryTheory.Limits Opposite AlgebraicGeometry AlgebraicGeometry.Scheme
universe u
namespace Ladic
set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true

variable {X Y : Scheme.{u}} (j : Y ⟶ X) [WeaklyEtale j]

instance proetaleCompose_cocontinuous :
    (proetaleCompose j).IsCocontinuous (ProEt.topology Y) (ProEt.topology X) := by
  let U : X.ProEt := ProEt.mk j
  haveI : (proetaleSliceInverse U).IsDenseSubsite (ProEt.topology U.left)
      ((ProEt.topology X).over U) := proetaleSliceInverse_dense U
  haveI : (proetaleSliceInverse U).IsCocontinuous (ProEt.topology U.left)
      ((ProEt.topology X).over U) := inferInstance
  exact isCocontinuous_comp (proetaleSliceInverse U) (Over.forget U)
    (ProEt.topology U.left) ((ProEt.topology X).over U)

/-- The restricted acting group is the multiplicative group of the
covering scheme, with the same regular-unit sections and restrictions. -/
def proetaleGmRestrictionIso :
    ((proetaleCompose j).sheafPushforwardContinuous Ab.{u + 1}
      (ProEt.topology Y) (ProEt.topology X)).obj
        (largeProetaleMultiplicativeGroup X) ≅ largeProetaleMultiplicativeGroup Y :=
  Iso.refl _

/-- The geometric torsor restricted to the smaller pro-étale site. No
choice of local sections or auxiliary trivialization is required. -/
def proetaleTorsorRestriction
    (P : AbelianSheafTorsor (largeProetaleMultiplicativeGroup X)) :
    AbelianSheafTorsor (largeProetaleMultiplicativeGroup Y) :=
  (AbelianSheafTorsor.precompose (proetaleCompose j) P).restrictIso
    (proetaleGmRestrictionIso j).symm

/-- The open-subscheme specialization retains its inclusion map. -/
def proetaleOpenTorsor (U : X.Opens)
    (P : AbelianSheafTorsor (largeProetaleMultiplicativeGroup X)) :
    AbelianSheafTorsor (largeProetaleMultiplicativeGroup U.toScheme) :=
  proetaleTorsorRestriction U.ι P

end Ladic
