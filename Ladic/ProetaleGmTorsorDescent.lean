/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import Ladic.ProetaleGmTorsorClassical
public import Ladic.SheafLocalNonemptyDescent

/-! Affine structural Gm torsors restrict to étale torsors. The missing
local-nonemptiness assertion is proved by reflecting the terminal epimorphism
through the faithful, left exact étale inverse image. This is the torsor
descent direction of Stacks 099X for the structural group. -/

@[expose] public noncomputable section
open CategoryTheory CategoryTheory.Limits Opposite
  AlgebraicGeometry AlgebraicGeometry.Scheme
universe u
namespace Ladic
set_option backward.isDefEq.respectTransparency false

/-- The restricted carrier has sections étale locally. -/
theorem etaleRestrictedGmTorsor_locally_nonempty (R : Type u) [CommRing R]
    (P : AbelianSheafTorsor (largeProetaleMultiplicativeGroup (Spec (.of R)))) :
    ∀ U, sheafSectionsSieve
      (((etaleToProetale (Spec (.of R))).sheafPushforwardContinuous (Type (u + 1))
        (smallEtaleTopology _) (ProEt.topology _)).obj P.carrier) U ∈
      smallEtaleTopology (Spec (.of R)) U := by
  let X := Spec (.of R)
  let G := (etaleToProetale X).sheafPushforwardContinuous (Type (u + 1))
    (smallEtaleTopology X) (ProEt.topology X)
  let A := Functor.sheafAdjunctionContinuous (etaleToProetale X)
    (Type (u + 1)) (smallEtaleTopology X) (ProEt.topology X)
  let T : Sheaf (ProEt.topology X) (Type (u + 1)) :=
    Sheaf.terminal (ProEt.topology X) Types.isTerminalPUnit
  have hT : IsTerminal T := Sheaf.isTerminalTerminal _ _
  have hGT : IsTerminal (G.obj T) := by
    change IsTerminal (Sheaf.terminal (smallEtaleTopology X) Types.isTerminalPUnit)
    exact Sheaf.isTerminalTerminal _ _
  haveI : IsIso (A.counit.app T) := counit_isIso_of_terminal A T hT hGT
  haveI : IsIso (A.counit.app P.carrier) :=
    proetaleGmTorsor_carrier_counit_isIso R P
  haveI : Epi (sheafToPUnit P.carrier) :=
    (sheaf_locally_nonempty_iff_epi_toPUnit P.carrier).mp P.locally_nonempty
  haveI : Epi (G.map (sheafToPUnit P.carrier)) :=
    epi_map_of_counit_isIso A (sheafToPUnit P.carrier)
  apply (sheaf_locally_nonempty_iff_epi_toPUnit (G.obj P.carrier)).mpr
  exact inferInstanceAs (Epi (G.map (sheafToPUnit P.carrier)))

/-- The étale torsor obtained by restricting the carrier, structural group,
and action. Local nonemptiness is a theorem, not an input. -/
def etaleRestrictedGmTorsor (R : Type u) [CommRing R]
    (P : AbelianSheafTorsor (largeProetaleMultiplicativeGroup (Spec (.of R)))) :
    AbelianSheafTorsor
      (((etaleToProetale (Spec (.of R))).sheafPushforwardContinuous Ab.{u + 1}
        (smallEtaleTopology _) (ProEt.topology _)).obj
          (largeProetaleMultiplicativeGroup (Spec (.of R)))) where
  carrier := ((etaleToProetale (Spec (.of R))).sheafPushforwardContinuous
    (Type (u + 1)) (smallEtaleTopology _) (ProEt.topology _)).obj P.carrier
  act a p := P.act a p
  zero_act p := P.zero_act p
  add_act a b p := P.add_act a b p
  act_naturality f a p := P.act_naturality ((etaleToProetale (Spec (.of R))).op.map f) a p
  existsUnique_act p q := P.existsUnique_act p q
  locally_nonempty := etaleRestrictedGmTorsor_locally_nonempty R P

end Ladic
