/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import Ladic.ProetaleGmTorsorDescent
public import Ladic.EtaleEnvelopeSections
public import Ladic.EtaleAffineCoverRefinement

/-! A structural Gm torsor has a section on the fixed faithfully flat
ind-etale envelope. The section is obtained from its own local-section sieve. -/

@[expose] public noncomputable section
open CategoryTheory Opposite AlgebraicGeometry AlgebraicGeometry.Scheme
universe u
namespace Ladic
set_option backward.isDefEq.respectTransparency false

theorem proetaleGmTorsor_envelope_section (R : Type u) [CommRing R]
    (P : AbelianSheafTorsor (largeProetaleMultiplicativeGroup (Spec (.of R)))) :
    Nonempty (P.carrier.obj.obj (op (etaleEnvelopeProetale R))) := by
  let Q := etaleRestrictedGmTorsor R P
  let U : (Spec (.of R)).Etale := Etale.mk (𝟙 (Spec (.of R)))
  obtain ⟨n, B, f, hm, hs⟩ := etale_base_cover_finite_refinement R
    (sheafSectionsSieve Q.carrier U) (Q.locally_nonempty U)
  apply etaleEnvelope_section_of_finite_cover R P.carrier B hs
  intro k
  exact hm k

end Ladic
