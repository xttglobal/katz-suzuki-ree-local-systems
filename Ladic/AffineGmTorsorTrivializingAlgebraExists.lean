/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Ladic.AffineGmTorsorTrivializingAlgebra
import Ladic.GmTorsorEnvelopeSection

/-! Existence of affine trivialization data. Only the small data interface is
re-exported: the fixed etale envelope and the construction of its torsor
section occur inside this opaque existence proof. -/

public section
universe u
namespace Ladic
open CategoryTheory Opposite AlgebraicGeometry AlgebraicGeometry.Scheme
set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true

/-- Every structural Gm torsor has a section over a faithfully-flat
ind-etale R-algebra. -/
theorem affineGmTorsorTrivializingAlgebra_nonempty (R : Type u) [CommRing R]
    (P : AbelianSheafTorsor (largeProetaleMultiplicativeGroup (Spec (.of R)))) :
    Nonempty (AffineGmTorsorTrivializingAlgebra R P) := by
  obtain ⟨p⟩ := proetaleGmTorsor_envelope_section R P
  exact ⟨{
    carrier := etaleCoverEnvelope R
    commRing := inferInstance
    algebra := inferInstance
    isIndEtale := (etaleCoverEnvelope_isIndEtale_faithfullyFlat R).1
    faithfullyFlat := (etaleCoverEnvelope_isIndEtale_faithfullyFlat R).2
    sectionPoint := p }⟩

end Ladic
