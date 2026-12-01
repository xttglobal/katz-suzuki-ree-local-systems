/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import Ladic.NativeGeometricPicard
public import Ladic.GmTorsorZariskiModule
public import Ladic.SheafH1FiberTorsor
import all Ladic.NativeGeometricPicard

/-! Exact identification of the classification representative. The
classification proof is private; later modules use this equality without
unfolding the classification construction. -/

public noncomputable section
universe u
namespace Ladic
open CategoryTheory AlgebraicGeometry AlgebraicGeometry.Scheme

private theorem nativeGeometricLineOfHOne_val_proof (X : Scheme.{u})
    (x : Sheaf.H.{u+1,u+1} (largeProetaleMultiplicativeGroup X) 1) :
    (nativeGeometricLineOfHOne X x).val =
      gmTorsorZariskiModule X
        (proetaleH1FiberTorsor X (largeProetaleMultiplicativeGroup X) x) := by
  rfl

/-- This is the original associated module, with equality rather than
merely a replacement representative or an unchosen isomorphism. -/
theorem nativeGeometricLineOfHOne_val (X : Scheme.{u})
    (x : Sheaf.H.{u+1,u+1} (largeProetaleMultiplicativeGroup X) 1) :
    (nativeGeometricLineOfHOne X x).val =
      gmTorsorZariskiModule X
        (proetaleH1FiberTorsor X (largeProetaleMultiplicativeGroup X) x) :=
  nativeGeometricLineOfHOne_val_proof X x

end Ladic
