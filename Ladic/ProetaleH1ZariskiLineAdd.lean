/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import Ladic.GmTorsorZariskiTensorIso
public import Ladic.ProetaleH1ZariskiLineInjective
public import Ladic.ProetaleH1LineTensor

/-! Addition in the H1(Gm) is carried to the sheaf tensor of geometric
lines. -/

@[expose] public noncomputable section
universe u
namespace Ladic
open CategoryTheory AlgebraicGeometry
set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true
attribute [local instance] nativeLineOverWeakSheafify nativeLineOverLocallyBijective

def proetaleH1ZariskiLineAddIso (X : Scheme.{u})
    (x y : Sheaf.H.{u+1,u+1} (largeProetaleMultiplicativeGroup X) 1) :
    proetaleH1ZariskiLine X (x + y) ≅
      moduleTensor (R := X.sheaf.obj) (proetaleH1ZariskiLine X x) (proetaleH1ZariskiLine X y) :=
  (gmTorsorZariskiTensorIso X
    (proetaleH1FiberTorsor X (largeProetaleMultiplicativeGroup X) x)
    (proetaleH1FiberTorsor X (largeProetaleMultiplicativeGroup X) y)
    (proetaleH1FiberTorsor X (largeProetaleMultiplicativeGroup X) (x + y))
    (proetaleH1AssociatedLineAddIso X x y).inv).symm

end Ladic
