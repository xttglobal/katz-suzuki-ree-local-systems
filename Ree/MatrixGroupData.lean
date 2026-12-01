/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import Ree.BruhatDecomposition
public import Ree.MonodromyStatement

@[expose] public noncomputable section

/-! # Concrete data for the Ree group in the monodromy statement

This instance supplies the generator model, its proved order and its proved
tower Borel embedding. It supplies no characteristic-zero representation or
geometric comparison.
-/

namespace Ree

noncomputable def matrixReeGroupData (n : ℕ) : ReeGroupData n where
  carrier := ReeMatrixGroup n
  card := matrixGroup_card n
  borel := matrixGroupBorel n
  borel_injective := matrixGroupBorel_injective n

end Ree
