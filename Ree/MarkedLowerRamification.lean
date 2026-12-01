/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module
public import Ree.LaurentRamificationGroups
public import Ree.LaurentBorelGroup
public import Ree.BorelGroup
import Ree.BorelRamificationConductor

/-! A small public interface to the valuation-defined filtration. The
degree-D character calculation is a private proof dependency only. The
subgroup is defined directly by restriction of the Laurent ramification
group; its membership and cardinality are proved by the filtration
theorems, rather than specified as inputs. -/

@[expose] public noncomputable section
namespace Ree

def markedLowerRamificationGroup (n i : ℕ) : Subgroup (BorelGroup n) :=
  (LaurentTower.lowerRamificationGroup n i).comap
    (LaurentTower.borelGaloisEquiv n).toMonoidHom

theorem markedLowerRamificationGroup_membership (n i : ℕ) (hi : 1 ≤ i)
    (g : BorelGroup n) :
    g ∈ markedLowerRamificationGroup n i ↔
      g.right = 1 ∧ (i ≤ 1 ∨ g.left.A = 0 ∧
        (i ≤ 3*h n+1 ∨ g.left.B = 0 ∧ (i ≤ q n+3*h n+1 ∨ g.left.C = 0))) :=
  borelLowerRamificationGroup_membership n i hi g

theorem markedLowerRamificationGroup_card (n i : ℕ) (hi : 1 ≤ i)
    (hi' : i ≤ q n+3*h n+1) :
    Nat.card (markedLowerRamificationGroup n i) =
      if i ≤ 1 then q n^3 else if i ≤ 3*h n+1 then q n^2 else q n :=
  borelLowerRamificationGroup_card n i hi hi'

theorem markedLowerRamificationGroup_trivial (n i : ℕ) (hi : q n+3*h n+2 ≤ i) :
    markedLowerRamificationGroup n i = ⊥ :=
  borelLowerRamificationGroup_trivial n i hi

end Ree
