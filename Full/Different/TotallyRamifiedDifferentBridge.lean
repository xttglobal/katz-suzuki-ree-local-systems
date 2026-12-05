import ReePrymRamificationDifferentLaw
import Full.Different.TotallyRamifiedDifferent

/-!
Discharges the library hypothesis `Ree.DefiningField.PrymModel.TotallyRamifiedDifferentFormula`
using the Mathlib-only proof in `Full/Different/TotallyRamifiedDifferent.lean`.
-/

namespace Full.Different

theorem ree_totallyRamifiedDifferentFormula :
    Ree.DefiningField.PrymModel.TotallyRamifiedDifferentFormula :=
  totallyRamifiedDifferentFormula'

end Full.Different

#print axioms Full.Different.ree_totallyRamifiedDifferentFormula
