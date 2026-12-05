/-
Copyright (c) 2026 XTT. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import KatzSuzukiRee
import Full.Assembly.MainTheorem
import Full.Assembly.ReePrymMain
import Full.Assembly.ReeTheorem2Sheaf
import Full.Assembly.ReeASFrobeniusSign

-- Version 1 (library `KatzSuzukiRee`): the Theorem 1 and §1 declarations take the paper's
-- comparisons as hypotheses (see README).
-- Theorem 1, characteristic two (Suzuki)
#print axioms Suzuki.GrossMonodromy.katzSuzukiAffineImageFromProperSupport
-- Theorem 1, characteristic three (Ree)
#print axioms Ree.RationalEquationField.katzOriginalReeGeometricMonodromyOfAdicTorsorsAndEtaleExcision
-- §1, Pryms of the Ree curves
#print axioms Ree.RationalEquationField.katzReePrym_fourierPolynomial
#print axioms Ree.RationalEquationField.katzReePrym_definingField
#print axioms Ree.RationalEquationField.katzReePrym_closedNewtonLocus
-- Theorem 2
#print axioms Ree.DefiningField.katz_ree_trace
#print axioms Ree.DefiningField.definingField_table
-- §2
#print axioms Ree.DefiningField.rounded_definingField_traceFrequency
#print axioms Ree.DefiningField.subfield_table

-- Version 2 (library `Full`): every hypothesis of these is a
-- standard result (HYPOTHESES.md), except the arguments Z, closed, fiber of
-- reePrymClosedNewtonLocusMain (N1).
-- Theorem 1, both families
#print axioms Ree.RationalEquationField.reeMainTheorem
#print axioms Suzuki.GrossMonodromy.suzukiMainTheorem
-- Version 1's Prym input `ReeLocalComparisonAt`, now a theorem
#print axioms Ree.RationalEquationField.reeLocalComparisonAt_proved
-- §1, the Ree coordinate and the Pryms
#print axioms Ree.RationalEquationField.reeDefiningFieldArithmeticMain
#print axioms Ree.RationalEquationField.reePrymDefiningFieldMain
#print axioms Ree.RationalEquationField.reePrymFourierPolynomialMain
#print axioms Ree.RationalEquationField.reePrymClosedNewtonLocusMain
-- Theorem 2 as a stalk trace, and the R15 sign convention
#print axioms Ree.RationalEquationField.reeTheorem2_stalkTrace
#print axioms ReeASFrobeniusSign.stalkFrobenius_trace_eq
