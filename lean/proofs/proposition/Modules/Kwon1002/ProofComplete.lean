/-
Adapted for the Lean4Human proof checker.
Source: https://github.com/ronut01/erdos1002-lean/tree/df65b95a89f70893050d4c8eae554232af255519
Lean formalization by Sangyoon Kwon, Ibrahim Mian and Shayaan Siddique.
Licensed under Apache-2.0.
-/

import Kwon1002.Prop64Final
import Kwon1002.TailTransferCauchy

/-!
# Completion of Kwon's Theorem 1.1

The existing endgame already proves Corollary 5.3 and Section 7.  Feeding it
the assumption-clean Proposition 6.4 from `Prop64Final` closes the last remaining
manuscript input.
-/

namespace Kwon1002.ProofComplete

/-- Kwon's Theorem 1.1 with Proposition 6.4 discharged. -/
theorem erdos1002Conclusion : Erdos1002Conclusion :=
  TailTransferCauchy.erdos1002Conclusion_of_prop64_T
    Prop64.prop_6_4_bounded_remainder_weak_law

/-- The official existential form, with Proposition 6.4 discharged. -/
theorem erdos1002Official : Erdos1002Official :=
  TailTransferCauchy.erdos1002Official_of_prop64_T
    Prop64.prop_6_4_bounded_remainder_weak_law


end Kwon1002.ProofComplete
