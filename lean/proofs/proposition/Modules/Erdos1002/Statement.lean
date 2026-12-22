/-
Adapted for the Lean4Human proof checker.
Source: https://github.com/ronut01/erdos1002-lean/tree/df65b95a89f70893050d4c8eae554232af255519
Gauss map development by Shouqiao Wang, from the vendored wang_substrate.
MIT License

Copyright (c) 2026 Shouqiao Wang

Permission is hereby granted, free of charge, to any person obtaining a copy
of this software and associated documentation files (the "Software"), to deal
in the Software without restriction, including without limitation the rights
to use, copy, modify, merge, publish, distribute, sublicense, and/or sell
copies of the Software, and to permit persons to whom the Software is
furnished to do so, subject to the following conditions:

The above copyright notice and this permission notice shall be included in all
copies or substantial portions of the Software.

THE SOFTWARE IS PROVIDED "AS IS", WITHOUT WARRANTY OF ANY KIND, EXPRESS OR
IMPLIED, INCLUDING BUT NOT LIMITED TO THE WARRANTIES OF MERCHANTABILITY,
FITNESS FOR A PARTICULAR PURPOSE AND NONINFRINGEMENT. IN NO EVENT SHALL THE
AUTHORS OR COPYRIGHT HOLDERS BE LIABLE FOR ANY CLAIM, DAMAGES OR OTHER
LIABILITY, WHETHER IN AN ACTION OF CONTRACT, TORT OR OTHERWISE, ARISING FROM,
OUT OF OR IN CONNECTION WITH THE SOFTWARE OR THE USE OR OTHER DEALINGS IN THE
SOFTWARE.
-/

/-
Copyright (c) 2026 Shouqiao Wang. All rights reserved.
Released under the MIT License.
Author: Shouqiao Wang.

Vendored VERBATIM (this header excepted) from
  https://github.com/ShouqiaoW/erdos  @ d28713ac8245ca86a686b8c67370a8d19d81b242
  original path: 1002/lean/Erdos1002/Statement.lean
for use as shared infrastructure in the Kwon Erdős-1002 formalization.
Not our work; see wang_substrate/PROVENANCE.md.
-/
import Mathlib

/-!
# Erdős Problem 1002: exact statement

The theorem is stated directly in terms of Lebesgue distribution
functions.  This keeps the fixed starting point, the full integer sequence,
every real threshold, and the normalization from the original problem
explicit.
-/

open Filter MeasureTheory Set
open scoped BigOperators

namespace Erdos1002

noncomputable section

/-- The centered sawtooth used in Erdős Problem 1002. -/
def sawtooth (x : ℝ) : ℝ :=
  (1 : ℝ) / 2 - Int.fract x

/-- The finite rotation sum from k = 1 through k = N. -/
def rotationSum (N : ℕ) (α : ℝ) : ℝ :=
  ∑ k ∈ Finset.Icc 1 N, sawtooth ((k : ℝ) * α)

/-- The normalization appearing in the problem. -/
def normalizedRotationSum (N : ℕ) (α : ℝ) : ℝ :=
  rotationSum N α / Real.log (N : ℝ)

/-- The finite-N distribution function under uniform Lebesgue measure
on the open unit interval. -/
def distributionValue (N : ℕ) (c : ℝ) : ℝ :=
  (volume
    {α : ℝ | α ∈ Ioo (0 : ℝ) 1 ∧ normalizedRotationSum N α ≤ c}).toReal

/-- The centered Cauchy distribution function with scale 1 / (2π). -/
def cauchyLimitCDF (c : ℝ) : ℝ :=
  (1 : ℝ) / 2 + (1 / Real.pi) * Real.arctan (2 * Real.pi * c)

/-- The exact affirmative conclusion of Erdős Problem 1002 claimed by
the manuscript. -/
def Erdos1002Conclusion : Prop :=
  ∀ c : ℝ,
    Tendsto (fun N : ℕ => distributionValue N c) atTop
      (nhds (cauchyLimitCDF c))

end

end Erdos1002
