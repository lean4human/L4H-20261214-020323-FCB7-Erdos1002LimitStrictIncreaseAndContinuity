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
  original path: 1002/lean/Erdos1002/FiniteFacts.lean
for use as shared infrastructure in the Kwon Erdős-1002 formalization.
Not our work; see wang_substrate/PROVENANCE.md.
-/
import Erdos1002.Sawtooth

/-!
# Elementary finite facts for Erdős Problem 1002

This file establishes the measurability and basic measure bounds needed
before any limiting argument.
-/

open MeasureTheory Set
open scoped BigOperators ENNReal

namespace Erdos1002

noncomputable section

theorem measurable_rotationSum (N : ℕ) : Measurable (rotationSum N) := by
  classical
  unfold rotationSum
  exact Finset.measurable_fun_sum (Finset.Icc 1 N) fun k _ =>
    sawtooth_measurable.comp (measurable_const.mul measurable_id)

theorem measurable_normalizedRotationSum (N : ℕ) :
    Measurable (normalizedRotationSum N) := by
  exact (measurable_rotationSum N).div_const _

theorem measurableSet_distributionEvent (N : ℕ) (c : ℝ) :
    MeasurableSet
      {α : ℝ | α ∈ Ioo (0 : ℝ) 1 ∧ normalizedRotationSum N α ≤ c} := by
  exact measurableSet_Ioo.inter
    (measurableSet_le (measurable_normalizedRotationSum N) measurable_const)

theorem volume_distributionEvent_le_one (N : ℕ) (c : ℝ) :
    volume {α : ℝ | α ∈ Ioo (0 : ℝ) 1 ∧ normalizedRotationSum N α ≤ c} ≤ 1 := by
  calc
    volume {α : ℝ | α ∈ Ioo (0 : ℝ) 1 ∧ normalizedRotationSum N α ≤ c}
        ≤ volume (Ioo (0 : ℝ) 1) := measure_mono fun _ hα => hα.1
    _ = 1 := by simp

theorem distributionValue_nonneg (N : ℕ) (c : ℝ) :
    0 ≤ distributionValue N c := by
  exact ENNReal.toReal_nonneg

theorem distributionValue_le_one (N : ℕ) (c : ℝ) :
    distributionValue N c ≤ 1 := by
  rw [distributionValue, ← ENNReal.toReal_one]
  exact ENNReal.toReal_mono (by simp) (volume_distributionEvent_le_one N c)

theorem distributionValue_mono {N : ℕ} : Monotone (distributionValue N) := by
  intro c d hcd
  unfold distributionValue
  apply ENNReal.toReal_mono
  · exact ne_of_lt
      (lt_of_le_of_lt (volume_distributionEvent_le_one N d) ENNReal.one_lt_top)
  · apply measure_mono
    intro α hα
    exact ⟨hα.1, hα.2.trans hcd⟩

end

end Erdos1002
