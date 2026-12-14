import Target
import Kwon1002.FormalConjectures

open Real Set Filter Finset MeasureTheory

theorem erdos1002_of_cauchy_limit
    (limit : ∀ c : ℝ, Tendsto
      (fun n : ℕ => (volume {α : ℝ | α ∈ Ioo (0 : ℝ) 1 ∧
        (1 / log (n : ℝ)) *
          ∑ k ∈ Icc (1 : ℕ) n, (1 / 2 - Int.fract (α * (k : ℝ))) ≤ c}).toReal)
      atTop (nhds (1 / 2 + (1 / π) * arctan (2 * π * c)))) :
    wishpool_target_prop := by
  refine ⟨fun c => 1 / 2 + (1 / π) * arctan (2 * π * c), ?_, ?_, limit⟩
  · intro a b hab
    have scale : 0 < 2 * π := mul_pos (by norm_num) pi_pos
    have hangle := arctan_strictMono (mul_lt_mul_of_pos_left hab scale)
    exact add_lt_add_right (mul_lt_mul_of_pos_left hangle (one_div_pos.mpr pi_pos)) _
  · exact continuous_const.add (continuous_const.mul
      (continuous_arctan.comp (continuous_const.mul continuous_id)))


theorem wishpool_solution : wishpool_target_prop :=
  erdos1002_of_cauchy_limit Kwon1002.FormalConjectures.erdos_1002_cauchy
