import Mathlib

def wishpool_target_prop : Prop := (
∃ g : ℝ → ℝ,
  StrictMono g ∧
  Continuous g ∧
  let f := fun (α : ℝ) (n : ℕ) =>
    (1 / Real.log (n : ℝ)) *
      Finset.sum (Finset.Icc (1 : ℕ) n) (fun k => 1 / 2 - Int.fract (α * (k : ℝ)))
  ∀ c : ℝ,
    Filter.Tendsto
      (fun n : ℕ => (MeasureTheory.volume {α : ℝ | α ∈ Set.Ioo (0 : ℝ) 1 ∧ f α n ≤ c}).toReal)
      Filter.atTop (nhds (g c))
)
