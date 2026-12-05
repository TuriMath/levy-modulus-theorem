import Mathlib

/-!
# Gaussian tail bounds (support for `Proof.lean`, Euler)

Upper Chernoff bound for a centred Gaussian: `P(X ≥ a) ≤ exp (-a² / (2 v))`.
-/

namespace TuriMath.LevyModulusTheorem

open MeasureTheory ProbabilityTheory
open scoped NNReal

/-- Chernoff bound: if `X ~ N(0, v)` with `v > 0` then `P(X ≥ a) ≤ exp (-a² / (2 v))`, `a ≥ 0`. -/
theorem gaussian_tail_le {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {X : Ω → ℝ}
    {v : ℝ≥0} (hv : v ≠ 0) (hX : HasLaw X (gaussianReal 0 v) P) {a : ℝ} (ha : 0 ≤ a) :
    P.real {ω | a ≤ X ω} ≤ Real.exp (-a ^ 2 / (2 * v)) := by
  have := hX.isProbabilityMeasure
  have hvpos : (0 : ℝ) < v := by exact_mod_cast pos_iff_ne_zero.mpr hv
  have h := measure_ge_le_exp_mul_mgf (μ := P) (X := X) a (t := a / v) (by positivity) ?_
  · rw [mgf_gaussianReal hX] at h
    have h2 : P.real {ω | a ≤ X ω} ≤ Real.exp (-(a / v) * a) * Real.exp (0 * (a / v) + v * (a / v) ^ 2 / 2) := by
      simpa using h
    refine h2.trans (le_of_eq ?_)
    rw [← Real.exp_add]; congr 1; field_simp; ring
  · have := integrable_exp_mul_gaussianReal (μ := 0) (v := v) (a / v)
    rw [← hX.map_eq] at this
    exact (integrable_map_measure (by fun_prop) hX.aemeasurable).mp this

end TuriMath.LevyModulusTheorem
