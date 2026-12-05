import Theorems.LevyModulusTheorem.B

/-!
# Gaussian tail bounds and increment laws (support for `Proof.lean`, Euler)
-/

namespace TuriMath.LevyModulusTheorem

open MeasureTheory ProbabilityTheory Set
open scoped NNReal

/-- Chernoff bound: if `X ~ N(0, v)` with `v > 0` then `P(X ≥ a) ≤ exp (-a² / (2 v))`, `a ≥ 0`. -/
theorem gaussian_tail_le {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {X : Ω → ℝ}
    {v : ℝ≥0} (hv : v ≠ 0) (hX : HasLaw X (gaussianReal 0 v) P) {a : ℝ} (ha : 0 ≤ a) :
    P.real {ω | a ≤ X ω} ≤ Real.exp (-a ^ 2 / (2 * v)) := by
  have := hX.isProbabilityMeasure
  have hvpos : (0 : ℝ) < v := by exact_mod_cast pos_iff_ne_zero.mpr hv
  have h := measure_ge_le_exp_mul_mgf (μ := P) (X := X) a (t := a / v) (by positivity) ?_
  · rw [mgf_gaussianReal hX] at h
    have h2 : P.real {ω | a ≤ X ω} ≤ Real.exp (-(a / v) * a) *
        Real.exp (0 * (a / v) + v * (a / v) ^ 2 / 2) := by
      simpa using h
    refine h2.trans (le_of_eq ?_)
    rw [← Real.exp_add]; congr 1; field_simp; ring
  · have := integrable_exp_mul_gaussianReal (μ := 0) (v := v) (a / v)
    rw [← hX.map_eq] at this
    exact (integrable_map_measure (by fun_prop) hX.aemeasurable).mp this

/-- Two-sided Chernoff bound: `P(|X| ≥ a) ≤ 2 exp (-a² / (2 v))`. -/
theorem gaussian_abs_tail_le {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {X : Ω → ℝ}
    {v : ℝ≥0} (hv : v ≠ 0) (hX : HasLaw X (gaussianReal 0 v) P) {a : ℝ} (ha : 0 ≤ a) :
    P.real {ω | a ≤ |X ω|} ≤ 2 * Real.exp (-a ^ 2 / (2 * v)) := by
  have := hX.isProbabilityMeasure
  have hneg : HasLaw (-X) (gaussianReal 0 v) P := by simpa using gaussianReal_neg hX
  have h1 := gaussian_tail_le hv hX ha
  have h2 := gaussian_tail_le hv hneg ha
  have hsub : {ω | a ≤ |X ω|} ⊆ {ω | a ≤ X ω} ∪ {ω | a ≤ (-X) ω} := by
    intro ω hω
    simp only [Set.mem_setOf_eq, mem_union, Pi.neg_apply] at hω ⊢
    rcases le_abs'.mp hω with h | h
    · right; linarith
    · left; exact h
  calc P.real {ω | a ≤ |X ω|} ≤ P.real ({ω | a ≤ X ω} ∪ {ω | a ≤ (-X) ω}) :=
        measureReal_mono hsub
    _ ≤ P.real {ω | a ≤ X ω} + P.real {ω | a ≤ (-X) ω} := measureReal_union_le _ _
    _ ≤ 2 * Real.exp (-a ^ 2 / (2 * v)) := by linarith

/-- Lower bound for a Gaussian interval probability:
`N(0,v)((a, a + √v]) ≥ exp (-(a + √v)² / (2 v)) / √(2π)` for `a ≥ 0`. -/
theorem gaussianReal_Ioc_ge {v : ℝ≥0} (hv : v ≠ 0) {a : ℝ} (ha : 0 ≤ a) :
    Real.exp (-(a + √(v : ℝ)) ^ 2 / (2 * v)) / √(2 * Real.pi) ≤
      (gaussianReal 0 v).real (Ioc a (a + √(v : ℝ))) := by
  have hvpos : (0 : ℝ) < v := by exact_mod_cast pos_iff_ne_zero.mpr hv
  set b := a + √(v : ℝ) with hb
  set C := (√(2 * Real.pi * v))⁻¹ * Real.exp (-b ^ 2 / (2 * v)) with hC
  have hC0 : 0 ≤ C := by positivity
  have hle : ENNReal.ofReal C * volume (Ioc a b) ≤ gaussianReal 0 v (Ioc a b) := by
    rw [gaussianReal_apply 0 hv, ← setLIntegral_const]
    refine setLIntegral_mono (measurable_gaussianPDF 0 v) (fun x hx => ?_)
    unfold gaussianPDF
    refine ENNReal.ofReal_le_ofReal ?_
    rw [gaussianPDFReal_def, hC]
    simp only [sub_zero]
    have hb0 : 0 ≤ b := by rw [hb]; positivity
    gcongr
    all_goals linarith [hx.1, hx.2]
  have hvol : volume (Ioc a b) = ENNReal.ofReal (√(v : ℝ)) := by
    rw [Real.volume_Ioc]; congr 1; rw [hb]; ring
  rw [hvol, ← ENNReal.ofReal_mul hC0] at hle
  have hfin : gaussianReal 0 v (Ioc a b) ≠ ⊤ := measure_ne_top _ _
  have := (ENNReal.ofReal_le_iff_le_toReal hfin).mp hle
  refine le_trans (le_of_eq ?_) this
  rw [hC, Real.sqrt_mul' _ hvpos.le, mul_inv]
  have hs : 0 < √(v : ℝ) := Real.sqrt_pos.mpr hvpos
  field_simp

/-- `P(|X| ≤ a) ≤ 1 - exp (-(a + √v)² / (2 v)) / √(2π)` for `X ~ N(0, v)`, `a ≥ 0`. -/
theorem gaussian_abs_le_le {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {X : Ω → ℝ}
    {v : ℝ≥0} (hv : v ≠ 0) (hX : HasLaw X (gaussianReal 0 v) P) {a : ℝ} (ha : 0 ≤ a) :
    P.real {ω | |X ω| ≤ a} ≤
      1 - Real.exp (-(a + √(v : ℝ)) ^ 2 / (2 * v)) / √(2 * Real.pi) := by
  have hlow := gaussianReal_Ioc_ge hv ha
  rw [hX.measureReal_eq (p := fun x => |x| ≤ a) (measurableSet_le (by fun_prop) (by fun_prop))]
  have hdisj : Disjoint {x : ℝ | |x| ≤ a} (Ioc a (a + √(v : ℝ))) := by
    rw [Set.disjoint_left]
    intro x hx hx'
    simp only [Set.mem_setOf_eq] at hx
    have := le_abs_self x
    linarith [hx'.1]
  have hu := measureReal_union (μ := gaussianReal 0 v) hdisj measurableSet_Ioc
  have h1 : (gaussianReal 0 v).real ({x : ℝ | |x| ≤ a} ∪ Ioc a (a + √(v : ℝ))) ≤ 1 :=
    measureReal_le_one
  linarith

/-- Increments of an elementary Wiener process are Gaussian random variables (including
a.e.-measurability, which the increment law forces). -/
theorem hasLaw_incr {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {W : ℝ → Ω → ℝ} (hW : B.IsStdWiener P W) {s t : ℝ} (hs : 0 ≤ s) (hst : s < t) :
    HasLaw (fun ω => W t ω - W s ω) (gaussianReal 0 (t - s).toNNReal) P := by
  have hmap := hW.increment_law s t hs hst.le
  have hv : (t - s).toNNReal ≠ 0 := by simpa using hst
  refine ⟨?_, hmap⟩
  by_contra hc
  rw [Measure.map_of_not_aemeasurable_of_ne_zero hc (IsProbabilityMeasure.ne_zero P)] at hmap
  have := nullSingletonClass_gaussianReal (μ := 0) hv
  have h1 := congrArg (fun μ : Measure ℝ => μ {Classical.ofNonempty}) hmap
  simp only [measure_singleton, Measure.dirac_apply_of_mem (mem_singleton _)] at h1
  exact one_ne_zero h1

end TuriMath.LevyModulusTheorem
