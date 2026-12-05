import Mathlib

/-!
# Lévy's modulus of continuity theorem: statement B (Gauss)

Source (Wikipedia, "Lévy's modulus of continuity theorem", *Statement of the result*;
Lévy 1954 p. 172; Mörters–Peres Thm 1.14; Karatzas–Shreve Thm 2.9.25):

> Let B : [0, 1] × Ω → ℝ be a standard Wiener process. Then, almost surely,
> lim_{h → 0} sup_{t, t′ ≤ 1; |t − t′| ≤ h} |B_{t′} − B_t| / √(2 h log(1/h)) = 1.

This is the elementary phrasing: the Wiener process is spelled out by its defining
properties (no `IsBrownianReal`), and "the sup of the ratio tends to 1" is written as the
two ε–δ bounds it amounts to (no `sSup`, no filters).

## Mapping, source → Lean

* "Ω", the probability space            → `Ω : Type`, `[MeasurableSpace Ω]`, `P` with `[IsProbabilityMeasure P]`.
* "B : [0, 1] × Ω → ℝ"                  → `B : ℝ → Ω → ℝ`, a Wiener process on the half-line
                                           `t ≥ 0`, looked at only on `Icc 0 1` in the conclusion
                                           (the issue notes allow a process on [0, ∞) restricted
                                           to [0, 1]; times `t < 0` are never used).
* "standard Wiener process"              → `IsStdWiener P B`:
    - B₀ = 0                             → `start_zero` (almost surely);
    - B_t − B_s ~ N(0, t − s), 0 ≤ s ≤ t → `increment_law` (law under `P` is `gaussianReal 0 (t - s)`);
    - independent increments             → `indep_increments` (increments over any increasing
                                           finite grid in [0, ∞) are mutually independent, `iIndepFun`);
    - continuous paths                   → `continuous_paths` (almost surely, on `Ici 0`).
* "√(2 h log(1/h))"                      → `levyModulus h = Real.sqrt (2 * h * Real.log (1 / h))`
                                           (natural log; positive for 0 < h < 1).
* "almost surely"                        → `∀ᵐ ω ∂P`.
* "lim_{h → 0}" (from above)             → `∀ ε > 0, ∃ δ > 0, ∀ h, 0 < h → h < δ → …`.
* "sup … ≤ 1 + ε" (upper half of "= 1")  → every pair `t, t' ∈ [0,1]` with `|t − t'| ≤ h`
                                           has `|B t' − B t| ≤ (1 + ε) · levyModulus h`.
* "sup … > 1 − ε" (lower half of "= 1")  → some pair `t, t' ∈ [0,1]` with `|t − t'| ≤ h`
                                           has `(1 − ε) · levyModulus h < |B t' − B t|`.

The ε–δ form is equivalent to `lim sup-ratio = 1` because, on the almost-sure event of
continuous paths, the set of ratios is nonempty and bounded (continuous function on a compact
set), so `sSup ≤ 1 + ε ↔ all ratios ≤ 1 + ε` and `1 − ε < sSup ↔ some ratio > 1 − ε`.
Both directions (limsup ≤ 1 and liminf ≥ 1) are stated, as the issue asks.
-/

open MeasureTheory ProbabilityTheory Set
open scoped NNReal

namespace TuriMath.LevyModulusTheorem.B

/-- Lévy's modulus `√(2 h log(1/h))`. -/
noncomputable def levyModulus (h : ℝ) : ℝ := Real.sqrt (2 * h * Real.log (1 / h))

/-- `B` is a standard Wiener process on the times `t ≥ 0` under `P`,
spelled out by its defining properties. -/
structure IsStdWiener {Ω : Type} [MeasurableSpace Ω] (P : Measure Ω)
    (B : ℝ → Ω → ℝ) : Prop where
  /-- `B₀ = 0` almost surely. -/
  start_zero : ∀ᵐ ω ∂P, B 0 ω = 0
  /-- For `0 ≤ s ≤ t`, the increment `B_t − B_s` is normal with mean 0 and variance `t − s`. -/
  increment_law : ∀ s t : ℝ, 0 ≤ s → s ≤ t →
    P.map (fun ω => B t ω - B s ω) = gaussianReal 0 (Real.toNNReal (t - s))
  /-- For any grid `0 ≤ τ₀ ≤ τ₁ ≤ … ≤ τₙ`, the increments `B_{τᵢ₊₁} − B_{τᵢ}` are
  mutually independent. -/
  indep_increments : ∀ (n : ℕ) (τ : Fin (n + 1) → ℝ), Monotone τ → 0 ≤ τ 0 →
    iIndepFun (fun (i : Fin n) (ω : Ω) => B (τ i.succ) ω - B (τ i.castSucc) ω) P
  /-- Almost every sample path is continuous on `[0, ∞)`. -/
  continuous_paths : ∀ᵐ ω ∂P, ContinuousOn (fun t => B t ω) (Ici 0)

/-- **Lévy's modulus of continuity theorem**, elementary ε–δ form. -/
def Statement : Prop :=
  ∀ (Ω : Type) [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (B : ℝ → Ω → ℝ), IsStdWiener P B →
    ∀ᵐ ω ∂P, ∀ ε : ℝ, 0 < ε → ∃ δ : ℝ, 0 < δ ∧ ∀ h : ℝ, 0 < h → h < δ →
      (∀ t t' : ℝ, t ∈ Icc (0 : ℝ) 1 → t' ∈ Icc (0 : ℝ) 1 → |t - t'| ≤ h →
          |B t' ω - B t ω| ≤ (1 + ε) * levyModulus h) ∧
      (∃ t t' : ℝ, t ∈ Icc (0 : ℝ) 1 ∧ t' ∈ Icc (0 : ℝ) 1 ∧ |t - t'| ≤ h ∧
          (1 - ε) * levyModulus h < |B t' ω - B t ω|)

/-! ## Sanity section

Joint satisfiability of `IsStdWiener` is the existence of Brownian motion, which is not
in Mathlib at the pin (fc4f59e has `IsBrownianReal` but no construction). What we can check: -/

/-- The modulus is positive on `(0, 1)`, so the ratio in the source is well defined there. -/
example (h : ℝ) (h0 : 0 < h) (h1 : h < 1) : 0 < levyModulus h := by
  unfold levyModulus
  apply Real.sqrt_pos.mpr
  have : 0 < Real.log (1 / h) := Real.log_pos (one_lt_one_div h0 h1)
  positivity

/-- Concrete case h = 1/4: `levyModulus (1/4) ^ 2 = (1/2) · log 4`. -/
example : levyModulus (1 / 4) ^ 2 = 1 / 2 * Real.log 4 := by
  unfold levyModulus
  rw [Real.sq_sqrt (by have := Real.log_nonneg (by norm_num : (1 : ℝ) ≤ 4); norm_num; positivity)]
  norm_num

/-- Concrete case h = 1: `log 1 = 0`, so the modulus vanishes (why h must go to 0). -/
example : levyModulus 1 = 0 := by simp [levyModulus]

/-- The hypothesis is not vacuous-by-triviality: the zero process is *not* a standard Wiener
process (its increment `B₁ − B₀` is the point mass at 0, not `N(0, 1)`). -/
example (Ω : Type) [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P] :
    ¬ IsStdWiener P (fun _ _ => (0 : ℝ)) := by
  intro hW
  have h := hW.increment_law 0 1 le_rfl zero_le_one
  have h' := congrArg (fun μ : Measure ℝ => μ {0}) h
  simp only [sub_self, Measure.map_const, measure_univ, one_smul, sub_zero,
    Real.toNNReal_one] at h'
  have := nullSingletonClass_gaussianReal (μ := 0) (v := 1) one_ne_zero
  rw [Measure.dirac_apply_of_mem (mem_singleton 0), measure_singleton] at h'
  exact one_ne_zero h'

/-- The conclusion is not trivially true: a constant (zero) path violates the lower bound
(take ε = 1/2; the increments are all 0, but `(1/2) · levyModulus h > 0` for small h). -/
example : ¬ (∀ ε : ℝ, 0 < ε → ∃ δ : ℝ, 0 < δ ∧ ∀ h : ℝ, 0 < h → h < δ →
      ∃ t t' : ℝ, t ∈ Icc (0 : ℝ) 1 ∧ t' ∈ Icc (0 : ℝ) 1 ∧ |t - t'| ≤ h ∧
          (1 - ε) * levyModulus h < |(0 : ℝ) - 0|) := by
  intro H
  obtain ⟨δ, hδ, hH⟩ := H (1 / 2) (by norm_num)
  set h := min (δ / 2) (1 / 2) with hh
  have h0 : 0 < h := by positivity
  have hδ' : h < δ := lt_of_le_of_lt (min_le_left _ _) (by linarith)
  have h1 : h < 1 := lt_of_le_of_lt (min_le_right _ _) (by norm_num)
  obtain ⟨t, t', -, -, -, hlt⟩ := hH h h0 hδ'
  have hpos : 0 < levyModulus h := by
    unfold levyModulus
    apply Real.sqrt_pos.mpr
    have : 0 < Real.log (1 / h) := Real.log_pos (one_lt_one_div h0 h1)
    positivity
  simp at hlt
  linarith

end TuriMath.LevyModulusTheorem.B
