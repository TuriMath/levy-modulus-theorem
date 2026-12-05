import Mathlib

/-!
# Lévy's modulus of continuity theorem — statement A (Noether)

Source (Wikipedia, "Lévy's modulus of continuity theorem", *Statement of the result*;
P. Lévy 1937/1954; Mörters–Peres Thm 1.14; Karatzas–Shreve Thm 2.9.25):

> Let B : [0, 1] × Ω → ℝ be a standard Wiener process. Then, almost surely,
> lim_{h → 0} sup_{t, t′ ≤ 1; |t − t′| ≤ h} |B_{t′} − B_t| / √(2 h log(1/h)) = 1.
-/

namespace TuriMath.LevyModulusTheorem.A

open MeasureTheory ProbabilityTheory Filter
open scoped NNReal Topology

/-- The modulus of continuity of a path `f` on `[0, 1]` at scale `h`:
`sup { |f t' - f t| : t, t' ∈ [0, 1], |t - t'| ≤ h }`.

Times are `ℝ≥0` (Mathlib's index type for Brownian motion), so `t, t' ≥ 0` is built in and
`t ≤ 1`, `t' ≤ 1` cut out `[0, 1]`. The distance `|t' - t|` is taken in `ℝ` (casts), not with
truncated `ℝ≥0` subtraction. The set always contains `0` (take `t = t' = 0`); for a continuous
path it is bounded above (see the sanity section), so `sSup` is the true supremum. -/
noncomputable def modulus (f : ℝ≥0 → ℝ) (h : ℝ) : ℝ :=
  sSup {x : ℝ | ∃ t t' : ℝ≥0, t ≤ 1 ∧ t' ≤ 1 ∧ |(t' : ℝ) - (t : ℝ)| ≤ h ∧ x = |f t' - f t|}

/-- **Lévy's modulus of continuity theorem.**

Mapping from the source quote to the Lean:
* "Ω", a probability space: `Ω : Type`, `[MeasurableSpace Ω]`, `P : Measure Ω` with
  `[IsProbabilityMeasure P]`.
* "B : [0, 1] × Ω → ℝ a standard Wiener process": `B : ℝ≥0 → Ω → ℝ` with
  `IsBrownianReal B P` (Mathlib: finite-dimensional laws of standard Brownian motion — centred
  Gaussian, covariance `min s t`, so `B 0 = 0` a.s. — plus a.s. continuous paths). The process
  is indexed by `[0, ∞)`; only times in `[0, 1]` enter (issue notes allow this).
* "sup_{t, t′ ≤ 1; |t − t′| ≤ h} |B_{t′} − B_t|": `modulus (B · ω) h` (see its docstring).
* "√(2 h log(1/h))": `√(2 * h * Real.log (1 / h))`, natural log.
* "lim_{h → 0}": `Tendsto … (𝓝[>] 0)`, i.e. `h → 0⁺` (the denominator is defined and
  positive for `0 < h < 1`).
* "= 1": the limit exists and equals `1`: `Tendsto … (𝓝 1)`. This is both bounds at once
  (limsup ≤ 1 and liminf ≥ 1).
* "almost surely": `∀ᵐ ω ∂P`.

`Ω : Type` (universe 0) is the usual choice for a sample space. -/
def Statement : Prop :=
  ∀ (Ω : Type) [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (B : ℝ≥0 → Ω → ℝ),
    IsBrownianReal B P →
    ∀ᵐ ω ∂P, Tendsto (fun h : ℝ => modulus (B · ω) h / √(2 * h * Real.log (1 / h)))
      (𝓝[>] 0) (𝓝 1)

/-! ## Sanity section

The hypotheses are `IsProbabilityMeasure P` and `IsBrownianReal B P`. That they hold at once
is the **existence of Brownian motion** (Wiener 1923), which Mathlib at this pin does *not*
contain: it defines `IsBrownianReal` but constructs no process satisfying it. So a full
joint-satisfiability `example` cannot be proved here; I flag this on the issue. Mathematically
the hypotheses are satisfiable in `Type` (e.g. `Ω = ℝ≥0 → ℝ` or `C([0, ∞), ℝ)` with Wiener
measure).

What is checked instead:
1. For every continuous path the set inside `modulus` is nonempty and bounded above, so
   `modulus` is a genuine supremum on the a.s. event where `IsBrownianReal` gives continuity.
2. The denominator `√(2 h log(1/h))` is strictly positive for `0 < h < 1`, so near `0⁺` the
   ratio is not a Lean `x / 0 = 0` artefact.
3. `modulus` of a continuous path is nonnegative. -/

section Sanity

/-- The set inside `modulus` is nonempty. -/
example (f : ℝ≥0 → ℝ) (h : ℝ) (hh : 0 ≤ h) :
    {x : ℝ | ∃ t t' : ℝ≥0, t ≤ 1 ∧ t' ≤ 1 ∧ |(t' : ℝ) - (t : ℝ)| ≤ h ∧
      x = |f t' - f t|}.Nonempty :=
  ⟨0, 0, 0, zero_le_one, zero_le_one, by simpa using hh, by simp⟩

lemma bddAbove_of_continuous (f : ℝ≥0 → ℝ) (hf : Continuous f) (h : ℝ) :
    BddAbove {x : ℝ | ∃ t t' : ℝ≥0, t ≤ 1 ∧ t' ≤ 1 ∧ |(t' : ℝ) - (t : ℝ)| ≤ h ∧
      x = |f t' - f t|} := by
  obtain ⟨C, hC⟩ :=
    (isCompact_Icc (a := (0 : ℝ≥0)) (b := 1)).exists_bound_of_continuousOn hf.continuousOn
  refine ⟨C + C, ?_⟩
  rintro x ⟨t, t', ht, ht', -, rfl⟩
  have h1 := hC t ⟨zero_le, ht⟩
  have h2 := hC t' ⟨zero_le, ht'⟩
  rw [Real.norm_eq_abs] at h1 h2
  calc |f t' - f t| ≤ |f t'| + |f t| := abs_sub _ _
    _ ≤ C + C := add_le_add h2 h1

/-- The denominator is positive for `0 < h < 1`. -/
example (h : ℝ) (h0 : 0 < h) (h1 : h < 1) : 0 < √(2 * h * Real.log (1 / h)) := by
  apply Real.sqrt_pos.mpr
  have : 0 < Real.log (1 / h) := Real.log_pos (by rw [lt_div_iff₀ h0]; linarith)
  positivity

/-- `modulus` of a continuous path is nonnegative (it dominates `|f 0 - f 0| = 0`). -/
example (f : ℝ≥0 → ℝ) (hf : Continuous f) (h : ℝ) (hh : 0 ≤ h) : 0 ≤ modulus f h :=
  le_csSup (bddAbove_of_continuous f hf h) ⟨0, 0, zero_le_one, zero_le_one, by simpa using hh,
    by simp⟩

end Sanity

end TuriMath.LevyModulusTheorem.A
