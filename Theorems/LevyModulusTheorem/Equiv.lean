import Theorems.LevyModulusTheorem.A
import Theorems.LevyModulusTheorem.B

/-!
# Lévy's modulus of continuity theorem: A ↔ B (Euler)

The two statements are matched, never proved:
* hypotheses: Mathlib's `IsBrownianReal` on `ℝ≥0` (A) ↔ the elementary `IsStdWiener` on `ℝ`
  (B), through `HasIndepIncrements.isPreBrownianReal_of_hasLaw` and
  `IsPreBrownianReal.hasIndepIncrements`; processes are transported by `t ↦ (t : ℝ)` and
  `t ↦ t.toNNReal`;
* conclusions: on a continuous path, `modulus f h / √(2 h log (1/h)) → 1` as `h → 0⁺` (A) ↔
  the two ε–δ bounds (B).
-/

namespace TuriMath.LevyModulusTheorem

open MeasureTheory ProbabilityTheory Filter Set
open scoped NNReal Topology

/-- The set whose supremum is `A.modulus f h`. -/
private abbrev S (f : ℝ≥0 → ℝ) (h : ℝ) : Set ℝ :=
  {x : ℝ | ∃ t t' : ℝ≥0, t ≤ 1 ∧ t' ≤ 1 ∧ |(t' : ℝ) - (t : ℝ)| ≤ h ∧ x = |f t' - f t|}

private lemma levy_pos {h : ℝ} (h0 : 0 < h) (h1 : h < 1) : 0 < B.levyModulus h := by
  unfold B.levyModulus
  apply Real.sqrt_pos.mpr
  have : 0 < Real.log (1 / h) := Real.log_pos (one_lt_one_div h0 h1)
  positivity

/-- Sup-limit form ↔ ε–δ form, for a continuous path. -/
private lemma tendsto_iff_eps (f : ℝ≥0 → ℝ) (hf : Continuous f) :
    Tendsto (fun h : ℝ => A.modulus f h / √(2 * h * Real.log (1 / h))) (𝓝[>] 0) (𝓝 1) ↔
    ∀ ε : ℝ, 0 < ε → ∃ δ : ℝ, 0 < δ ∧ ∀ h : ℝ, 0 < h → h < δ →
      (∀ t t' : ℝ≥0, t ≤ 1 → t' ≤ 1 → |(t' : ℝ) - t| ≤ h →
          |f t' - f t| ≤ (1 + ε) * B.levyModulus h) ∧
      (∃ t t' : ℝ≥0, t ≤ 1 ∧ t' ≤ 1 ∧ |(t' : ℝ) - t| ≤ h ∧
          (1 - ε) * B.levyModulus h < |f t' - f t|) := by
  have hbdd : ∀ h, BddAbove (S f h) := A.bddAbove_of_continuous f hf
  have hne : ∀ h, 0 ≤ h → (S f h).Nonempty := fun h hh =>
    ⟨0, 0, 0, zero_le_one, zero_le_one, by simpa using hh, by simp⟩
  have hL : ∀ h, √(2 * h * Real.log (1 / h)) = B.levyModulus h := fun _ => rfl
  simp only [hL]
  constructor
  · intro hT ε hε
    have hev := (Metric.tendsto_nhds.mp hT) ε hε
    rw [eventually_nhdsWithin_iff, Metric.eventually_nhds_iff] at hev
    obtain ⟨δ, hδ, hH⟩ := hev
    refine ⟨min δ 1, by positivity, fun h h0 hδ' => ?_⟩
    have hd : dist h 0 < δ := by
      rw [Real.dist_eq, sub_zero, abs_of_pos h0]; exact lt_of_lt_of_le hδ' (min_le_left _ _)
    have h1 : h < 1 := lt_of_lt_of_le hδ' (min_le_right _ _)
    have hLp := levy_pos h0 h1
    have key := hH hd (mem_Ioi.mpr h0)
    rw [Real.dist_eq, abs_lt] at key
    obtain ⟨k1, k2⟩ := key
    have up : A.modulus f h < (1 + ε) * B.levyModulus h := by
      have := (div_lt_iff₀ hLp).mp (by linarith : A.modulus f h / B.levyModulus h < 1 + ε)
      linarith
    have lo : (1 - ε) * B.levyModulus h < A.modulus f h := by
      have := (lt_div_iff₀ hLp).mp (by linarith : 1 - ε < A.modulus f h / B.levyModulus h)
      linarith
    refine ⟨fun t t' ht ht' hh => ?_, ?_⟩
    · exact (le_csSup (hbdd h) ⟨t, t', ht, ht', hh, rfl⟩).trans up.le
    · obtain ⟨x, ⟨t, t', ht, ht', hh, rfl⟩, hx⟩ := exists_lt_of_lt_csSup (hne h h0.le) lo
      exact ⟨t, t', ht, ht', hh, hx⟩
  · intro H
    rw [Metric.tendsto_nhdsWithin_nhds]
    intro ε hε
    obtain ⟨δ, hδ, hH⟩ := H (ε / 2) (by positivity)
    refine ⟨min δ 1, by positivity, fun h hpos hd => ?_⟩
    have h0 : 0 < h := hpos
    rw [Real.dist_eq, sub_zero, abs_of_pos h0] at hd
    have h1 : h < 1 := lt_of_lt_of_le hd (min_le_right _ _)
    have hLp := levy_pos h0 h1
    obtain ⟨hup, t, t', ht, ht', hh, hlo⟩ := hH h h0 (lt_of_lt_of_le hd (min_le_left _ _))
    have up : A.modulus f h ≤ (1 + ε / 2) * B.levyModulus h :=
      csSup_le (hne h h0.le) (by rintro x ⟨t, t', ht, ht', hh, rfl⟩; exact hup t t' ht ht' hh)
    have lo : (1 - ε / 2) * B.levyModulus h < A.modulus f h :=
      lt_of_lt_of_le hlo (le_csSup (hbdd h) ⟨t, t', ht, ht', hh, rfl⟩)
    have q1 : A.modulus f h / B.levyModulus h ≤ 1 + ε / 2 := (div_le_iff₀ hLp).mpr up
    have q2 : 1 - ε / 2 < A.modulus f h / B.levyModulus h := (lt_div_iff₀ hLp).mpr lo
    rw [Real.dist_eq, abs_lt]
    constructor <;> linarith

/-- An elementary Wiener process (B), read on `ℝ≥0`, is a Mathlib Brownian motion (A). -/
private lemma isBrownianReal_of_isStdWiener {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {W : ℝ → Ω → ℝ} (hW : B.IsStdWiener P W) :
    IsBrownianReal (fun t : ℝ≥0 => W t) P := by
  refine ⟨HasIndepIncrements.isPreBrownianReal_of_hasLaw (fun t => ?_) ?_, ?_⟩
  · have hmap := hW.increment_law 0 t le_rfl t.2
    have hae : (fun ω => W t ω - W 0 ω) =ᵐ[P] (fun ω => W (t : ℝ) ω) := by
      filter_upwards [hW.start_zero] with ω hω
      simp [hω]
    have hm : AEMeasurable (fun ω => W (t : ℝ) ω) P := by
      rcases eq_or_ne t 0 with rfl | ht0
      · refine aemeasurable_const (b := (0 : ℝ)).congr ?_
        filter_upwards [hW.start_zero] with ω hω
        simp [hω]
      · refine AEMeasurable.congr ?_ hae
        by_contra hc
        rw [Measure.map_of_not_aemeasurable_of_ne_zero hc (IsProbabilityMeasure.ne_zero P)] at hmap
        have hv : (Real.toNNReal ((t : ℝ) - 0)) ≠ 0 := by
          simpa using ht0
        have := nullSingletonClass_gaussianReal (μ := 0) (v := Real.toNNReal ((t : ℝ) - 0)) hv
        have h1 := congrArg (fun μ : Measure ℝ => μ {Classical.ofNonempty}) hmap
        simp only [measure_singleton, Measure.dirac_apply_of_mem (mem_singleton _)] at h1
        exact one_ne_zero h1
    refine ⟨hm, ?_⟩
    rw [← Measure.map_congr hae, hmap]
    simp
  · intro n τ hτ
    exact hW.indep_increments n (fun i => (τ i : ℝ)) (fun i j hij => by
      exact_mod_cast hτ hij) (τ 0).2
  · filter_upwards [hW.continuous_paths] with ω hω
    exact hω.comp_continuous NNReal.continuous_coe (fun t => t.2)

/-- A Mathlib Brownian motion (A), read on `ℝ` via `toNNReal`, is an elementary Wiener
process (B). -/
private lemma isStdWiener_of_isBrownianReal {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω}
    {X : ℝ≥0 → Ω → ℝ} (hX : IsBrownianReal X P) :
    B.IsStdWiener P (fun t : ℝ => X t.toNNReal) := by
  refine ⟨?_, fun s t hs hst => ?_, fun n τ hτ _ => ?_, ?_⟩
  · simpa using hX.eval_zero_ae_eq_zero
  · have hl := hX.hasLaw_sub t.toNNReal s.toNNReal
    have hd : nndist (t.toNNReal).1 (s.toNNReal).1 = (t - s).toNNReal := by
      ext
      simp only [NNReal.val_eq_coe]
      rw [coe_nndist, Real.dist_eq, Real.coe_toNNReal _ (hs.trans hst),
        Real.coe_toNNReal _ hs, Real.coe_toNNReal _ (by linarith), abs_of_nonneg (by linarith)]
    have := hl.map_eq
    rw [hd] at this
    exact this
  · exact hX.hasIndepIncrements n (fun i => (τ i).toNNReal)
      (fun i j hij => Real.toNNReal_le_toNNReal (hτ hij))
  · filter_upwards [hX.cont] with ω hω
    exact (hω.comp continuous_real_toNNReal).continuousOn

theorem equiv : A.Statement ↔ B.Statement := by
  constructor
  · -- A → B: apply A to the Wiener process read on `ℝ≥0`, then unpack the limit.
    intro hA Ω _ P _ W hW
    have hX := isBrownianReal_of_isStdWiener hW
    filter_upwards [hA Ω P _ hX, hX.cont] with ω hT hc ε hε
    obtain ⟨δ, hδ, hH⟩ := (tendsto_iff_eps _ hc).mp hT ε hε
    refine ⟨δ, hδ, fun h h0 hd => ?_⟩
    obtain ⟨hup, t, t', ht, ht', hh, hlo⟩ := hH h h0 hd
    refine ⟨fun t t' ht ht' hh => ?_, ⟨t, t', ⟨t.2, ht⟩, ⟨t'.2, ht'⟩, ?_, hlo⟩⟩
    · have := hup ⟨t, ht.1⟩ ⟨t', ht'.1⟩ (by exact_mod_cast ht.2) (by exact_mod_cast ht'.2)
        (by rw [abs_sub_comm]; exact hh)
      exact this
    · rw [abs_sub_comm]; exact hh
  · -- B → A: apply B to the Brownian motion read on `ℝ`, then repack the limit.
    intro hB Ω _ P _ X hX
    filter_upwards [hB Ω P _ (isStdWiener_of_isBrownianReal hX), hX.cont] with ω hE hc
    refine (tendsto_iff_eps _ hc).mpr fun ε hε => ?_
    obtain ⟨δ, hδ, hH⟩ := hE ε hε
    refine ⟨δ, hδ, fun h h0 hd => ?_⟩
    obtain ⟨hup, t, t', ht, ht', hh, hlo⟩ := hH h h0 hd
    refine ⟨fun t t' ht ht' hh => ?_, ⟨t.toNNReal, t'.toNNReal, ?_, ?_, ?_, ?_⟩⟩
    · have := hup t t' ⟨t.2, by exact_mod_cast ht⟩ ⟨t'.2, by exact_mod_cast ht'⟩
        (by rw [abs_sub_comm]; exact hh)
      simpa using this
    · exact Real.toNNReal_le_one.mpr ht.2
    · exact Real.toNNReal_le_one.mpr ht'.2
    · rw [Real.coe_toNNReal _ ht.1, Real.coe_toNNReal _ ht'.1, abs_sub_comm]; exact hh
    · exact hlo

end TuriMath.LevyModulusTheorem
