import Theorems.LevyModulusTheorem.Tail

/-!
# Upper bound, probabilistic part (Euler)

For `ε ∈ (0, 2/5]`, almost surely, for all large `n`, every dyadic increment at level `n`
spanning `k ≤ n³ + 1` steps is below `(1 + ε) · √(2 u log (1/u))`, `u = k / 2ⁿ`.
-/

namespace TuriMath.LevyModulusTheorem

open MeasureTheory ProbabilityTheory Set Filter
open scoped NNReal ENNReal

local notation "g" => B.levyModulus

lemma levyModulus_sq {u : ℝ} (hu0 : 0 < u) (hu1 : u ≤ 1) :
    g u ^ 2 = 2 * u * Real.log (1 / u) := by
  unfold B.levyModulus
  rw [Real.sq_sqrt]
  have : 0 ≤ Real.log (1 / u) := Real.log_nonneg (by rw [le_div_iff₀ hu0]; linarith)
  positivity

lemma levyModulus_nonneg (u : ℝ) : 0 ≤ g u := Real.sqrt_nonneg _

/-- Tail bound for one dyadic increment. -/
lemma pair_bound {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {W : ℝ → Ω → ℝ} (hW : B.IsStdWiener P W) {ε : ℝ} (hε : 0 ≤ ε) (n i k K : ℕ)
    (hk : 1 ≤ k) (hik : i + k ≤ 2 ^ n) (hkK : k ≤ K) :
    P.real {ω | (1 + ε) * g ((k : ℝ) / 2 ^ n) ≤
        |W (((i : ℝ) + k) / 2 ^ n) ω - W ((i : ℝ) / 2 ^ n) ω|} ≤
      2 * Real.exp (-(1 + ε) ^ 2 * (n * Real.log 2 - Real.log K)) := by
  set u : ℝ := (k : ℝ) / 2 ^ n with hu
  have h2n : (0 : ℝ) < 2 ^ n := by positivity
  have hk' : (1 : ℝ) ≤ k := by exact_mod_cast hk
  have hu0 : 0 < u := by rw [hu]; positivity
  have hu1 : u ≤ 1 := by
    rw [hu, div_le_one h2n]
    have : ((i + k : ℕ) : ℝ) ≤ ((2 ^ n : ℕ) : ℝ) := by exact_mod_cast hik
    push_cast at this; linarith [(Nat.cast_nonneg i : (0 : ℝ) ≤ i)]
  have hst : (i : ℝ) / 2 ^ n < ((i : ℝ) + k) / 2 ^ n := by
    apply div_lt_div_of_pos_right _ h2n; linarith
  have hlaw := hasLaw_incr hW (by positivity) hst
  have hdiff : ((i : ℝ) + k) / 2 ^ n - (i : ℝ) / 2 ^ n = u := by rw [hu]; ring
  rw [hdiff] at hlaw
  have hv : u.toNNReal ≠ 0 := by simpa using hu0
  have hvu : ((u.toNNReal : ℝ≥0) : ℝ) = u := Real.coe_toNNReal _ hu0.le
  have hch := gaussian_abs_tail_le hv hlaw (a := (1 + ε) * g u)
    (mul_nonneg (by linarith) (levyModulus_nonneg u))
  refine hch.trans ?_
  rw [hvu]
  gcongr 2 * Real.exp ?_
  have hsq : ((1 + ε) * g u) ^ 2 = (1 + ε) ^ 2 * (2 * u * Real.log (1 / u)) := by
    rw [mul_pow, levyModulus_sq hu0 hu1]
  rw [hsq]
  have hlog : (n : ℝ) * Real.log 2 - Real.log K ≤ Real.log (1 / u) := by
    rw [hu, one_div_div, Real.log_div (by positivity) (by positivity), Real.log_pow]
    have : Real.log k ≤ Real.log K :=
      Real.log_le_log (by positivity) (by exact_mod_cast hkK)
    linarith
  have h1 : -((1 + ε) ^ 2 * (2 * u * Real.log (1 / u))) / (2 * u) =
      -(1 + ε) ^ 2 * Real.log (1 / u) := by
    field_simp
  rw [h1]
  have : 0 ≤ (1 + ε) ^ 2 := sq_nonneg _
  nlinarith


/-- The failure event at level `n`. -/
def upperBad {Ω : Type} (W : ℝ → Ω → ℝ) (ε : ℝ) (n : ℕ) : Set Ω :=
  {ω | ∃ i k : ℕ, 1 ≤ k ∧ k ≤ n ^ 3 + 1 ∧ i + k ≤ 2 ^ n ∧ (1 + ε) * g ((k : ℝ) / 2 ^ n) ≤
        |W (((i : ℝ) + k) / 2 ^ n) ω - W ((i : ℝ) / 2 ^ n) ω|}

lemma exp_level_le {ε : ℝ} (hε : 0 ≤ ε) (hε2 : ε ≤ 2 / 5) (n : ℕ) :
    ((2 : ℝ) ^ n + 1) * ((n ^ 3 + 1 : ℕ) : ℝ) * (2 * Real.exp (-(1 + ε) ^ 2 *
        (n * Real.log 2 - Real.log ((n ^ 3 + 1 : ℕ) : ℝ)))) ≤
      4 * ((n : ℝ) ^ 3 + 1) ^ 3 * Real.exp (-((1 + ε) ^ 2 - 1) * Real.log 2) ^ n := by
  set c := (1 + ε) ^ 2 with hc
  set K : ℝ := ((n ^ 3 + 1 : ℕ) : ℝ) with hK
  have hK1 : 1 ≤ K := by rw [hK]; exact_mod_cast Nat.le_add_left 1 (n ^ 3)
  have hKe : K = (n : ℝ) ^ 3 + 1 := by rw [hK]; push_cast; ring
  have hlogK : 0 ≤ Real.log K := Real.log_nonneg hK1
  have hc2 : c ≤ 2 := by rw [hc]; nlinarith
  have hc1 : 1 ≤ c := by rw [hc]; nlinarith
  have hexp : Real.exp (-c * (n * Real.log 2 - Real.log K)) ≤
      Real.exp (-Real.log 2) ^ n * Real.exp (-(c - 1) * Real.log 2) ^ n * K ^ 2 := by
    have hK2 : Real.exp (2 * Real.log K) = K ^ 2 := by
      rw [show (2 : ℝ) * Real.log K = ((2 : ℕ) : ℝ) * Real.log K by norm_num, Real.exp_nat_mul,
        Real.exp_log (by linarith)]
    rw [← hK2, ← Real.exp_nat_mul, ← Real.exp_nat_mul, ← Real.exp_add, ← Real.exp_add]
    apply Real.exp_le_exp.mpr
    nlinarith
  have h2 : Real.exp (-Real.log 2) ^ n = ((2 : ℝ) ^ n)⁻¹ := by
    rw [Real.exp_neg, Real.exp_log (by norm_num), inv_pow]
  rw [h2] at hexp
  have h2n : (0 : ℝ) < 2 ^ n := by positivity
  have hfrac : ((2 : ℝ) ^ n + 1) * ((2 : ℝ) ^ n)⁻¹ ≤ 2 := by
    rw [← div_eq_mul_inv, div_le_iff₀ h2n]
    have : (1 : ℝ) ≤ 2 ^ n := one_le_pow₀ (by norm_num)
    linarith
  have hρ : 0 ≤ Real.exp (-(c - 1) * Real.log 2) ^ n := by positivity
  rw [← hKe]
  calc ((2 : ℝ) ^ n + 1) * K * (2 * Real.exp (-c * (n * Real.log 2 - Real.log K)))
      ≤ ((2 : ℝ) ^ n + 1) * K * (2 * (((2 : ℝ) ^ n)⁻¹ *
          Real.exp (-(c - 1) * Real.log 2) ^ n * K ^ 2)) := by gcongr
    _ = 2 * (((2 : ℝ) ^ n + 1) * ((2 : ℝ) ^ n)⁻¹) * K ^ 3 *
          Real.exp (-(c - 1) * Real.log 2) ^ n := by ring
    _ ≤ 2 * 2 * K ^ 3 * Real.exp (-(c - 1) * Real.log 2) ^ n := by gcongr
    _ = 4 * K ^ 3 * Real.exp (-(c - 1) * Real.log 2) ^ n := by ring

lemma upperBad_measure_le {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {W : ℝ → Ω → ℝ} (hW : B.IsStdWiener P W) {ε : ℝ} (hε : 0 ≤ ε)
    (hε2 : ε ≤ 2 / 5) (n : ℕ) :
    P (upperBad W ε n) ≤ ENNReal.ofReal
      (4 * ((n : ℝ) ^ 3 + 1) ^ 3 * Real.exp (-((1 + ε) ^ 2 - 1) * Real.log 2) ^ n) := by
  set K := n ^ 3 + 1
  set e := 2 * Real.exp (-(1 + ε) ^ 2 * (n * Real.log 2 - Real.log (K : ℝ)))
  let E : ℕ → ℕ → Set Ω := fun i k => {ω | i + k ≤ 2 ^ n ∧ (1 + ε) * g ((k : ℝ) / 2 ^ n) ≤
        |W (((i : ℝ) + k) / 2 ^ n) ω - W ((i : ℝ) / 2 ^ n) ω|}
  have hsub : upperBad W ε n ⊆ ⋃ i ∈ Finset.range (2 ^ n + 1), ⋃ k ∈ Finset.Icc 1 K, E i k := by
    rintro ω ⟨i, k, hk1, hkK, hik, hω⟩
    simp only [mem_iUnion, Finset.mem_range, Finset.mem_Icc]
    exact ⟨i, by omega, k, ⟨hk1, hkK⟩, hik, hω⟩
  have hE : ∀ i k, k ∈ Finset.Icc 1 K → P (E i k) ≤ ENNReal.ofReal e := by
    intro i k hk
    rw [Finset.mem_Icc] at hk
    by_cases hik : i + k ≤ 2 ^ n
    · have h' : P.real (E i k) ≤ e :=
        le_trans (measureReal_mono (fun ω hω => hω.2)) (pair_bound hW hε n i k K hk.1 hik hk.2)
      calc P (E i k) = ENNReal.ofReal (P.real (E i k)) :=
            (ofReal_measureReal (measure_ne_top P _)).symm
        _ ≤ ENNReal.ofReal e := ENNReal.ofReal_le_ofReal h'
    · have : E i k = ∅ := by
        ext ω; simp only [E, mem_setOf_eq, mem_empty_iff_false, iff_false, not_and]
        intro h; exact absurd h hik
      simp [this]
  calc P (upperBad W ε n) ≤ P (⋃ i ∈ Finset.range (2 ^ n + 1), ⋃ k ∈ Finset.Icc 1 K, E i k) :=
        measure_mono hsub
    _ ≤ ∑ i ∈ Finset.range (2 ^ n + 1), P (⋃ k ∈ Finset.Icc 1 K, E i k) :=
        measure_biUnion_finset_le _ _
    _ ≤ ∑ i ∈ Finset.range (2 ^ n + 1), ∑ k ∈ Finset.Icc 1 K, P (E i k) :=
        Finset.sum_le_sum fun i _ => measure_biUnion_finset_le _ _
    _ ≤ ∑ i ∈ Finset.range (2 ^ n + 1), ∑ k ∈ Finset.Icc 1 K, ENNReal.ofReal e :=
        Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun k hk => hE i k hk
    _ = ENNReal.ofReal (∑ i ∈ Finset.range (2 ^ n + 1), ∑ k ∈ Finset.Icc 1 K, e) := by
        rw [ENNReal.ofReal_sum_of_nonneg (fun i _ => Finset.sum_nonneg fun k _ => by positivity)]
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [ENNReal.ofReal_sum_of_nonneg (fun k _ => by positivity)]
    _ = ENNReal.ofReal (((2 : ℝ) ^ n + 1) * (K : ℝ) * e) := by
        congr 1
        simp only [Finset.sum_const, Finset.card_range, Nat.card_Icc, nsmul_eq_mul]
        push_cast
        ring
    _ ≤ _ := ENNReal.ofReal_le_ofReal (exp_level_le hε hε2 n)

lemma summable_level {ρ : ℝ} (hρ0 : 0 ≤ ρ) (hρ : ρ < 1) :
    Summable (fun n : ℕ => 4 * ((n : ℝ) ^ 3 + 1) ^ 3 * ρ ^ n) := by
  have hn : ‖ρ‖ < 1 := by rwa [Real.norm_of_nonneg hρ0]
  have h9 := summable_pow_mul_geometric_of_norm_lt_one 9 hn
  have h6 := summable_pow_mul_geometric_of_norm_lt_one 6 hn
  have h3 := summable_pow_mul_geometric_of_norm_lt_one 3 hn
  have h0 := summable_geometric_of_lt_one hρ0 hρ
  have := (((h9.add (h6.mul_left 3)).add (h3.mul_left 3)).add h0).mul_left 4
  convert this using 2 with n
  ring

/-- **Upper bound, probabilistic part.** -/
theorem upper_event {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {W : ℝ → Ω → ℝ} (hW : B.IsStdWiener P W) {ε : ℝ} (hε : 0 < ε) (hε2 : ε ≤ 2 / 5) :
    ∀ᵐ ω ∂P, ∀ᶠ n : ℕ in atTop, ∀ i k : ℕ, 1 ≤ k → k ≤ n ^ 3 + 1 → i + k ≤ 2 ^ n →
      |W (((i : ℝ) + k) / 2 ^ n) ω - W ((i : ℝ) / 2 ^ n) ω| < (1 + ε) * g ((k : ℝ) / 2 ^ n) := by
  set ρ := Real.exp (-((1 + ε) ^ 2 - 1) * Real.log 2)
  have hρ0 : 0 ≤ ρ := (Real.exp_pos _).le
  have hρ1 : ρ < 1 := by
    apply Real.exp_lt_one_iff.mpr
    have : 0 < (1 + ε) ^ 2 - 1 := by nlinarith
    have := Real.log_pos (by norm_num : (1 : ℝ) < 2)
    nlinarith
  have hsum := summable_level hρ0 hρ1
  have htsum : ∑' n, P (upperBad W ε n) ≠ ∞ := by
    refine ne_top_of_le_ne_top ?_ (tsum_le_tsum (fun n => upperBad_measure_le hW hε.le hε2 n))
    rw [← ENNReal.ofReal_tsum_of_nonneg (fun n => by positivity) hsum]
    exact ENNReal.ofReal_ne_top
  filter_upwards [ae_eventually_notMem htsum] with ω hω
  filter_upwards [hω] with n hn i k hk1 hkK hik
  by_contra hc
  exact hn ⟨i, k, hk1, hkK, hik, not_lt.mp hc⟩

end TuriMath.LevyModulusTheorem
