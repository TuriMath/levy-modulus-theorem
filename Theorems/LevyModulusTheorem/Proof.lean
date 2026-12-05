import Theorems.LevyModulusTheorem.Equiv
import Theorems.LevyModulusTheorem.UpperDet
import Theorems.LevyModulusTheorem.Lower

/-!
# Lévy's modulus of continuity theorem: proof (Euler)

We prove statement B (elementary Wiener process, ε–δ form) and transfer it to statement A
through the locked equivalence `TuriMath.LevyModulusTheorem.equiv`.

* Upper half (`limsup ≤ 1`): Chernoff + union bound over dyadic pairs + Borel–Cantelli
  (`upper_event`), then dyadic chaining and asymptotics (`upper_det`).
* Lower half (`liminf ≥ 1`): independent increments on the grid `k/m`, Gaussian lower tail,
  Borel–Cantelli (`lower_event`), then comparison of `√(2h log(1/h))` across `h ∈ (1/(m+1), 1/m]`.
-/

namespace TuriMath.LevyModulusTheorem

open MeasureTheory ProbabilityTheory Set Filter
open scoped Topology

local notation "g" => B.levyModulus

/-- Lower half, deterministic part. -/
lemma lower_det (f : ℝ → ℝ) {c e : ℝ} (he0 : 0 < e) (he1 : e ≤ 1)
    (hce : 1 - e / 4 ≤ c) (M : ℕ)
    (hM : ∀ m ≥ M, ∃ k : ℕ, k < m ∧
      c * g (1 / (m : ℝ)) < |f (((k : ℝ) + 1) / m) - f ((k : ℝ) / m)|) :
    ∃ δ > 0, ∀ h, 0 < h → h < δ → ∃ t t' : ℝ, t ∈ Icc (0 : ℝ) 1 ∧ t' ∈ Icc (0 : ℝ) 1 ∧
      |t - t'| ≤ h ∧ (1 - e) * g h < |f t' - f t| := by
  set M' := max M ⌈2 / e⌉₊ with hM'
  refine ⟨1 / ((M' : ℝ) + 1), by positivity, fun h h0 hδ => ?_⟩
  have hinv : (M' : ℝ) + 1 < 1 / h := by
    rw [lt_div_iff₀ h0]; rw [lt_div_iff₀ (by positivity)] at hδ; linarith
  set m := ⌊1 / h⌋₊ with hm
  have hm_le : (m : ℝ) ≤ 1 / h := Nat.floor_le (by positivity)
  have hm_lt : 1 / h < (m : ℝ) + 1 := Nat.lt_floor_add_one _
  have hMm : M' < m := by
    have : ((M' + 1 : ℕ) : ℝ) ≤ 1 / h := by push_cast; linarith
    have := Nat.le_floor this
    omega
  have hm1 : 1 ≤ m := by omega
  have hmr : (1 : ℝ) ≤ m := by exact_mod_cast hm1
  obtain ⟨k, hk, hkb⟩ := hM (m + 1) (by have := le_max_left M ⌈2 / e⌉₊; omega)
  have hm1c : ((m + 1 : ℕ) : ℝ) = (m : ℝ) + 1 := by push_cast; ring
  rw [hm1c] at hkb
  have hmp : (0 : ℝ) < (m : ℝ) + 1 := by positivity
  have hkr : (k : ℝ) + 1 ≤ (m : ℝ) + 1 := by exact_mod_cast hk
  refine ⟨(k : ℝ) / ((m : ℝ) + 1), ((k : ℝ) + 1) / ((m : ℝ) + 1),
    ⟨by positivity, by rw [div_le_one hmp]; linarith⟩,
    ⟨by positivity, by rw [div_le_one hmp]; linarith⟩, ?_, ?_⟩
  · rw [← sub_div, abs_div, abs_of_pos hmp]
    simp only [sub_add_cancel_left, abs_neg, abs_one]
    rw [div_le_iff₀ hmp]
    rw [div_lt_iff₀ h0] at hm_lt
    linarith
  · refine lt_of_le_of_lt ?_ hkb
    -- compare `g h` with `g (1/(m+1))`
    have hh1 : h ≤ 1 / m := by
      rw [le_div_iff₀ (by positivity)]; rw [le_div_iff₀ h0] at hm_le; linarith
    have hhm : h < 1 := lt_of_le_of_lt hh1 (by
      rw [div_lt_one (by positivity)]
      have : (2 : ℝ) ≤ m := by
        have h2 : ⌈2 / e⌉₊ < m := lt_of_le_of_lt (le_max_right _ _) hMm
        have h3 : 2 / e ≤ (⌈2 / e⌉₊ : ℝ) := Nat.le_ceil _
        have h4 : (2 : ℝ) ≤ 2 / e := by rw [le_div_iff₀ he0]; linarith
        have h5 : (⌈2 / e⌉₊ : ℝ) < m := by exact_mod_cast h2
        linarith
      linarith)
    have hu0 : (0 : ℝ) < 1 / ((m : ℝ) + 1) := by positivity
    have hu1 : 1 / ((m : ℝ) + 1) ≤ 1 := by rw [div_le_one hmp]; linarith
    have hL : Real.log (1 / h) ≤ Real.log ((m : ℝ) + 1) :=
      Real.log_le_log (by positivity) hm_lt.le
    have hL0 : 0 ≤ Real.log (1 / h) := Real.log_nonneg (by rw [le_div_iff₀ h0]; linarith)
    have hG : g (1 / ((m : ℝ) + 1)) ^ 2 = 2 / ((m : ℝ) + 1) * Real.log ((m : ℝ) + 1) := by
      rw [levyModulus_sq hu0 hu1, one_div_one_div]; ring
    have hgsq : g h ^ 2 ≤ (1 + 1 / m) * g (1 / ((m : ℝ) + 1)) ^ 2 := by
      rw [levyModulus_sq h0 hhm.le, hG]
      have e1 : 2 * h * Real.log (1 / h) ≤ 2 * (1 / m) * Real.log ((m : ℝ) + 1) := by
        have := Real.log_nonneg (show (1 : ℝ) ≤ (m : ℝ) + 1 by linarith)
        gcongr
      have e2 : 2 * (1 / (m : ℝ)) * Real.log ((m : ℝ) + 1) =
          (1 + 1 / m) * (2 / ((m : ℝ) + 1) * Real.log ((m : ℝ) + 1)) := by
        field_simp
      linarith
    have he' : 1 - e ≥ 0 := by linarith
    have hmbig : 1 / (m : ℝ) ≤ e / 2 := by
      have h2 : ⌈2 / e⌉₊ < m := lt_of_le_of_lt (le_max_right _ _) hMm
      have h3 : 2 / e ≤ (⌈2 / e⌉₊ : ℝ) := Nat.le_ceil _
      have h5 : (⌈2 / e⌉₊ : ℝ) < m := by exact_mod_cast h2
      rw [div_le_iff₀ (by positivity)]
      rw [div_le_iff₀ he0] at h3
      nlinarith
    have hc0 : 0 ≤ c := by linarith
    have hcoef : (1 - e) ^ 2 * (1 + 1 / m) ≤ c ^ 2 := by
      have h1 : (1 - e) ^ 2 ≤ 1 - e := by nlinarith
      have h2 : (1 - e / 4) ^ 2 ≤ c ^ 2 := by
        have : 0 ≤ 1 - e / 4 := by linarith
        exact pow_le_pow_left₀ this hce 2
      have h3 : (1 - e) ^ 2 * (1 / m) ≤ 1 / m := by
        have : 0 ≤ 1 / (m : ℝ) := by positivity
        nlinarith
      nlinarith
    have hsq : ((1 - e) * g h) ^ 2 ≤ (c * g (1 / ((m : ℝ) + 1))) ^ 2 := by
      rw [mul_pow, mul_pow]
      have hG0 : 0 ≤ g (1 / ((m : ℝ) + 1)) ^ 2 := sq_nonneg _
      calc (1 - e) ^ 2 * g h ^ 2 ≤ (1 - e) ^ 2 * ((1 + 1 / m) * g (1 / ((m : ℝ) + 1)) ^ 2) :=
            mul_le_mul_of_nonneg_left hgsq (sq_nonneg _)
        _ = ((1 - e) ^ 2 * (1 + 1 / m)) * g (1 / ((m : ℝ) + 1)) ^ 2 := by ring
        _ ≤ c ^ 2 * g (1 / ((m : ℝ) + 1)) ^ 2 := mul_le_mul_of_nonneg_right hcoef hG0
    have hg1 := levyModulus_nonneg h
    have hg2 := levyModulus_nonneg (1 / ((m : ℝ) + 1))
    exact (pow_le_pow_iff_left₀ (by positivity) (by positivity) two_ne_zero).mp hsq

/-- **Statement B holds.** -/
theorem statementB : B.Statement := by
  intro Ω _ P _ W hW
  have hU : ∀ᵐ ω ∂P, ∀ j : ℕ, ∀ᶠ n : ℕ in atTop, ∀ i k : ℕ, 1 ≤ k → k ≤ n ^ 3 + 1 →
      i + k ≤ 2 ^ n → |W (((i : ℝ) + k) / 2 ^ n) ω - W ((i : ℝ) / 2 ^ n) ω| <
        (1 + 1 / ((j : ℝ) + 3)) * g ((k : ℝ) / 2 ^ n) := by
    rw [ae_all_iff]
    intro j
    apply upper_event hW (by positivity)
    rw [div_le_div_iff₀ (by positivity) (by norm_num)]
    have : (0 : ℝ) ≤ j := Nat.cast_nonneg j
    linarith
  have hL : ∀ᵐ ω ∂P, ∀ j : ℕ, ∀ᶠ m : ℕ in atTop, ∃ k : ℕ, k < m ∧
      (1 - 1 / ((j : ℝ) + 2)) * g (1 / (m : ℝ)) <
        |W (((k : ℝ) + 1) / m) ω - W ((k : ℝ) / m) ω| := by
    rw [ae_all_iff]
    intro j
    apply lower_event hW
    · have : 1 / ((j : ℝ) + 2) ≤ 1 / 2 := by
        rw [one_div_le_one_div (by positivity) (by norm_num)]
        have : (0 : ℝ) ≤ j := Nat.cast_nonneg j
        linarith
      linarith
    · have : 0 < 1 / ((j : ℝ) + 2) := by positivity
      linarith
  filter_upwards [hU, hL, hW.continuous_paths] with ω hUω hLω hcω
  have hf : ContinuousOn (fun t => W t ω) (Icc 0 1) := hcω.mono Icc_subset_Ici_self
  intro ε hε
  set e := min ε 1 with he
  have he0 : 0 < e := lt_min hε one_pos
  have he1 : e ≤ 1 := min_le_right _ _
  have heε : e ≤ ε := min_le_left _ _
  -- upper half
  set θ := e / 4 with hθ
  have hθ0 : 0 < θ := by positivity
  set j₁ := ⌈1 / θ⌉₊ with hj₁
  have hεj : 1 / ((j₁ : ℝ) + 3) ≤ θ := by
    have h1 : 1 / θ ≤ (j₁ : ℝ) := Nat.le_ceil _
    rw [div_le_iff₀ (by positivity)]
    rw [div_le_iff₀ hθ0] at h1
    nlinarith
  obtain ⟨N, hN⟩ := eventually_atTop.mp (hUω j₁)
  obtain ⟨δ₁, hδ₁, hup⟩ := upper_det (fun t => W t ω) hf (ε := 1 / ((j₁ : ℝ) + 3)) (θ := θ)
    (by positivity)
    (by rw [div_le_div_iff₀ (by positivity) (by norm_num)]
        have : (0 : ℝ) ≤ j₁ := Nat.cast_nonneg j₁
        linarith)
    hθ0 hεj (by rw [hθ]; linarith) N (fun n hn => hN n hn)
  -- lower half
  set j₂ := ⌈4 / e⌉₊ with hj₂
  have hcj : 1 - e / 4 ≤ 1 - 1 / ((j₂ : ℝ) + 2) := by
    have h1 : 4 / e ≤ (j₂ : ℝ) := Nat.le_ceil _
    have : 1 / ((j₂ : ℝ) + 2) ≤ e / 4 := by
      rw [div_le_iff₀ (by positivity)]
      rw [div_le_iff₀ he0] at h1
      nlinarith
    linarith
  obtain ⟨M, hM⟩ := eventually_atTop.mp (hLω j₂)
  obtain ⟨δ₂, hδ₂, hlow⟩ := lower_det (fun t => W t ω)
    (c := 1 - 1 / ((j₂ : ℝ) + 2)) he0 he1 hcj M (fun m hm => hM m hm)
  refine ⟨min δ₁ δ₂, lt_min hδ₁ hδ₂, fun h h0 hδ => ⟨?_, ?_⟩⟩
  · intro t t' ht ht' htt
    have := hup h h0 (lt_of_lt_of_le hδ (min_le_left _ _)) t t' ht ht'
      (by rw [abs_sub_comm]; exact htt)
    have hg := levyModulus_nonneg h
    calc |W t' ω - W t ω| ≤ (1 + 4 * θ) * g h := this
      _ ≤ (1 + ε) * g h := by gcongr; rw [hθ]; linarith
  · obtain ⟨t, t', ht, ht', htt, hlt⟩ := hlow h h0 (lt_of_lt_of_le hδ (min_le_right _ _))
    refine ⟨t, t', ht, ht', htt, lt_of_le_of_lt ?_ hlt⟩
    have hg := levyModulus_nonneg h
    gcongr

/-- **Lévy's modulus of continuity theorem** (statement A). -/
theorem main : A.Statement := equiv.mpr statementB

end TuriMath.LevyModulusTheorem
