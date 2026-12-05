import Mathlib

/-!
# Dyadic chaining (deterministic, Euler)

A function continuous on `[0,1]` whose one-step dyadic increments at every level `m > n` are
bounded by `A m` stays within `∑_{m > n} A m` of its value at the level-`n` dyadic floor.
-/

namespace TuriMath.LevyModulusTheorem

open Set Filter
open scoped Topology

/-- Level-`m` dyadic floor of `t`. -/
noncomputable def dfl (t : ℝ) (m : ℕ) : ℝ := (⌊t * 2 ^ m⌋₊ : ℝ) / 2 ^ m

lemma floor_succ_div_two (t : ℝ) (m : ℕ) :
    ⌊t * 2 ^ m⌋₊ = ⌊t * 2 ^ (m + 1)⌋₊ / 2 := by
  rw [← Nat.floor_div_ofNat]
  congr 1
  ring

lemma floor_le_pow {t : ℝ} (ht : t ≤ 1) (m : ℕ) : ⌊t * 2 ^ m⌋₊ ≤ 2 ^ m := by
  apply Nat.floor_le_of_le
  push_cast
  have : (0 : ℝ) < 2 ^ m := by positivity
  nlinarith

lemma dfl_le {t : ℝ} (ht : 0 ≤ t) (m : ℕ) : dfl t m ≤ t := by
  unfold dfl
  rw [div_le_iff₀ (by positivity)]
  exact Nat.floor_le (by positivity)

lemma lt_dfl_add {t : ℝ} (m : ℕ) : t < dfl t m + 1 / 2 ^ m := by
  unfold dfl
  rw [← add_div, lt_div_iff₀ (by positivity)]
  exact Nat.lt_floor_add_one _

lemma dfl_nonneg (t : ℝ) (m : ℕ) : 0 ≤ dfl t m := by unfold dfl; positivity

/-- One chaining step. -/
lemma chain_step (f : ℝ → ℝ) (A : ℕ → ℝ) (hA0 : ∀ m, 0 ≤ A m) {m : ℕ}
    (hstep : ∀ i : ℕ, i + 1 ≤ 2 ^ (m + 1) →
      |f (((i : ℝ) + 1) / 2 ^ (m + 1)) - f ((i : ℝ) / 2 ^ (m + 1))| ≤ A (m + 1))
    {t : ℝ} (ht1 : t ≤ 1) :
    |f (dfl t (m + 1)) - f (dfl t m)| ≤ A (m + 1) := by
  set a := ⌊t * 2 ^ (m + 1)⌋₊ with ha
  have hb : ⌊t * 2 ^ m⌋₊ = a / 2 := floor_succ_div_two t m
  have hdm : dfl t m = ((2 * (a / 2) : ℕ) : ℝ) / 2 ^ (m + 1) := by
    unfold dfl; rw [hb]; push_cast; rw [pow_succ]; field_simp
  have hdm1 : dfl t (m + 1) = (a : ℝ) / 2 ^ (m + 1) := rfl
  rcases Nat.even_or_odd' a with ⟨b, hab | hab⟩
  · have : 2 * (a / 2) = a := by omega
    rw [hdm, hdm1, this, sub_self, abs_zero]; exact hA0 _
  · have h2 : 2 * (a / 2) = 2 * b := by omega
    rw [hdm, hdm1, h2, hab]
    have := hstep (2 * b) (by rw [← hab]; exact floor_le_pow ht1 _)
    push_cast at this ⊢
    exact this

/-- Telescoping over levels `n+1, …, n+p`. -/
lemma chain_finite (f : ℝ → ℝ) (A : ℕ → ℝ) (hA0 : ∀ m, 0 ≤ A m) (n : ℕ)
    (hstep : ∀ m, n < m → ∀ i : ℕ, i + 1 ≤ 2 ^ m →
      |f (((i : ℝ) + 1) / 2 ^ m) - f ((i : ℝ) / 2 ^ m)| ≤ A m)
    {t : ℝ} (ht1 : t ≤ 1) (p : ℕ) :
    |f (dfl t (n + p)) - f (dfl t n)| ≤ ∑ q ∈ Finset.range p, A (n + q + 1) := by
  induction p with
  | zero => simp
  | succ p ih =>
    rw [Finset.sum_range_succ]
    have hs := chain_step f A hA0 (m := n + p) (hstep (n + p + 1) (by omega)) ht1
    calc |f (dfl t (n + (p + 1))) - f (dfl t n)|
        ≤ |f (dfl t (n + p + 1)) - f (dfl t (n + p))| + |f (dfl t (n + p)) - f (dfl t n)| := by
          rw [← add_assoc]; exact abs_sub_le _ _ _
      _ ≤ _ := by linarith

/-- **Dyadic chaining.** -/
theorem chain_floor (f : ℝ → ℝ) (hf : ContinuousOn f (Icc 0 1)) (A : ℕ → ℝ)
    (hA0 : ∀ m, 0 ≤ A m) (hAs : Summable A) (n : ℕ)
    (hstep : ∀ m, n < m → ∀ i : ℕ, i + 1 ≤ 2 ^ m →
      |f (((i : ℝ) + 1) / 2 ^ m) - f ((i : ℝ) / 2 ^ m)| ≤ A m)
    {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) :
    |f t - f (dfl t n)| ≤ ∑' q, A (n + q + 1) := by
  have hsh : Summable (fun q => A (n + q + 1)) := by
    have := (summable_nat_add_iff (n + 1)).mpr hAs
    simpa [add_assoc, add_comm, add_left_comm] using this
  have hbound : ∀ p, |f (dfl t (n + p)) - f (dfl t n)| ≤ ∑' q, A (n + q + 1) := fun p =>
    (chain_finite f A hA0 n hstep ht.2 p).trans
      (hsh.sum_le_tsum _ (fun q _ => hA0 _))
  have hd : Tendsto (fun p => dfl t (n + p)) atTop (𝓝 t) := by
    have hu : Tendsto (fun p : ℕ => t - 1 / 2 ^ (n + p)) atTop (𝓝 t) := by
      have : Tendsto (fun p : ℕ => (1 : ℝ) / 2 ^ (n + p)) atTop (𝓝 0) := by
        have h := tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)
        refine squeeze_zero (fun p => by positivity) (fun p => ?_) h
        · rw [one_div_le_one_div (by positivity) (by positivity)]
          have : (p : ℝ) + 1 ≤ 2 ^ p := by
            have := one_add_mul_le_pow (by norm_num : (-2 : ℝ) ≤ 1) p
            norm_num at this; linarith
          calc ((p : ℝ) + 1) ≤ 2 ^ p := this
            _ ≤ 2 ^ (n + p) := pow_le_pow_right₀ (by norm_num) (by omega)
          -- `p` vs `p + 1`
      simpa using tendsto_const_nhds.sub this
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le hu tendsto_const_nhds (fun p => ?_)
      (fun p => dfl_le ht.1 _)
    have := lt_dfl_add (t := t) (n + p)
    simp only; linarith
  have hmem : ∀ p, dfl t (n + p) ∈ Icc (0 : ℝ) 1 := fun p =>
    ⟨dfl_nonneg _ _, (dfl_le ht.1 _).trans ht.2⟩
  have hfd : Tendsto (fun p => f (dfl t (n + p))) atTop (𝓝 (f t)) :=
    (hf t ht).tendsto.comp (tendsto_nhdsWithin_iff.mpr ⟨hd, Eventually.of_forall hmem⟩)
  have hlim : Tendsto (fun p => |f (dfl t (n + p)) - f (dfl t n)|) atTop
      (𝓝 |f t - f (dfl t n)|) :=
    ((hfd.sub tendsto_const_nhds).abs)
  exact le_of_tendsto' hlim hbound

end TuriMath.LevyModulusTheorem
