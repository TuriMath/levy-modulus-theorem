import Theorems.LevyModulusTheorem.Upper
import Theorems.LevyModulusTheorem.Chain

/-!
# Upper bound, deterministic part (Euler)

From dyadic increment bounds at all large levels, deduce the ε–δ upper bound for all pairs.
-/

namespace TuriMath.LevyModulusTheorem

open Set Filter
open scoped Topology

local notation "g" => B.levyModulus

/-- Comparison of the modulus at a slightly larger scale `u ≤ H ≈ h`. -/
lemma g_compare {u h H θ : ℝ} (hu0 : 0 < u) (huH : u ≤ H) (hH1 : H ≤ 1) (h0 : 0 < h)
    (hhH : h ≤ H) (hH : H ≤ h * (1 + θ)) (hθ : 0 ≤ θ) (hlog : 1 ≤ θ * Real.log (1 / h)) :
    g u ≤ (1 + θ) * g h := by
  have hh1 : h ≤ 1 := hhH.trans hH1
  have hH0 : 0 < H := lt_of_lt_of_le h0 hhH
  have hLh : 0 ≤ Real.log (1 / h) := Real.log_nonneg (by rw [le_div_iff₀ h0]; linarith)
  have hLH : 0 ≤ Real.log (1 / H) := Real.log_nonneg (by rw [le_div_iff₀ hH0]; linarith)
  have hLHh : Real.log (1 / H) ≤ Real.log (1 / h) :=
    Real.log_le_log (by positivity) (one_div_le_one_div_of_le h0 hhH)
  have hsplit : Real.log (1 / u) = Real.log (1 / H) + Real.log (H / u) := by
    rw [← Real.log_mul (by positivity) (by positivity)]; congr 1; field_simp
  have hHu := Real.log_le_sub_one_of_pos (show 0 < H / u by positivity)
  have e1 : u * Real.log (H / u) ≤ H - u := by
    have h1 := mul_le_mul_of_nonneg_left hHu hu0.le
    have h2 : u * (H / u - 1) = H - u := by field_simp
    linarith
  have e2 : u * Real.log (1 / H) ≤ H * Real.log (1 / h) :=
    mul_le_mul huH hLHh hLH hH0.le
  have key : u * Real.log (1 / u) ≤ H * Real.log (1 / h) + H := by
    rw [hsplit, mul_add]; linarith
  have hsq : g u ^ 2 ≤ ((1 + θ) * g h) ^ 2 := by
    rw [mul_pow, levyModulus_sq hu0 (huH.trans hH1), levyModulus_sq h0 hh1]
    have h3 : H * (Real.log (1 / h) + 1) ≤ h * (1 + θ) * ((1 + θ) * Real.log (1 / h)) :=
      mul_le_mul hH (by linarith) (by positivity) (by positivity)
    nlinarith
  have hg0 := levyModulus_nonneg h
  exact (pow_le_pow_iff_left₀ (levyModulus_nonneg _) (by positivity) two_ne_zero).mp hsq

/-- `r = √(1/2)`. -/
noncomputable def rr : ℝ := Real.sqrt (1 / 2)

lemma rr_pos : 0 < rr := Real.sqrt_pos.mpr (by norm_num)

lemma rr_lt_one : rr < 1 := by
  unfold rr; rw [Real.sqrt_lt' one_pos]; norm_num

lemma rr_sq : rr ^ 2 = 1 / 2 := Real.sq_sqrt (by norm_num)

lemma rr_pow_two_mul (n : ℕ) : rr ^ (2 * n) = 1 / 2 ^ n := by
  rw [pow_mul, rr_sq, one_div_pow]

/-- Summable majorant for one-step increments. -/
noncomputable def Aseq (m : ℕ) : ℝ := 3 * m * rr ^ m

lemma Aseq_nonneg (m : ℕ) : 0 ≤ Aseq m := by
  unfold Aseq; have := rr_pos; positivity

lemma summable_q_rr : Summable (fun q : ℕ => ((q : ℝ) + 1) * rr ^ q) := by
  have hn : ‖rr‖ < 1 := by rw [Real.norm_of_nonneg rr_pos.le]; exact rr_lt_one
  have h1 := summable_pow_mul_geometric_of_norm_lt_one 1 hn
  have h0 := summable_geometric_of_lt_one rr_pos.le rr_lt_one
  convert h1.add h0 using 1
  ext q; simp; ring

lemma Aseq_summable : Summable Aseq := by
  have hn : ‖rr‖ < 1 := by rw [Real.norm_of_nonneg rr_pos.le]; exact rr_lt_one
  have h1 := (summable_pow_mul_geometric_of_norm_lt_one 1 hn).mul_left 3
  convert h1 using 1
  ext m; simp [Aseq]; ring

/-- Constant in the tail bound. -/
noncomputable def Ctail : ℝ := 3 * ∑' q : ℕ, ((q : ℝ) + 1) * rr ^ q

lemma Ctail_nonneg : 0 ≤ Ctail := by
  unfold Ctail
  have := rr_pos
  have : 0 ≤ ∑' q : ℕ, ((q : ℝ) + 1) * rr ^ q := tsum_nonneg fun q => by positivity
  linarith

lemma tail_le (n : ℕ) : ∑' q, Aseq (n + q + 1) ≤ Ctail * ((n : ℝ) + 1) * rr ^ n := by
  have hr := rr_pos
  have hsh : Summable (fun q => Aseq (n + q + 1)) := by
    have := (summable_nat_add_iff (n + 1)).mpr Aseq_summable
    simpa [add_assoc, add_comm, add_left_comm] using this
  have hterm : ∀ q : ℕ, Aseq (n + q + 1) ≤ (3 * ((n : ℝ) + 1) * rr ^ n) * (((q : ℝ) + 1) * rr ^ q) := by
    intro q
    unfold Aseq
    have hp : rr ^ (n + q + 1) ≤ rr ^ n * rr ^ q := by
      rw [pow_succ, pow_add]
      have : rr ^ n * rr ^ q * rr ≤ rr ^ n * rr ^ q * 1 :=
        mul_le_mul_of_nonneg_left rr_lt_one.le (by positivity)
      linarith
    have hc : ((n + q + 1 : ℕ) : ℝ) ≤ ((n : ℝ) + 1) * ((q : ℝ) + 1) := by
      push_cast; nlinarith [(Nat.cast_nonneg n : (0 : ℝ) ≤ n), (Nat.cast_nonneg q : (0 : ℝ) ≤ q)]
    calc 3 * ((n + q + 1 : ℕ) : ℝ) * rr ^ (n + q + 1)
        ≤ 3 * (((n : ℝ) + 1) * ((q : ℝ) + 1)) * (rr ^ n * rr ^ q) := by gcongr
      _ = _ := by ring
  calc ∑' q, Aseq (n + q + 1) ≤ ∑' q : ℕ, (3 * ((n : ℝ) + 1) * rr ^ n) * (((q : ℝ) + 1) * rr ^ q) :=
        hsh.tsum_le_tsum hterm (summable_q_rr.mul_left _)
    _ = Ctail * ((n : ℝ) + 1) * rr ^ n := by
        rw [tsum_mul_left, Ctail]; ring

/-- One-step increments are dominated by `Aseq`. -/
lemma step_le_Aseq {ε : ℝ} (hε : 0 ≤ ε) (hε2 : ε ≤ 2 / 5) {m : ℕ} (hm : 1 ≤ m) :
    (1 + ε) * g ((1 : ℝ) / 2 ^ m) ≤ Aseq m := by
  have h2m : (0 : ℝ) < 2 ^ m := by positivity
  have hu0 : (0 : ℝ) < 1 / 2 ^ m := by positivity
  have hu1 : (1 : ℝ) / 2 ^ m ≤ 1 := by
    rw [div_le_one h2m]; exact one_le_pow₀ (by norm_num)
  have hm' : (1 : ℝ) ≤ m := by exact_mod_cast hm
  have hsq : ((1 + ε) * g ((1 : ℝ) / 2 ^ m)) ^ 2 ≤ Aseq m ^ 2 := by
    rw [mul_pow, levyModulus_sq hu0 hu1, one_div_one_div, Real.log_pow]
    unfold Aseq
    rw [mul_pow, pow_right_comm, rr_sq]
    have hl : Real.log 2 ≤ 1 := by
      have := Real.log_two_lt_d9; linarith
    have hl0 : 0 ≤ Real.log 2 := Real.log_nonneg (by norm_num)
    have hc : (1 + ε) ^ 2 ≤ 2 := by nlinarith
    rw [one_div_pow, div_eq_mul_inv]
    have hinv : 0 < ((2 : ℝ) ^ m)⁻¹ := by positivity
    have : (1 + ε) ^ 2 * (2 * ((2 : ℝ) ^ m)⁻¹ * (m * Real.log 2)) ≤
        2 * (2 * ((2 : ℝ) ^ m)⁻¹ * (m * 1)) := by
      gcongr
    calc (1 + ε) ^ 2 * (2 * (1 / 2 ^ m) * (m * Real.log 2))
        = (1 + ε) ^ 2 * (2 * ((2 : ℝ) ^ m)⁻¹ * (m * Real.log 2)) := by rw [one_div]
      _ ≤ 2 * (2 * ((2 : ℝ) ^ m)⁻¹ * (m * 1)) := this
      _ ≤ (3 * (m : ℝ)) ^ 2 * ((2 : ℝ) ^ m)⁻¹ := by
          have h4 : 4 * (m : ℝ) ≤ 9 * (m : ℝ) ^ 2 := by nlinarith
          nlinarith [mul_le_mul_of_nonneg_right h4 hinv.le]
      _ = (3 * (m : ℝ)) ^ 2 * (1 * ((2 : ℝ) ^ m)⁻¹) := by ring
  have hA := Aseq_nonneg m
  exact (pow_le_pow_iff_left₀ (mul_nonneg (by linarith) (levyModulus_nonneg _)) hA
    two_ne_zero).mp hsq


/-- Pair bound for `s ≤ t` once the level `n` is fixed. -/
lemma pair_main (f : ℝ → ℝ) (hf : ContinuousOn f (Icc 0 1)) {ε θ h : ℝ} (n : ℕ)
    (hn1 : 1 ≤ n)
    (hstep : ∀ m, n < m → ∀ i : ℕ, i + 1 ≤ 2 ^ m →
      |f (((i : ℝ) + 1) / 2 ^ m) - f ((i : ℝ) / 2 ^ m)| ≤ Aseq m)
    (hlev : ∀ i k : ℕ, 1 ≤ k → k ≤ n ^ 3 + 1 → i + k ≤ 2 ^ n →
      |f (((i : ℝ) + k) / 2 ^ n) - f ((i : ℝ) / 2 ^ n)| < (1 + ε) * g ((k : ℝ) / 2 ^ n))
    (hε : 0 ≤ ε) (hθ : 0 ≤ θ) (h0 : 0 < h) (h14 : h ≤ 1 / 4)
    (hhn : h ≤ (n : ℝ) ^ 3 / 2 ^ n) (hsmall : 1 / 2 ^ n ≤ θ * h)
    (hlog : 1 ≤ θ * Real.log (1 / h))
    {s t : ℝ} (hs : s ∈ Icc (0 : ℝ) 1) (ht : t ∈ Icc (0 : ℝ) 1) (hst : s ≤ t) (hth : t - s ≤ h) :
    |f t - f s| ≤ 2 * (Ctail * ((n : ℝ) + 1) * rr ^ n) + (1 + ε) * ((1 + θ) * g h) := by
  have h2n : (0 : ℝ) < 2 ^ n := by positivity
  have cT := chain_floor f hf Aseq Aseq_nonneg Aseq_summable n hstep ht
  have cS := chain_floor f hf Aseq Aseq_nonneg Aseq_summable n hstep hs
  have hT := tail_le n
  set i := ⌊s * 2 ^ n⌋₊ with hi
  set j := ⌊t * 2 ^ n⌋₊ with hj
  have hij : i ≤ j := Nat.floor_mono (by gcongr)
  have hjle : j ≤ 2 ^ n := floor_le_pow ht.2 n
  have hgh : 0 ≤ g h := levyModulus_nonneg h
  have hmid : |f (dfl t n) - f (dfl s n)| ≤ (1 + ε) * ((1 + θ) * g h) := by
    rcases Nat.eq_or_lt_of_le hij with hij' | hij'
    · have : dfl t n = dfl s n := by unfold dfl; rw [← hi, ← hj, hij']
      rw [this, sub_self, abs_zero]; positivity
    · set k := j - i with hk
      have hk1 : 1 ≤ k := by omega
      have hikj : i + k = j := by omega
      have hjr : (j : ℝ) ≤ t * 2 ^ n := Nat.floor_le (by have := ht.1; positivity)
      have hir : s * 2 ^ n < (i : ℝ) + 1 := Nat.lt_floor_add_one _
      have hkr : (k : ℝ) = (j : ℝ) - i := by rw [hk]; push_cast [hij]; ring
      have hk_lt : (k : ℝ) < h * 2 ^ n + 1 := by
        rw [hkr]; nlinarith
      have hkK : k ≤ n ^ 3 + 1 := by
        have : h * 2 ^ n ≤ (n : ℝ) ^ 3 := by rwa [le_div_iff₀ h2n] at hhn
        have : (k : ℝ) < ((n ^ 3 + 1 : ℕ) : ℝ) := by push_cast; linarith
        exact_mod_cast this.le
      have hb := hlev i k hk1 hkK (by omega)
      have hdt : dfl t n = ((i : ℝ) + k) / 2 ^ n := by
        unfold dfl; rw [← hj, ← hikj]; push_cast; ring
      have hds : dfl s n = (i : ℝ) / 2 ^ n := rfl
      rw [hdt, hds]
      refine hb.le.trans ?_
      gcongr
      apply g_compare (H := h + 1 / 2 ^ n) (by positivity)
      · rw [div_le_iff₀ h2n, add_mul, one_div_mul_cancel h2n.ne']; linarith
      · have : (1 : ℝ) / 2 ^ n ≤ 1 / 2 := by
          rw [one_div_le_one_div h2n (by norm_num)]
          calc (2 : ℝ) = 2 ^ 1 := by norm_num
            _ ≤ 2 ^ n := pow_le_pow_right₀ (by norm_num) hn1
        linarith
      · exact h0
      · have : (0 : ℝ) < 1 / 2 ^ n := by positivity
        linarith
      · linarith
      · exact hθ
      · exact hlog
  have htri : |f t - f s| ≤ |f t - f (dfl t n)| + |f (dfl t n) - f (dfl s n)| +
      |f s - f (dfl s n)| := by
    have := abs_sub_le (f t) (f (dfl t n)) (f s)
    have h2 := abs_sub_le (f (dfl t n)) (f (dfl s n)) (f s)
    rw [abs_sub_comm (f (dfl s n)) (f s)] at h2
    linarith
  linarith

/-- **Upper bound, deterministic part.** -/
theorem upper_det (f : ℝ → ℝ) (hf : ContinuousOn f (Icc 0 1)) {ε θ : ℝ} (hε : 0 ≤ ε)
    (hε2 : ε ≤ 2 / 5) (hθ : 0 < θ) (hεθ : ε ≤ θ) (hθ1 : θ ≤ 1) (N : ℕ)
    (hN : ∀ n ≥ N, ∀ i k : ℕ, 1 ≤ k → k ≤ n ^ 3 + 1 → i + k ≤ 2 ^ n →
      |f (((i : ℝ) + k) / 2 ^ n) - f ((i : ℝ) / 2 ^ n)| < (1 + ε) * g ((k : ℝ) / 2 ^ n)) :
    ∃ δ > 0, ∀ h, 0 < h → h < δ → ∀ s t, s ∈ Icc (0 : ℝ) 1 → t ∈ Icc (0 : ℝ) 1 →
      |t - s| ≤ h → |f t - f s| ≤ (1 + 4 * θ) * g h := by
  set N' := max N 1 with hN'
  set C := Ctail
  have hC := Ctail_nonneg
  set n₀ := N' + ⌈4 * C ^ 2 / θ ^ 2 + 2 / θ⌉₊ with hn₀
  set a : ℕ → ℝ := fun n => (n : ℝ) ^ 3 / 2 ^ n with ha
  have ha_pos : ∀ n, 1 ≤ n → 0 < a n := fun n hn => by
    have : (1 : ℝ) ≤ n := by exact_mod_cast hn
    simp only [ha]; positivity
  have hn₀1 : 1 ≤ n₀ := le_trans (le_max_right _ _) (Nat.le_add_right _ _)
  refine ⟨min (a n₀) (min (1 / 4) (Real.exp (-(1 / θ)))),
    lt_min (ha_pos n₀ hn₀1) (lt_min (by norm_num) (Real.exp_pos _)), ?_⟩
  intro h h0 hδ
  have hδa : h < a n₀ := lt_of_lt_of_le hδ (min_le_left _ _)
  have h14 : h ≤ 1 / 4 := (lt_of_lt_of_le hδ ((min_le_right _ _).trans (min_le_left _ _))).le
  have hexp : h < Real.exp (-(1 / θ)) :=
    lt_of_lt_of_le hδ ((min_le_right _ _).trans (min_le_right _ _))
  have hlog : 1 ≤ θ * Real.log (1 / h) := by
    have : -(1 / θ) > Real.log h := by
      rw [← Real.log_exp (-(1 / θ))]; exact Real.log_lt_log h0 hexp
    rw [one_div, Real.log_inv]
    have : 1 / θ < -Real.log h := by linarith
    rw [div_lt_iff₀ hθ] at this
    linarith
  -- choose the level `n`
  have hlim : Tendsto a atTop (𝓝 0) := by
    simpa [ha] using tendsto_pow_const_div_const_pow_of_one_lt 3 (by norm_num : (1 : ℝ) < 2)
  obtain ⟨M, hM⟩ := eventually_atTop.mp ((tendsto_order.1 hlim).2 h h0)
  have hex : ∃ p, a (n₀ + p + 1) < h := ⟨M, hM _ (by omega)⟩
  classical
  set p := Nat.find hex with hp
  have hp1 : a (n₀ + p + 1) < h := Nat.find_spec hex
  have hp2 : h ≤ a (n₀ + p) := by
    rcases Nat.eq_zero_or_pos p with hp0 | hp0
    · rw [hp0, add_zero]; exact hδa.le
    · have := Nat.find_min hex (show p - 1 < p by omega)
      rw [not_lt] at this
      have he : n₀ + (p - 1) + 1 = n₀ + p := by omega
      rwa [he] at this
  set n := n₀ + p with hn
  have hnN : N ≤ n := by omega
  have hn1 : 1 ≤ n := by omega
  have hnbig : 4 * C ^ 2 / θ ^ 2 + 2 / θ ≤ (n : ℝ) + 1 := by
    have := Nat.le_ceil (4 * C ^ 2 / θ ^ 2 + 2 / θ)
    have h' : (⌈4 * C ^ 2 / θ ^ 2 + 2 / θ⌉₊ : ℝ) ≤ n := by
      exact_mod_cast (show ⌈4 * C ^ 2 / θ ^ 2 + 2 / θ⌉₊ ≤ n by omega)
    linarith
  have hθ2 : 0 ≤ 4 * C ^ 2 / θ ^ 2 := by positivity
  have hn2 : 2 ≤ θ * ((n : ℝ) + 1) := by
    have : 2 / θ ≤ (n : ℝ) + 1 := by have := (div_pos two_pos hθ).le; linarith
    rwa [div_le_iff₀' hθ] at this
  have h2n : (0 : ℝ) < 2 ^ n := by positivity
  have hn1r : (1 : ℝ) ≤ n := by exact_mod_cast hn1
  have ha1 : a (n + 1) = ((n : ℝ) + 1) ^ 3 / (2 * 2 ^ n) := by
    simp only [ha]; push_cast; rw [pow_succ]; ring
  rw [ha1] at hp1
  have hsmall : 1 / 2 ^ n ≤ θ * h := by
    have h1 : ((n : ℝ) + 1) ^ 3 / (2 * 2 ^ n) < h := hp1
    have h3 : (n : ℝ) + 1 ≤ ((n : ℝ) + 1) ^ 3 := le_self_pow₀ (by linarith) (by norm_num)
    rw [div_lt_iff₀ (by positivity)] at h1
    rw [div_le_iff₀ h2n]
    nlinarith
  -- level bounds
  have hstep : ∀ m, n < m → ∀ i : ℕ, i + 1 ≤ 2 ^ m →
      |f (((i : ℝ) + 1) / 2 ^ m) - f ((i : ℝ) / 2 ^ m)| ≤ Aseq m := by
    intro m hm i hi
    have := hN m (by omega) i 1 le_rfl (by omega) hi
    push_cast at this
    exact this.le.trans (step_le_Aseq hε hε2 (by omega))
  have hlev := hN n hnN
  -- tail vs `g h`
  have htail : 2 * (C * ((n : ℝ) + 1) * rr ^ n) ≤ θ * g h := by
    have hr := rr_pos
    have hlog1 : 1 ≤ Real.log (1 / h) := by nlinarith
    have hgh2 : ((n : ℝ) + 1) ^ 3 * rr ^ (2 * n) ≤ g h ^ 2 := by
      rw [levyModulus_sq h0 (by linarith), rr_pow_two_mul]
      have h1 : ((n : ℝ) + 1) ^ 3 / (2 * 2 ^ n) < h := hp1
      have : ((n : ℝ) + 1) ^ 3 * (1 / 2 ^ n) = 2 * (((n : ℝ) + 1) ^ 3 / (2 * 2 ^ n)) := by
        field_simp
      rw [this]
      nlinarith
    have hlhs : (2 * (C * ((n : ℝ) + 1) * rr ^ n)) ^ 2 ≤ (θ * g h) ^ 2 := by
      have hC4 : 4 * C ^ 2 ≤ θ ^ 2 * ((n : ℝ) + 1) := by
        have : 4 * C ^ 2 / θ ^ 2 ≤ (n : ℝ) + 1 := by
          have := (div_pos two_pos hθ).le; linarith
        rwa [div_le_iff₀' (by positivity)] at this
      have e : (2 * (C * ((n : ℝ) + 1) * rr ^ n)) ^ 2 =
          4 * C ^ 2 * ((n : ℝ) + 1) ^ 2 * rr ^ (2 * n) := by rw [pow_mul]; ring
      rw [e, mul_pow]
      have hr2 : 0 ≤ rr ^ (2 * n) := by positivity
      calc 4 * C ^ 2 * ((n : ℝ) + 1) ^ 2 * rr ^ (2 * n)
          ≤ θ ^ 2 * ((n : ℝ) + 1) * ((n : ℝ) + 1) ^ 2 * rr ^ (2 * n) := by gcongr
        _ = θ ^ 2 * (((n : ℝ) + 1) ^ 3 * rr ^ (2 * n)) := by ring
        _ ≤ θ ^ 2 * g h ^ 2 := by gcongr
    have hg0 := levyModulus_nonneg h
    exact (pow_le_pow_iff_left₀ (by positivity) (by positivity) two_ne_zero).mp hlhs
  -- conclude
  have hgh := levyModulus_nonneg h
  have final : ∀ s t, s ∈ Icc (0 : ℝ) 1 → t ∈ Icc (0 : ℝ) 1 → s ≤ t → t - s ≤ h →
      |f t - f s| ≤ (1 + 4 * θ) * g h := by
    intro s t hs ht hst hth
    have := pair_main f hf n hn1 hstep hlev hε hθ.le h0 h14 hp2 hsmall hlog hs ht hst hth
    have e1 : (1 + ε) * ((1 + θ) * g h) ≤ (1 + θ) * ((1 + θ) * g h) := by gcongr
    have hθθ : θ ^ 2 ≤ θ := by nlinarith
    have e2 : (1 + θ) * ((1 + θ) * g h) ≤ (1 + 3 * θ) * g h := by
      nlinarith [mul_le_mul_of_nonneg_right hθθ hgh]
    have htail' : 2 * (Ctail * ((n : ℝ) + 1) * rr ^ n) ≤ θ * g h := htail
    nlinarith
  intro s t hs ht hst
  rcases le_total s t with h1 | h1
  · exact final s t hs ht h1 (by rw [abs_of_nonneg (by linarith)] at hst; exact hst)
  · rw [abs_sub_comm]
    exact final t s ht hs h1 (by rw [abs_of_nonpos (by linarith)] at hst; linarith)

end TuriMath.LevyModulusTheorem
