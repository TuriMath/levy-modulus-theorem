import Theorems.LevyModulusTheorem.Tail

/-!
# Lower bound event for Lévy's modulus (support for `Proof.lean`, Euler)

For `0 < c < 1`, almost surely, for all large `m`, some increment over a grid interval of
length `1/m` in `[0,1]` exceeds `c · √(2 (1/m) log m)`.
-/

namespace TuriMath.LevyModulusTheorem

open MeasureTheory ProbabilityTheory Set Filter
open scoped NNReal

/-- The failure event at grid size `m`: every increment is at most `a`. -/
def lowFail {Ω : Type} (W : ℝ → Ω → ℝ) (m : ℕ) (a : ℝ) : Set Ω :=
  {ω | ∀ k : ℕ, k < m → |W (((k : ℝ) + 1) / m) ω - W ((k : ℝ) / m) ω| ≤ a}

/-- `P(failure) ≤ exp (-q m)` where `q` is the Gaussian lower bound for one increment. -/
theorem lowFail_le {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {W : ℝ → Ω → ℝ} (hW : B.IsStdWiener P W) {m : ℕ} (hm : 1 ≤ m) {a : ℝ} (ha : 0 ≤ a) :
    P.real (lowFail W m a) ≤
      Real.exp (-(Real.exp (-(a + √(1 / (m : ℝ))) ^ 2 / (2 * (1 / (m : ℝ)))) /
        √(2 * Real.pi)) * m) := by
  have hm0 : (0 : ℝ) < m := by exact_mod_cast hm
  set v : ℝ≥0 := (1 / (m : ℝ)).toNNReal with hv
  have hvr : (v : ℝ) = 1 / m := Real.coe_toNNReal _ (by positivity)
  have hv0 : v ≠ 0 := by
    intro h
    have h' : (v : ℝ) = 0 := by rw [h]; rfl
    rw [hvr] at h'
    have : (0 : ℝ) < 1 / m := by positivity
    linarith
  set q := Real.exp (-(a + √(1 / (m : ℝ))) ^ 2 / (2 * (1 / (m : ℝ)))) / √(2 * Real.pi) with hq
  let Δ : Fin m → Ω → ℝ := fun i ω =>
    W ((((i : ℕ) : ℝ) + 1) / m) ω - W (((i : ℕ) : ℝ) / m) ω
  let τ : Fin (m + 1) → ℝ := fun i => ((i : ℕ) : ℝ) / m
  have hτ : Monotone τ := by
    intro i j hij
    simp only [τ]
    gcongr
    exact_mod_cast Fin.le_iff_val_le_val.mp hij
  have hI := hW.indep_increments m τ hτ (by simp [τ])
  have hfam : (fun (i : Fin m) (ω : Ω) => W (τ i.succ) ω - W (τ i.castSucc) ω) = Δ := by
    funext i ω
    simp [Δ, τ, Fin.val_succ]
  rw [hfam] at hI
  have hset : lowFail W m a = ⋂ i : Fin m, Δ i ⁻¹' {x : ℝ | |x| ≤ a} := by
    ext ω
    simp only [lowFail, mem_ofPred_eq, mem_iInter, mem_preimage, Δ]
    constructor
    · intro h i; exact h i i.2
    · intro h k hk; exact h ⟨k, hk⟩
  have hS : MeasurableSet {x : ℝ | |x| ≤ a} := measurableSet_le (by fun_prop) (by fun_prop)
  have hprod : P (lowFail W m a) = ∏ i : Fin m, P (Δ i ⁻¹' {x : ℝ | |x| ≤ a}) := by
    rw [hset]
    exact hI.meas_iInter (fun i => ⟨_, hS, rfl⟩)
  have hlaw : ∀ i : Fin m, HasLaw (Δ i) (gaussianReal 0 v) P := by
    intro i
    have h := hasLaw_incr hW (s := ((i : ℕ) : ℝ) / m) (t := ((((i : ℕ) : ℝ) + 1) / m))
      (by positivity) (by gcongr; linarith)
    have he : ((((i : ℕ) : ℝ) + 1) / m - ((i : ℕ) : ℝ) / m) = 1 / m := by field_simp; ring
    rw [he] at h
    exact h
  have hone : ∀ i : Fin m, P.real (Δ i ⁻¹' {x : ℝ | |x| ≤ a}) ≤ Real.exp (-q) := by
    intro i
    have h := gaussian_abs_le_le hv0 (hlaw i) ha
    rw [hvr] at h
    exact h.trans (Real.one_sub_le_exp_neg q)
  have hreal : P.real (lowFail W m a) = ∏ i : Fin m, P.real (Δ i ⁻¹' {x : ℝ | |x| ≤ a}) := by
    simp only [measureReal_def, hprod, ENNReal.toReal_prod]
  rw [hreal]
  calc ∏ i : Fin m, P.real (Δ i ⁻¹' {x : ℝ | |x| ≤ a})
      ≤ ∏ _i : Fin m, Real.exp (-q) := by
        gcongr with i
        exact hone i
    _ = Real.exp (-q * m) := by
        rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin, ← Real.exp_nat_mul]
        ring_nf

/-- The Gaussian exponent at grid size `m`, in terms of `x = √(2 log m)`. -/
theorem exponent_eq {m : ℕ} (hm : 1 ≤ m) (c : ℝ) :
    (c * B.levyModulus (1 / (m : ℝ)) + √(1 / (m : ℝ))) ^ 2 / (2 * (1 / (m : ℝ))) =
      (c * √(2 * Real.log m) + 1) ^ 2 / 2 := by
  have hm0 : (0 : ℝ) < m := by exact_mod_cast hm
  have hL : 0 ≤ Real.log m := Real.log_nonneg (by exact_mod_cast hm)
  have hg : B.levyModulus (1 / (m : ℝ)) = √(2 * Real.log m) / √(m : ℝ) := by
    unfold B.levyModulus
    rw [one_div_one_div, ← Real.sqrt_div' _ hm0.le]
    congr 1; field_simp
  have h1 : √(1 / (m : ℝ)) = 1 / √(m : ℝ) := by
    rw [Real.sqrt_div' _ hm0.le, Real.sqrt_one]
  rw [hg, h1]
  set s := √(m : ℝ) with hs
  have hs0 : 0 < s := Real.sqrt_pos.mpr hm0
  have hms : (m : ℝ) = s ^ 2 := (Real.sq_sqrt hm0.le).symm
  rw [hms]
  field_simp

/-- For large `m` the failure probability is `O(1/m²)`. -/
theorem lowFail_bound {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {W : ℝ → Ω → ℝ} (hW : B.IsStdWiener P W) {c : ℝ} (hc0 : 0 < c) (hc1 : c < 1) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ m : ℕ, 1 ≤ m → 2 / (1 - c) ≤ √(2 * Real.log m) →
      P.real (lowFail W m (c * B.levyModulus (1 / (m : ℝ)))) ≤ K * (1 / (m : ℝ) ^ 2) := by
  set c' := ((1 + c) / 2) ^ 2 with hc'
  set β := 1 - c' with hβ
  have hβ0 : 0 < β := by
    have : (1 + c) / 2 < 1 := by linarith
    have : ((1 + c) / 2) ^ 2 < 1 := by nlinarith
    linarith
  set k := ⌈2 / β⌉₊ with hk
  have hkβ : 2 ≤ k * β := by
    have := Nat.le_ceil (2 / β)
    rw [← hk] at this
    rwa [div_le_iff₀ hβ0] at this
  set r := √(2 * Real.pi) with hr
  have hr0 : 0 < r := by positivity
  refine ⟨(k.factorial : ℝ) * r ^ k, by positivity, fun m hm hx => ?_⟩
  have hm0 : (0 : ℝ) < m := by exact_mod_cast hm
  set L := Real.log m with hLdef
  have hL : 0 ≤ L := Real.log_nonneg (by exact_mod_cast hm)
  have hmL : (m : ℝ) = Real.exp L := (Real.exp_log hm0).symm
  have hg0 : 0 ≤ B.levyModulus (1 / (m : ℝ)) := Real.sqrt_nonneg _
  refine (lowFail_le hW hm (by positivity)).trans ?_
  rw [neg_div, exponent_eq hm, ← hr]
  set x := √(2 * L) with hxdef
  have hx2 : x ^ 2 = 2 * L := Real.sq_sqrt (by positivity)
  have hx0 : 0 ≤ x := Real.sqrt_nonneg _
  -- exponent bound
  have hexp : (c * x + 1) ^ 2 / 2 ≤ c' * L := by
    have h1 : c * x + 1 ≤ (1 + c) / 2 * x := by
      have : 2 ≤ (1 - c) * x := by
        rw [div_le_iff₀ (by linarith)] at hx; linarith
      linarith
    have h2 : (c * x + 1) ^ 2 ≤ ((1 + c) / 2 * x) ^ 2 :=
      pow_le_pow_left₀ (by positivity) h1 2
    rw [hc']
    nlinarith
  -- q ≥ exp(-c' L)/r, so q m ≥ exp(β L)/r
  set y := Real.exp (β * L) / r with hy
  have hy0 : 0 < y := by positivity
  have hqm : y ≤ Real.exp (-((c * x + 1) ^ 2 / 2)) / r * m := by
    rw [hmL, hy, div_mul_eq_mul_div]
    gcongr
    rw [← Real.exp_add]
    gcongr
    rw [hβ]
    nlinarith
  have hstep1 : Real.exp (-(Real.exp (-((c * x + 1) ^ 2 / 2)) / r) * m) ≤ Real.exp (-y) := by
    gcongr
    linarith [hqm, show -(Real.exp (-((c * x + 1) ^ 2 / 2)) / r) * m =
      -(Real.exp (-((c * x + 1) ^ 2 / 2)) / r * m) by ring]
  refine hstep1.trans ?_
  -- exp(-y) ≤ k!/y^k
  have hfact := Real.pow_div_factorial_le_exp y hy0.le k
  have hyk : 0 < y ^ k := by positivity
  have hexpneg : Real.exp (-y) ≤ k.factorial / y ^ k := by
    rw [Real.exp_neg, inv_le_comm₀ (Real.exp_pos _) (by positivity), inv_div]
    exact hfact
  refine hexpneg.trans ?_
  -- y^k ≥ m² / r^k
  have hyk' : (m : ℝ) ^ 2 / r ^ k ≤ y ^ k := by
    have e1 : (m : ℝ) ^ 2 = Real.exp (2 * L) := by
      rw [hmL, ← Real.exp_nat_mul]; push_cast; ring_nf
    have e2 : y ^ k = Real.exp (k * (β * L)) / r ^ k := by
      rw [hy, div_pow, ← Real.exp_nat_mul]
    rw [e1, e2]
    exact div_le_div_of_nonneg_right (Real.exp_le_exp.mpr (by nlinarith)) (by positivity)
  have hm2 : 0 < (m : ℝ) ^ 2 / r ^ k := by positivity
  calc (k.factorial : ℝ) / y ^ k ≤ k.factorial / ((m : ℝ) ^ 2 / r ^ k) := by gcongr
    _ = (k.factorial : ℝ) * r ^ k * (1 / (m : ℝ) ^ 2) := by field_simp

/-- **Lower-bound event.** For `0 < c < 1`, almost surely, for all large `m`, some increment
over `[k/m, (k+1)/m] ⊆ [0,1]` exceeds `c · levyModulus (1/m)`. -/
theorem lower_event {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {W : ℝ → Ω → ℝ} (hW : B.IsStdWiener P W) {c : ℝ} (hc0 : 0 < c) (hc1 : c < 1) :
    ∀ᵐ ω ∂P, ∀ᶠ m : ℕ in Filter.atTop, ∃ k : ℕ, k < m ∧
      c * B.levyModulus (1 / (m : ℝ)) < |W (((k : ℝ) + 1) / m) ω - W ((k : ℝ) / m) ω| := by
  obtain ⟨K, hK0, hK⟩ := lowFail_bound hW hc0 hc1
  set T := (2 / (1 - c)) ^ 2 / 2 with hT
  set m₀ := ⌈Real.exp T⌉₊ + 1 with hm₀
  have hgood : ∀ m : ℕ, m₀ ≤ m → 1 ≤ m ∧ 2 / (1 - c) ≤ √(2 * Real.log m) := by
    intro m hm
    have hm1 : 1 ≤ m := le_trans (Nat.le_add_left 1 _) hm
    refine ⟨hm1, ?_⟩
    have hmexp : Real.exp T ≤ m := by
      have h1 := Nat.le_ceil (Real.exp T)
      have h2 : ((⌈Real.exp T⌉₊ : ℕ) : ℝ) ≤ m := by exact_mod_cast (Nat.le_succ _).trans hm
      linarith
    have hlog : T ≤ Real.log m := by
      rw [Real.le_log_iff_exp_le (by exact_mod_cast hm1)]; exact hmexp
    have hpos : 0 ≤ 2 / (1 - c) := div_nonneg (by norm_num) (by linarith)
    rw [Real.le_sqrt hpos (by linarith [Real.log_nonneg (show (1 : ℝ) ≤ m by exact_mod_cast hm1)])]
    rw [hT] at hlog
    linarith
  let G : ℕ → Set Ω := fun m =>
    if m₀ ≤ m then lowFail W m (c * B.levyModulus (1 / (m : ℝ))) else ∅
  have hGle : ∀ m, P (G m) ≤ ENNReal.ofReal (K * (1 / (m : ℝ) ^ 2)) := by
    intro m
    by_cases hm : m₀ ≤ m
    · simp only [G, hm, ↓reduceIte]
      rw [← ofReal_measureReal]
      exact ENNReal.ofReal_le_ofReal (hK m (hgood m hm).1 (hgood m hm).2)
    · simp [G, hm]
  have hsum : Summable (fun m : ℕ => K * (1 / (m : ℝ) ^ 2)) :=
    (Real.summable_one_div_nat_pow.mpr one_lt_two).mul_left K
  have htsum : ∑' m, P (G m) ≠ ⊤ := by
    refine ne_top_of_le_ne_top ?_ (tsum_le_tsum hGle)
    rw [← ENNReal.ofReal_tsum_of_nonneg (fun m => by positivity) hsum]
    exact ENNReal.ofReal_ne_top
  filter_upwards [ae_eventually_notMem htsum] with ω hω
  filter_upwards [hω, Filter.eventually_ge_atTop m₀] with m hm hm'
  simp only [G, hm', ↓reduceIte, lowFail, mem_ofPred_eq] at hm
  push Not at hm
  exact hm

end TuriMath.LevyModulusTheorem
