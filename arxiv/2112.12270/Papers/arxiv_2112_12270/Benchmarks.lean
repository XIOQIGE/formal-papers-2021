module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Arnold D. Kim, Chrysoula Tsogka,
   "High-resolution, quantitative signal subspace imaging for synthetic aperture radar",
   arXiv:2112.12270, https://arxiv.org/abs/2112.12270. Original paper copyright (c) 2021 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2112_12270.RandomMedia

/-!
# GOTCHA Numerical Configuration and Joint Non-Vacuity Benchmarks (`arXiv:2112.12270`, §7)

Concrete numerical parameter checks, flat-media scaling witness, discrete symmetric travel-time
noise model, and joint non-vacuity witnesses for the local quadratic, exact trigonometric, and
ray-integral random-media Prony-SVD stability theorems in Kim and Tsogka (`arXiv:2112.12270`, §7).

## Main declarations

All declarations live in `Papers.arxiv_2112_12270`:

* `gotchaGeomChecks`: verified `L`, `λ₀`, `L / R`, `L / a`, and `stretchedAlpha` bounds for §7.1.
* `flatMediaBenchmark_sigma0`: exact dimensionless scaling `σ₀ = 1 / 1000` for `ℓ = 100 λ`,
  `L = 100 ℓ`.
* `symmBoolMeasure`, `gotchaTravelNoise`, `gotchaTravelNoise_mean_zero`,
  `gotchaTravelNoise_sq_integral_le`: explicit mean-zero bounded-variance travel-time perturbation
  measure.
* `gotcha_joint_nonvacuity_witness`: concrete joint satisfaction of both `localImage` and
  `fullPerturbedImage` stability bounds on the GOTCHA configuration.
* `gotcha_rayMedia_joint_nonvacuity_witness`: concrete joint satisfaction of
  `bornPerturbed_rayMedia_stability` on the flat-geometry random-medium configuration with Born
  Prony-SVD Green's function perturbations.

## Source correspondence

Corresponds to `KimTsogka2021-arxiv.tex`:
* `\label{sec:results}` (§7.1 lines 951–962; §7.3 lines 1451–1456): `gotchaGeomChecks`,
  `flatMediaBenchmark_sigma0`, `gotcha_joint_nonvacuity_witness`,
  `gotcha_rayMedia_joint_nonvacuity_witness`.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Finset Filter

noncomputable section

namespace Papers.arxiv_2112_12270

/-- GOTCHA geometry checks (`8117.4 < L < 8117.5`, wavelength `0.03125` m, `2.28 < L / R < 2.29`,
`62.44 < L / a < 62.45`, and `0 < stretchedAlpha B M`) on the Section 7.1 benchmark constants. -/
lemma gotchaGeomChecks :
    let R : ℝ := 3550
    let H : ℝ := 7300
    let a : ℝ := 130
    let f₀ : ℝ := 9.6e9
    let B : ℝ := 6.22e8
    let c : ℝ := 3e8
    let M : ℕ := 20
    let L : ℝ := Real.sqrt (R ^ 2 + H ^ 2)
    (8117.4 < L ∧ L < 8117.5) ∧ c / f₀ = 0.03125 ∧
      (2.28 < L / R ∧ L / R < 2.29) ∧ (62.44 < L / a ∧ L / a < 62.45) ∧
      0 < stretchedAlpha B M := by
  intro R H a f₀ B c M L
  have hL1 : 8117.4 < L := Real.lt_sqrt_of_sq_lt (by dsimp [R, H]; norm_num)
  have hL2 : L < 8117.5 := (Real.sqrt_lt' (by norm_num)).mpr (by dsimp [R, H]; norm_num)
  refine ⟨⟨hL1, hL2⟩, by dsimp [c, f₀]; norm_num, ⟨by linarith, by linarith⟩,
    ⟨by linarith, by linarith⟩, stretchedAlpha_pos (by dsimp [B]; norm_num) (by decide)⟩

/-- Flat-geometry random-medium scaling benchmark (`ℓ = 100 λ`, `L = 100 ℓ`): `σ₀ = 1 / 1000`
for every positive wavelength `λ`. -/
lemma flatMediaBenchmark_sigma0 {lam : ℝ} (hlam : 0 < lam) :
    randomMediaSigma0 lam (100 * lam) (100 * (100 * lam)) = 1 / 1000 := by
  rw [randomMediaSigma0_def, show (100 * lam) * (100 * (100 * lam)) = (1000 * lam) ^ 2 by ring,
    Real.sqrt_sq (by positivity)]
  field_simp [hlam.ne']

/-- Symmetric two-point probability measure on `Bool` assigning probability `1/2` to each
outcome. -/
def symmBoolMeasure : Measure Bool :=
  (1 / 2 : ENNReal) • (Measure.dirac true + Measure.dirac false)

/-- Definitional unfolding of `symmBoolMeasure`. -/
lemma symmBoolMeasure_def :
    symmBoolMeasure = (1 / 2 : ENNReal) • (Measure.dirac true + Measure.dirac false) := rfl

/-- Probability measure instance for `symmBoolMeasure`. -/
instance : IsProbabilityMeasure symmBoolMeasure := by
  refine ⟨?_⟩
  simp only [symmBoolMeasure_def, FunLike.coe_smul, Pi.smul_apply, FunLike.coe_add, Pi.add_apply,
    Measure.dirac_apply_of_mem (Set.mem_univ _), smul_eq_mul, one_div]
  rw [show (1 : ENNReal) + 1 = 2 by norm_num, ENNReal.inv_mul_cancel (by norm_num) (by norm_num)]

/-- Non-constant travel-time perturbation across `N` aperture positions with maximum variance
`σ²` (`Var[ν_n] = σ² ((n + 1) / N)²`). -/
def gotchaTravelNoise (N : ℕ) (σ : ℝ) (n : Fin N) (b : Bool) : ℝ :=
  if b then σ * ((n : ℝ) + 1) / N else -(σ * ((n : ℝ) + 1) / N)

/-- Definitional unfolding of `gotchaTravelNoise`. -/
lemma gotchaTravelNoise_def (N : ℕ) (σ : ℝ) (n : Fin N) (b : Bool) :
    gotchaTravelNoise N σ n b =
      if b then σ * ((n : ℝ) + 1) / N else -(σ * ((n : ℝ) + 1) / N) := rfl

/-- Zero expectation of `gotchaTravelNoise` under `symmBoolMeasure`. -/
lemma gotchaTravelNoise_mean_zero (N : ℕ) (σ : ℝ) (n : Fin N) :
    ∫ b, gotchaTravelNoise N σ n b ∂symmBoolMeasure = 0 := by
  rw [symmBoolMeasure_def]
  simp only [gotchaTravelNoise_def]
  rw [integral_smul_measure,
    integral_add_measure (integrable_dirac (by simp)) (integrable_dirac (by simp)),
    integral_dirac, integral_dirac]
  simp

/-- Second-moment upper bound `≤ σ²` for `gotchaTravelNoise` under `symmBoolMeasure`. -/
lemma gotchaTravelNoise_sq_integral_le {N : ℕ} (hN : 0 < N) {σ : ℝ} (n : Fin N) :
    ∫ b, gotchaTravelNoise N σ n b ^ 2 ∂symmBoolMeasure ≤ σ ^ 2 := by
  rw [symmBoolMeasure_def]
  simp only [gotchaTravelNoise_def]
  rw [integral_smul_measure,
    integral_add_measure (integrable_dirac (by simp)) (integrable_dirac (by simp)),
    integral_dirac, integral_dirac]
  have hfrac : ((n : ℝ) + 1) / N ≤ 1 :=
    (div_le_one (Nat.cast_pos.mpr hN)).mpr (by exact_mod_cast n.isLt)
  simp only [ite_true, Bool.false_eq_true, ite_false, neg_sq, smul_eq_mul]
  have hval : ((1 / 2 : ENNReal).toReal) * ((σ * ((n : ℝ) + 1) / N) ^ 2 +
      (σ * ((n : ℝ) + 1) / N) ^ 2) = σ ^ 2 * (((n : ℝ) + 1) / N) ^ 2 := by
    simp only [ENNReal.toReal_div, ENNReal.toReal_one, ENNReal.toReal_ofNat]; ring
  rw [hval]
  exact mul_le_of_le_one_right (sq_nonneg σ) (pow_le_one₀ (by positivity) hfrac)

/-- Concrete joint non-vacuity witness on the GOTCHA parameter configuration (`N = 32`,
`M = 20`, `ε = 10⁻⁸`, `|ρ₀| = 3.4`) for both the stretched local quadratic functional and
the exact trigonometric functional. -/
theorem gotcha_joint_nonvacuity_witness :
    let f₀ : ℝ := 9.6e9
    let B : ℝ := 6.22e8
    let M : ℕ := 20
    let N : ℕ := 32
    let absρ₀ : ℝ := 3.4
    let ε : ℝ := 1e-8
    let α := stretchedAlpha B M
    let σ : ℝ := 1e-12
    let ΔT : Fin N → ℝ := fun n ↦ ((n : ℝ) + 1) / N
    let Δτ₀ : Fin N → ℝ := fun n ↦ Real.sqrt ε * ΔT n
    let ω_freq := equispacedFreqs (2 * Real.pi * f₀) (B / f₀) M
    let g_ratio : Fin N → ℝ := fun _ ↦ 1
    |∫ b, localImage N absρ₀ α ε ΔT (gotchaTravelNoise N σ) b ∂symmBoolMeasure -
        localHomogImage N absρ₀ α ε ΔT| ≤
      4 * absρ₀ * α * (1 - ε) * (σ ^ 2 / ε) ∧
    Var[fun b ↦ localImage N absρ₀ α ε ΔT (gotchaTravelNoise N σ) b;
      symmBoolMeasure] ≤
      absρ₀ ^ 2 * α * (1 - ε) * (σ ^ 2 / ε) ∧
    |∫ b, fullPerturbedImage N M absρ₀ ε g_ratio ω_freq Δτ₀
        (gotchaTravelNoise N σ) b ∂symmBoolMeasure -
        fullHomogImage N M absρ₀ ε g_ratio ω_freq Δτ₀| ≤
      fullImageExpConst absρ₀ 1 1 (2 * Real.pi * B) 1 * (σ ^ 2 / ε) ∧
    Var[fun b ↦ fullPerturbedImage N M absρ₀ ε g_ratio ω_freq Δτ₀
        (gotchaTravelNoise N σ) b; symmBoolMeasure] ≤
      fullImageVarConst absρ₀ 1 1 (2 * Real.pi * B) 1 * (σ ^ 2 / ε) := by
  intro f₀ B M N absρ₀ ε α σ ΔT Δτ₀ ω_freq g_ratio
  have hN : 0 < N := by decide
  have hM : 0 < M := by decide
  have hM2 : 2 ≤ M := by decide
  have hρ : 0 < absρ₀ := by dsimp [absρ₀]; norm_num
  have hα : 0 ≤ α := stretchedAlpha_nonneg B hM2
  have hε_pos : 0 < ε := by dsimp [ε]; norm_num
  have hε_le : ε ≤ 1 := by dsimp [ε]; norm_num
  have hmeas : ∀ n, AEStronglyMeasurable (gotchaTravelNoise N σ n) symmBoolMeasure :=
    fun _ ↦ Measurable.of_discrete.aestronglyMeasurable
  have hmean := gotchaTravelNoise_mean_zero N σ
  have hsq_int : ∀ n, Integrable (fun b ↦ gotchaTravelNoise N σ n b ^ 2) symmBoolMeasure :=
    fun _ ↦ by
      rw [symmBoolMeasure_def]
      exact (integrable_add_measure.mpr ⟨integrable_dirac (by simp),
        integrable_dirac (by simp)⟩).smul_measure (by norm_num)
  have hvar := gotchaTravelNoise_sq_integral_le (σ := σ) hN
  have hB_freq : ∀ m k : Fin M, |ω_freq m - ω_freq k| ≤ 2 * Real.pi * B := fun m k ↦ by
    have hf₀ : f₀ ≠ 0 := by dsimp [f₀]; norm_num
    have hbw : 2 * Real.pi * f₀ * (B / f₀) = 2 * Real.pi * B := by field_simp [hf₀]
    have hdiff : ω_freq m - ω_freq k =
        (2 * Real.pi * B / ((M : ℝ) - 1)) * ((m : ℝ) - (k : ℝ)) := by
      dsimp only [ω_freq]; simp only [equispacedFreqs_apply]
      calc _ = (2 * Real.pi * f₀ * (B / f₀)) *
              (((m : ℝ) - (k : ℝ)) / ((M : ℝ) - 1)) := by ring
        _ = (2 * Real.pi * B / ((M : ℝ) - 1)) * ((m : ℝ) - (k : ℝ)) := by rw [hbw]; ring
    have hM1 : (0 : ℝ) < (M : ℝ) - 1 := by dsimp [M]; norm_num
    have hB_nn : 0 ≤ B := by dsimp [B]; norm_num
    have hm_le : (m : ℝ) ≤ (M : ℝ) - 1 := by
      have : (m : ℝ) + 1 ≤ M := by exact_mod_cast m.isLt
      linarith
    have hk_le : (k : ℝ) ≤ (M : ℝ) - 1 := by
      have : (k : ℝ) + 1 ≤ M := by exact_mod_cast k.isLt
      linarith
    have hmk : |(m : ℝ) - (k : ℝ)| ≤ (M : ℝ) - 1 := abs_sub_le_iff.mpr ⟨by linarith, by linarith⟩
    rw [hdiff, abs_mul, abs_div, abs_of_pos hM1,
      abs_of_nonneg (mul_nonneg (mul_nonneg zero_le_two Real.pi_pos.le) hB_nn)]
    exact (mul_le_mul_of_nonneg_left hmk (by positivity)).trans_eq (div_mul_cancel₀ _ hM1.ne')
  have hΔ : ∀ n : Fin N, |Δτ₀ n| ≤ 1 * Real.sqrt ε := fun n ↦ by
    have hfrac : ((n : ℝ) + 1) / N ≤ 1 :=
      (div_le_one (Nat.cast_pos.mpr hN)).mpr (by exact_mod_cast n.isLt)
    dsimp only [Δτ₀, ΔT]
    rw [abs_mul, abs_of_nonneg (Real.sqrt_nonneg ε), one_mul,
      abs_of_nonneg (by positivity : 0 ≤ ((n : ℝ) + 1) / N)]
    exact mul_le_of_le_one_right (Real.sqrt_nonneg ε) hfrac
  refine ⟨localImage_expectation_sub_le hN hρ.le hα hε_pos hε_le ΔT hmeas hmean hsq_int hvar,
    localImage_variance_le hN hρ.le hα hε_pos hε_le ΔT hmeas hsq_int hvar,
    fullImage_expectation_sub_le hN hM hρ hε_pos hε_le zero_lt_one (fun _ ↦ le_rfl)
      (fun _ ↦ le_rfl) hB_freq zero_le_one hΔ hmeas hmean hsq_int hvar,
    fullImage_variance_le hN hM hρ hε_pos hε_le zero_lt_one (fun _ ↦ le_rfl)
      (fun _ ↦ le_rfl) hB_freq zero_le_one hΔ hmeas hsq_int hvar⟩

/-- Concrete instantiation of the end-to-end ray-integral Born Prony-SVD stability theorem
`bornPerturbed_rayMedia_stability` at the target `y = y₀` on a 3D linear aperture with symmetric
random medium fluctuations `μ _ b = if b then 1 else -1`. -/
theorem gotcha_rayMedia_joint_nonvacuity_witness :
    let f₀ : ℝ := 9.6e9
    let B : ℝ := 6.22e8
    let c₀ : ℝ := 3e8
    let M : ℕ := 20
    let N : ℕ := 2
    let ω₀ := 2 * Real.pi * f₀
    let β := B / f₀
    let ω₁ := ω₀ * (1 - β / 2)
    let Δω := ω₀ * β / ((M : ℝ) - 1)
    let ε : ℝ := 1e-8
    let σ_med : ℝ := 1e-4
    let ell : ℝ := 3.125
    let Rmax : ℝ := 4000
    let ρ₀ : ℂ := ((34 / 10 : ℝ) : ℂ) * Complex.I
    let x : Fin N → EuclideanSpace ℝ (Fin 3) :=
      ![WithLp.toLp 2 ![(-12 : ℝ), 3550, 0], WithLp.toLp 2 ![(12 : ℝ), 3550, 0]]
    let y₀ : EuclideanSpace ℝ (Fin 3) := WithLp.toLp 2 ![0, 0, 0]
    let μ : EuclideanSpace ℝ (Fin 3) → Bool → ℝ := fun _ b ↦ if b then 1 else -1
    let ν_ray : Fin N → Bool → ℝ := fun n b ↦ rayTravelTimePerturbation σ_med c₀ ell (x n) y₀ μ b
    let I : Bool → ℝ := fun b ↦
      ((imagingFunctionalFOfData
        (fun n ↦ pronyBlock M (bornPerturbedSingleTargetData (uniformFreq ω₁ Δω) c₀ ρ₀ (x n) y₀
          (ν_ray n b)))
        ε 1 (fun m : Fin M ↦ uniformFreq ω₁ Δω m.val) c₀ x y₀).re)⁻¹
    let I₀ : ℝ :=
      ((imagingFunctionalFOfData
        (fun n ↦ pronyBlock M (bornSingleTargetData (uniformFreq ω₁ Δω) c₀ ρ₀ (x n) y₀))
        ε 1 (fun m : Fin M ↦ uniformFreq ω₁ Δω m.val) c₀ x y₀).re)⁻¹
    let σ_rt : ℝ := |σ_med| * Rmax / c₀
    |∫ b, I b ∂symmBoolMeasure - I₀| ≤
        fullImageExpConst ‖ρ₀‖ 1 1 (2 * Real.pi * B) 0 * (σ_rt ^ 2 / ε) ∧
      Var[I; symmBoolMeasure] ≤
        fullImageVarConst ‖ρ₀‖ 1 1 (2 * Real.pi * B) 0 * (σ_rt ^ 2 / ε) := by
  intro f₀ B c₀ M N ω₀ β ω₁ Δω ε σ_med ell Rmax ρ₀ x y₀ μ ν_ray I I₀ σ_rt
  have hM : 0 < M := by decide
  have hN : 0 < N := by decide
  have hρ₀ : ρ₀ ≠ 0 := by
    dsimp [ρ₀]; exact mul_ne_zero (Complex.ofReal_ne_zero.mpr (by norm_num)) Complex.I_ne_zero
  have hx : ∀ n : Fin N, x n ≠ y₀ := by
    intro n h
    have hy := congrFun (congrArg (fun v : EuclideanSpace ℝ (Fin 3) ↦ (v : Fin 3 → ℝ)) h) 1
    fin_cases n <;> norm_num [x, y₀] at hy
  have hx_rad : ∀ n : Fin N, ‖x n - y₀‖ ≤ Rmax := fun n ↦ by
    have hsq : ‖x n - y₀‖ ^ 2 ≤ Rmax ^ 2 := by
      rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_three]
      fin_cases n <;> norm_num [x, y₀, Rmax]
    exact le_of_pow_le_pow_left₀ (by decide) (by dsimp [Rmax]; norm_num) hsq
  have hB_freq : ∀ m k : Fin M, |uniformFreq ω₁ Δω m.val - uniformFreq ω₁ Δω k.val| ≤
      2 * Real.pi * B := by
    intro m k
    have hf₀ : f₀ ≠ 0 := by dsimp [f₀]; norm_num
    have hM1 : (0 : ℝ) < (M : ℝ) - 1 := by dsimp [M]; norm_num
    have hdiff : uniformFreq ω₁ Δω m.val - uniformFreq ω₁ Δω k.val =
        (2 * Real.pi * B / ((M : ℝ) - 1)) * ((m : ℝ) - (k : ℝ)) := by
      dsimp only [uniformFreq_apply, Δω, ω₀, β]
      field_simp [hf₀, hM1.ne']
      ring
    have hm_le : (m : ℝ) ≤ (M : ℝ) - 1 := by
      have : (m : ℝ) + 1 ≤ M := by exact_mod_cast m.isLt
      linarith
    have hk_le : (k : ℝ) ≤ (M : ℝ) - 1 := by
      have : (k : ℝ) + 1 ≤ M := by exact_mod_cast k.isLt
      linarith
    have hmk : |(m : ℝ) - (k : ℝ)| ≤ (M : ℝ) - 1 := abs_sub_le_iff.mpr ⟨by linarith, by linarith⟩
    rw [hdiff, abs_mul, abs_div, abs_of_pos hM1,
      abs_of_nonneg (by dsimp [B]; positivity)]
    exact (mul_le_mul_of_nonneg_left hmk (by dsimp [B]; positivity)).trans_eq
      (div_mul_cancel₀ _ hM1.ne')
  have hmeas : ∀ n : Fin N, Integrable
      (fun p : ℝ × Bool ↦ μ (ell⁻¹ • y₀ + (p.1 / ell) • (x n - y₀)) p.2)
      ((volume.restrict (Set.Ioc (0 : ℝ) 1)).prod symmBoolMeasure) := fun n ↦ by
    have hconst : (fun p : ℝ × Bool ↦ μ (ell⁻¹ • y₀ + (p.1 / ell) • (x n - y₀)) p.2) =
        fun p : ℝ × Bool ↦ if p.2 then (1 : ℝ) else -1 := rfl
    have hbd : ∀ p : ℝ × Bool, ‖if p.2 then (1 : ℝ) else -1‖ ≤ 1 := fun p ↦ by
      cases p.2 <;> norm_num
    rw [hconst]
    exact Integrable.of_bound
      ((Measurable.of_discrete (f := fun b : Bool ↦ if b then (1 : ℝ) else -1).comp
        measurable_snd).aestronglyMeasurable)
      1 (Eventually.of_forall hbd)
  have hsq : ∀ n : Fin N, Integrable
      (fun p : ℝ × Bool ↦ μ (ell⁻¹ • y₀ + (p.1 / ell) • (x n - y₀)) p.2 ^ 2)
      ((volume.restrict (Set.Ioc (0 : ℝ) 1)).prod symmBoolMeasure) := fun n ↦ by
    have h1 : (fun p : ℝ × Bool ↦ μ (ell⁻¹ • y₀ + (p.1 / ell) • (x n - y₀)) p.2 ^ 2) =
        fun _ ↦ (1 : ℝ) := funext fun p ↦ by cases p.2 <;> norm_num [μ]
    rw [h1]
    exact integrable_const (1 : ℝ)
  have hmean : ∀ n : Fin N, ∀ s ∈ Set.Ioc (0 : ℝ) 1,
      ∫ b, μ (ell⁻¹ • y₀ + (s / ell) • (x n - y₀)) b ∂symmBoolMeasure = 0 := fun _ _ _ ↦ by
    rw [symmBoolMeasure_def, integral_smul_measure,
      integral_add_measure (integrable_dirac (by simp)) (integrable_dirac (by simp)),
      integral_dirac, integral_dirac]
    simp [μ]
  have hvar : ∀ n : Fin N, ∀ s ∈ Set.Ioc (0 : ℝ) 1,
      ∫ b, μ (ell⁻¹ • y₀ + (s / ell) • (x n - y₀)) b ^ 2 ∂symmBoolMeasure ≤ 1 := fun _ _ _ ↦ by
    rw [symmBoolMeasure_def, integral_smul_measure,
      integral_add_measure (integrable_dirac (by simp)) (integrable_dirac (by simp)),
      integral_dirac, integral_dirac]
    simp [μ, ENNReal.toReal_ofNat]
    norm_num
  have hunit : ∀ n : Fin N, ‖x n - y₀‖ ^ 2 / ‖x n - y₀‖ ^ 2 = 1 := fun n ↦
    div_self (pow_ne_zero 2 (norm_ne_zero_iff.mpr (sub_ne_zero.mpr (hx n))))
  exact bornPerturbed_rayMedia_stability hM hN hρ₀ (by dsimp [c₀]; norm_num)
    (by dsimp [ε]; norm_num) (by dsimp [ε]; norm_num) zero_lt_one le_rfl
    x y₀ y₀ hx hx_rad (fun n ↦ by rw [hunit n]) (fun n ↦ by rw [hunit n]) hB_freq
    (fun _ ↦ by simp) μ hmeas hsq hmean hvar

end Papers.arxiv_2112_12270
