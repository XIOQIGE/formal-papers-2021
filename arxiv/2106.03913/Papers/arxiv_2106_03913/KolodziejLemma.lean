module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Bin Guo, Duong H. Phong, Freid Tong,
   "Stability estimates for the complex Monge-Ampère and Hessian equations", arXiv:2106.03913,
   https://arxiv.org/abs/2106.03913, DOI: https://doi.org/10.1007/s00526-022-02344-y. Public
   domain dedication under CC0 1.0 (https://creativecommons.org/publicdomain/zero/1.0/),
   provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   README.md.
-/

public import Papers.arxiv_2106_03913.Defs

import PaperLib.Geometry.ComplexGeometricAnalysis.RegularizedMax

/-!
# Kołodziej's Smoothed Sublevel Volume Estimate (`arXiv:2106.03913`, Lemma 1)

Formalizes Lemma 1 of Guo–Phong–Tong (`arXiv:2106.03913`, Section 3)
without pluripotential theory, using Demailly's smooth cutoff `TauCeti.regStep`, Gårding
$1/k$-concavity (`TauCeti.wedgePowerRatio_rpow_convexCombo_ge`), and the smooth complex $k$-Hessian
sublevel comparison principle (`TauCeti.integral_wedgePowerRatio_le_of_le`).

## Main declarations

* `Papers.arxiv_2106_03913.kolodziejSublevel`: sublevel sets
  $E_j = \{v_t \le u_t - j \beta_0 r\}$.
* `Papers.arxiv_2106_03913.kolodziejBadDensitySet`: density defect set
  $G = \{e^f \le (1 - r^2) e^h\}$.
* `Papers.arxiv_2106_03913.kolodziejConst` and `Papers.arxiv_2106_03913.kolodziejB0`:
  explicit constants $C_0 = 1 + 2 / ((3/2)^{1/k} - 1)$ and $b_0 = \frac{1}{2}((3/2)^{1/k} - 1)$.
* `Papers.arxiv_2106_03913.exists_kolodziej_smoothed_density`: smooth positive density
  modification $e^{\tilde h} = \frac{3}{2}\tau e^h + c(1 - \tau) e^h$ with $1/20 \le c \le 3$
  and $\int_M e^{\tilde h}\,d\mu_\omega = V_\omega$, together with Orlicz/Lebesgue norm bounds.
* `Papers.arxiv_2106_03913.kolodziej_sublevel_exp_integral_bound`: Lemma 1,
  $\int_{E_2} e^h\,d\mu_\omega \le C_0 \gamma_a(r) r^n$ uniformly across Cases I, II, and III.

## Source correspondence

* `main.tex` (`arXiv:2106.03913`): Section 3, Lemma 1, `\label{eqn:G estimate}`.

## Formalization Notes

None.
-/

@[expose] public section
noncomputable section

open Bundle Filter MeasureTheory Metric Set TauCeti
open scoped ContDiff ENNReal Manifold Topology TauCeti.ComplexManifold

namespace Papers.arxiv_2106_03913

/-! ### Part 1: Sublevel Sets, Constants, and Elementary Real Inequalities -/

section KolodziejSetup

variable {E M : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] [FiniteDimensional ℂ E]
  [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℂ, E) ∞ M]

/-- Sublevel set $E_j = \{x \in M \mid v(x) \le u(x) - j \beta_0 r\}$ in Section 3. -/
def kolodziejSublevel (u v : C^∞⟮𝓘(ℝ, E), M; 𝓘(ℝ, ℝ), ℝ⟯) (β₀ r : ℝ) (j : ℕ) : Set M :=
  {x : M | v x ≤ u x - (j : ℝ) * β₀ * r}

/-- Density defect set $G = \{x \in M \mid e^{f(x)} \le (1 - r^2) e^{h(x)}\}$ in Section 3. -/
def kolodziejBadDensitySet (f h : C^∞⟮𝓘(ℝ, E), M; 𝓘(ℝ, ℝ), ℝ⟯) (r : ℝ) : Set M :=
  {x : M | Real.exp (f x) ≤ (1 - r ^ 2) * Real.exp (h x)}

omit [FiniteDimensional ℂ E] [IsManifold 𝓘(ℂ, E) ∞ M] in
/-- Measurability of `kolodziejSublevel u v β₀ r j`. -/
theorem measurableSet_kolodziejSublevel [MeasurableSpace M] [BorelSpace M]
    (u v : C^∞⟮𝓘(ℝ, E), M; 𝓘(ℝ, ℝ), ℝ⟯) (β₀ r : ℝ) (j : ℕ) :
    MeasurableSet (kolodziejSublevel u v β₀ r j) :=
  (isClosed_le v.contMDiff.continuous
    (u.contMDiff.continuous.sub continuous_const)).measurableSet

omit [FiniteDimensional ℂ E] [IsManifold 𝓘(ℂ, E) ∞ M] in
/-- Measurability of `kolodziejBadDensitySet f h r`. -/
theorem measurableSet_kolodziejBadDensitySet [MeasurableSpace M] [BorelSpace M]
    (f h : C^∞⟮𝓘(ℝ, E), M; 𝓘(ℝ, ℝ), ℝ⟯) (r : ℝ) :
    MeasurableSet (kolodziejBadDensitySet f h r) :=
  (isClosed_le (Real.continuous_exp.comp f.contMDiff.continuous)
    (continuous_const.mul (Real.continuous_exp.comp h.contMDiff.continuous))).measurableSet

/-- Constant $b_0 = \frac{1}{2}((3/2)^{1/k} - 1)$ in `\label{eqn:new one}`. -/
def kolodziejB0 (k : ℕ) : ℝ :=
  (1 / 2 : ℝ) * ((3 / 2 : ℝ) ^ ((1 : ℝ) / (k : ℝ)) - 1)

/-- Constant $C_0 = 1 + 2 / ((3/2)^{1/k} - 1) = 1 + 1 / b_0$ in Lemma 1. -/
def kolodziejConst (k : ℕ) : ℝ :=
  1 + 2 / ((3 / 2 : ℝ) ^ ((1 : ℝ) / (k : ℝ)) - 1)

/-- For `1 ≤ k`, `0 < kolodziejB0 k`. -/
theorem kolodziejB0_pos {k : ℕ} (hk1 : 1 ≤ k) : 0 < kolodziejB0 k := by
  have hk_pos : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.mpr hk1
  have h1 : (1 : ℝ) < (3 / 2 : ℝ) ^ ((1 : ℝ) / (k : ℝ)) :=
    Real.one_lt_rpow (by norm_num) (by positivity)
  unfold kolodziejB0
  linarith

/-- Relation `kolodziejConst k = 1 + 1 / kolodziejB0 k`. -/
theorem kolodziejConst_eq_one_add_inv_b0 (k : ℕ) :
    kolodziejConst k = 1 + 1 / kolodziejB0 k := by
  unfold kolodziejConst kolodziejB0
  field_simp

/-- For `1 ≤ k`, `0 < kolodziejConst k`. -/
theorem kolodziejConst_pos {k : ℕ} (hk1 : 1 ≤ k) : 0 < kolodziejConst k := by
  rw [kolodziejConst_eq_one_add_inv_b0]
  have hb := kolodziejB0_pos hk1
  positivity

/-- Algebraic lower bound `1 + b₀ r ≤ ((1 - r)(1 - r²)^{1/k} + r (3/2)^{1/k})^k` for
`0 < r ≤ min (1 / 2) (kolodziejB0 k)`. -/
theorem one_add_b0_mul_le_rpow_k {k : ℕ} (hk1 : 1 ≤ k) {r : ℝ}
    (hr0 : 0 < r) (hr_half : r ≤ 1 / 2) (hr_b0 : r ≤ kolodziejB0 k) :
    1 + kolodziejB0 k * r ≤
      ((1 - r) * (1 - r ^ 2) ^ ((1 : ℝ) / (k : ℝ)) +
        r * (3 / 2 : ℝ) ^ ((1 : ℝ) / (k : ℝ))) ^ k := by
  have hk_pos : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.mpr hk1
  set θ : ℝ := (3 / 2 : ℝ) ^ ((1 : ℝ) / (k : ℝ))
  have hθ_gt1 : 1 < θ := Real.one_lt_rpow (by norm_num) (by positivity)
  have hb0_def : kolodziejB0 k = (1 / 2 : ℝ) * (θ - 1) := rfl
  have hb0_pos : 0 < kolodziejB0 k := kolodziejB0_pos hk1
  have hr_lt1 : r < 1 := by linarith
  have h1mr2_pos : 0 < 1 - r ^ 2 := by nlinarith
  have h1mr2_le1 : 1 - r ^ 2 ≤ 1 := by nlinarith
  have h1mr2_rpow : 1 - r ^ 2 ≤ (1 - r ^ 2) ^ ((1 : ℝ) / (k : ℝ)) := by
    have hk_ge1 : (1 : ℝ) ≤ (k : ℝ) := Nat.one_le_cast.mpr hk1
    have hexp_le1 : (1 : ℝ) / (k : ℝ) ≤ 1 := (div_le_one hk_pos).mpr hk_ge1
    simpa using Real.rpow_le_rpow_of_exponent_ge h1mr2_pos h1mr2_le1 hexp_le1
  have hlin_ge : 1 + kolodziejB0 k * r ≤
      (1 - r) * (1 - r ^ 2) ^ ((1 : ℝ) / (k : ℝ)) + r * θ := by
    have hmul : (1 - r) * (1 - r ^ 2) ≤ (1 - r) * (1 - r ^ 2) ^ ((1 : ℝ) / (k : ℝ)) :=
      mul_le_mul_of_nonneg_left h1mr2_rpow (by linarith)
    nlinarith
  have hb0_rpow : (1 + kolodziejB0 k * r) ^ ((1 : ℝ) / (k : ℝ)) ≤ 1 + kolodziejB0 k * r := by
    have hk_ge1 : (1 : ℝ) ≤ (k : ℝ) := Nat.one_le_cast.mpr hk1
    have hexp_le1 : (1 : ℝ) / (k : ℝ) ≤ 1 := (div_le_one hk_pos).mpr hk_ge1
    simpa using Real.rpow_le_rpow_of_exponent_le (by nlinarith) hexp_le1
  have hstep : (1 + kolodziejB0 k * r) ^ ((1 : ℝ) / (k : ℝ)) ≤
      (1 - r) * (1 - r ^ 2) ^ ((1 : ℝ) / (k : ℝ)) + r * θ :=
    hb0_rpow.trans hlin_ge
  have hpow := pow_le_pow_left₀ (Real.rpow_nonneg (by nlinarith) _) hstep k
  rw [← Real.rpow_natCast ((1 + kolodziejB0 k * r) ^ ((1 : ℝ) / (k : ℝ))) k,
    ← Real.rpow_mul (by nlinarith), one_div_mul_cancel hk_pos.ne', Real.rpow_one] at hpow
  exact hpow

omit [FiniteDimensional ℂ E] [IsManifold 𝓘(ℂ, E) ∞ M] in
/-- Inclusion chain $E_2 \subseteq \{v \le r\rho + (1 - r)u - \beta_0 r\} \subseteq E_0$
when $-\beta_0 \le u \le 0$ and $-\beta_0 \le \rho \le 0$ (`main.tex` line 401). -/
theorem kolodziejSublevel_subset_chain {u v ρ : C^∞⟮𝓘(ℝ, E), M; 𝓘(ℝ, ℝ), ℝ⟯}
    {β₀ r : ℝ} (hr0 : 0 < r)
    (hu_lo : ∀ x : M, -β₀ ≤ u x) (hu_hi : ∀ x : M, u x ≤ 0)
    (hρ_lo : ∀ x : M, -β₀ ≤ ρ x) (hρ_hi : ∀ x : M, ρ x ≤ 0) :
    kolodziejSublevel u v β₀ r 2 ⊆
      {x : M | v x ≤ r * ρ x + (1 - r) * u x - β₀ * r} ∧
    {x : M | v x ≤ r * ρ x + (1 - r) * u x - β₀ * r} ⊆
      kolodziejSublevel u v β₀ r 0 := by
  refine ⟨fun x hx ↦ ?_, fun x hx ↦ ?_⟩
  · calc v x ≤ u x - (2 : ℕ) * β₀ * r := hx
      _ = u x - β₀ * r - β₀ * r := by push_cast; ring
      _ ≤ (u x - r * u x) + r * ρ x - β₀ * r := by
          have h1 : -(β₀ * r) ≤ r * ρ x := by
            linarith [mul_le_mul_of_nonneg_left (hρ_lo x) hr0.le]
          have h2 : r * u x ≤ 0 := mul_nonpos_of_nonneg_of_nonpos hr0.le (hu_hi x)
          linarith
      _ = r * ρ x + (1 - r) * u x - β₀ * r := by ring
  · change v x ≤ u x - (0 : ℕ) * β₀ * r
    norm_num
    change v x ≤ r * ρ x + (1 - r) * u x - β₀ * r at hx
    have h1 : -(β₀ * r) ≤ r * u x := by
      linarith [mul_le_mul_of_nonneg_left (hu_lo x) hr0.le]
    have h2 : r * ρ x ≤ 0 := mul_nonpos_of_nonneg_of_nonpos hr0.le (hρ_hi x)
    have h3 : (1 - r) * u x = u x - r * u x := by ring
    linarith

end KolodziejSetup

/-! ### Part 2: Smooth Cutoff Density Modification and Norm Bounds -/

section SmoothedDensity

variable {E M : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] [FiniteDimensional ℂ E]
  [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℂ, E) ∞ M]
  [MeasurableSpace M] [BorelSpace M] [CompactSpace M] [T2Space M]

omit [T2Space M] in
/-- Equation `\label{eqn:Kol 1}`: if $\int_{\{v < u\}} (e^f + e^h)\,d\mu_\omega \le V_\omega$ and
$\int_M |e^f - e^h|\,d\mu_\omega \le \frac{1}{5} V_\omega$, then
$\int_{\{v < u\}} e^h\,d\mu_\omega \le \frac{3}{5} V_\omega$. -/
theorem integral_exp_sublevel0_le {«ω» : SmoothTwoForm 𝓘(ℝ, E) M} (hω : «ω».IsKahler E)
    (u v f h : C^∞⟮𝓘(ℝ, E), M; 𝓘(ℝ, ℝ), ℝ⟯)
    (hhalf : ∫ x in {y : M | v y < u y},
      (Real.exp (f x) + Real.exp (h x)) ∂hω.kahlerVolMeasure ≤
        (hω.kahlerVolMeasure Set.univ).toReal)
    (hl1 : ∫ x, |Real.exp (f x) - Real.exp (h x)| ∂hω.kahlerVolMeasure ≤
      (1 / 5 : ℝ) * (hω.kahlerVolMeasure Set.univ).toReal) :
    ∫ x in {y : M | v y < u y}, Real.exp (h x) ∂hω.kahlerVolMeasure ≤
      (3 / 5 : ℝ) * (hω.kahlerVolMeasure Set.univ).toReal := by
  let _ : IsFiniteMeasure hω.kahlerVolMeasure := hω.isFiniteMeasure_kahlerVolMeasure
  let E₀ : Set M := {y : M | v y < u y}
  have hE₀_meas : MeasurableSet E₀ :=
    (isOpen_lt v.contMDiff.continuous u.contMDiff.continuous).measurableSet
  have hf_int : Integrable (fun x : M ↦ Real.exp (f x)) hω.kahlerVolMeasure :=
    (Real.continuous_exp.comp f.contMDiff.continuous).integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)
  have hh_int : Integrable (fun x : M ↦ Real.exp (h x)) hω.kahlerVolMeasure :=
    (Real.continuous_exp.comp h.contMDiff.continuous).integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)
  have hdiff_int : Integrable (fun x : M ↦ |Real.exp (f x) - Real.exp (h x)|) hω.kahlerVolMeasure :=
    ((Real.continuous_exp.comp f.contMDiff.continuous).sub
      (Real.continuous_exp.comp h.contMDiff.continuous)).abs.integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)
  have hsplit : 2 * ∫ x in E₀, Real.exp (h x) ∂hω.kahlerVolMeasure ≤
      (∫ x in E₀, (Real.exp (f x) + Real.exp (h x)) ∂hω.kahlerVolMeasure) +
        ∫ x in E₀, |Real.exp (f x) - Real.exp (h x)| ∂hω.kahlerVolMeasure := by
    rw [integral_add hf_int.integrableOn hh_int.integrableOn]
    have h1 : (∫ x in E₀, Real.exp (h x) ∂hω.kahlerVolMeasure) ≤
        (∫ x in E₀, Real.exp (f x) ∂hω.kahlerVolMeasure) +
          ∫ x in E₀, |Real.exp (f x) - Real.exp (h x)| ∂hω.kahlerVolMeasure := by
      rw [← integral_add hf_int.integrableOn hdiff_int.integrableOn]
      refine setIntegral_mono_on hh_int.integrableOn
        (hf_int.add hdiff_int).integrableOn hE₀_meas fun x _ ↦ ?_
      have habs : Real.exp (h x) - Real.exp (f x) ≤ |Real.exp (f x) - Real.exp (h x)| := by
        rw [abs_sub_comm]; exact le_abs_self _
      linarith
    linarith
  have hE₀_le : ∫ x in E₀, |Real.exp (f x) - Real.exp (h x)| ∂hω.kahlerVolMeasure ≤
      ∫ x, |Real.exp (f x) - Real.exp (h x)| ∂hω.kahlerVolMeasure :=
    setIntegral_le_integral hdiff_int (ae_of_all _ fun x ↦ abs_nonneg _)
  linarith

omit [T2Space M] in
/-- Smooth positive density modification $e^{\tilde h} = \frac{3}{2} \tau e^h + c (1 - \tau) e^h$
(`main.tex` lines 356–359) using Demailly's smooth step cutoff `TauCeti.regStep`, matching
$\frac{3}{2} e^h$ uniformly on $\{x \in M \mid r \le u(x) - v(x)\}$. -/
theorem exists_kolodziej_smoothed_density [Nonempty M]
    {«ω» : SmoothTwoForm 𝓘(ℝ, E) M} (hω : «ω».IsKahler E)
    (u v h : C^∞⟮𝓘(ℝ, E), M; 𝓘(ℝ, ℝ), ℝ⟯) {r : ℝ} (hr0 : 0 < r)
    (hh_int : ∫ x, Real.exp (h x) ∂hω.kahlerVolMeasure =
      (hω.kahlerVolMeasure Set.univ).toReal)
    (hE₀_le : ∫ x in {y : M | v y < u y}, Real.exp (h x) ∂hω.kahlerVolMeasure ≤
      (3 / 5 : ℝ) * (hω.kahlerVolMeasure Set.univ).toReal) :
    ∃ h_tilde : C^∞⟮𝓘(ℝ, E), M; 𝓘(ℝ, ℝ), ℝ⟯,
      (∀ x : M, (1 / 20 : ℝ) * Real.exp (h x) ≤ Real.exp (h_tilde x)) ∧
      (∀ x : M, Real.exp (h_tilde x) ≤ 3 * Real.exp (h x)) ∧
      (∀ x : M, r ≤ u x - v x → Real.exp (h_tilde x) = (3 / 2 : ℝ) * Real.exp (h x)) ∧
      ∫ x, Real.exp (h_tilde x) ∂hω.kahlerVolMeasure = (hω.kahlerVolMeasure Set.univ).toReal := by
  let _ : IsFiniteMeasure hω.kahlerVolMeasure := hω.isFiniteMeasure_kahlerVolMeasure
  let _ : Measure.IsOpenPosMeasure hω.kahlerVolMeasure := hω.isOpenPosMeasure_kahlerVolMeasure
  set Vω : ℝ := (hω.kahlerVolMeasure Set.univ).toReal
  let E₀ : Set M := {y : M | v y < u y}
  have hE₀_meas : MeasurableSet E₀ :=
    (isOpen_lt v.contMDiff.continuous u.contMDiff.continuous).measurableSet
  have hE₀_eq : E₀ = {x : M | 0 < u x - v x} := by
    ext x; simp [E₀, sub_pos]
  have heh_cont : Continuous (fun x : M ↦ Real.exp (h x)) :=
    Real.continuous_exp.comp h.contMDiff.continuous
  have heh_int : Integrable (fun x : M ↦ Real.exp (h x)) hω.kahlerVolMeasure :=
    heh_cont.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have hVω_pos : 0 < Vω :=
    ENNReal.toReal_pos hω.kahlerVolMeasure_univ_pos.ne' (measure_ne_top _ _)
  let δ_m : ℕ → ℝ := fun m ↦ min (r / 4) (1 / (2 * ((m : ℝ) + 1)))
  have hδm_pos : ∀ m : ℕ, 0 < δ_m m := fun _ ↦ lt_min (by positivity) (by positivity)
  let τ : ℕ → M → ℝ := fun m x ↦ regStep (δ_m m) (u x - v x - δ_m m)
  have hτ_cd : ∀ m : ℕ, ContDiff ℝ ∞ (fun t : ℝ ↦ regStep (δ_m m) (t - δ_m m)) := fun m ↦
    (contDiff_regStep _).comp (contDiff_id.sub contDiff_const)
  have hτ_cont : ∀ m : ℕ, Continuous (τ m) := fun m ↦
    (hτ_cd m).continuous.comp (u.contMDiff.continuous.sub v.contMDiff.continuous)
  have hτ_mem : ∀ m : ℕ, ∀ x : M, τ m x ∈ Set.Icc (0 : ℝ) 1 := fun m x ↦
    regStep_mem_Icc _ _
  have hτ_gap : ∀ m : ℕ, ∀ x : M, r ≤ u x - v x → τ m x = 1 := fun m x hgap ↦ by
    refine regStep_eq_one_of_ge (hδm_pos m) ?_
    have h1 : δ_m m ≤ r / 4 := min_le_left _ _
    change δ_m m ≤ u x - v x - δ_m m
    linarith
  have hlim : Tendsto
      (fun m : ℕ ↦ ∫ x, τ m x * Real.exp (h x) ∂hω.kahlerVolMeasure)
      atTop (𝓝 (∫ x in E₀, Real.exp (h x) ∂hω.kahlerVolMeasure)) := by
    rw [← integral_indicator hE₀_meas]
    refine tendsto_integral_filter_of_dominated_convergence (fun x : M ↦ Real.exp (h x))
      (Filter.Eventually.of_forall fun m ↦
        ((hτ_cont m).mul heh_cont).aestronglyMeasurable)
      (Filter.Eventually.of_forall fun m ↦ ae_of_all _ fun x ↦ ?_)
      heh_int (ae_of_all _ fun x ↦ ?_)
    · rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (hτ_mem m x).1 (Real.exp_nonneg _))]
      exact mul_le_of_le_one_left (Real.exp_nonneg _) (hτ_mem m x).2
    · by_cases hx : x ∈ E₀
      · rw [indicator_of_mem hx]
        rw [hE₀_eq] at hx
        have hpos : 0 < u x - v x := hx
        have ht : Tendsto (fun m : ℕ ↦ (1 : ℝ) / ((m : ℝ) + 1)) atTop (𝓝 0) :=
          tendsto_one_div_add_atTop_nhds_zero_nat
        have hev : ∀ᶠ m : ℕ in atTop, τ m x * Real.exp (h x) = Real.exp (h x) := by
          filter_upwards [ht.eventually (gt_mem_nhds hpos)] with m hm
          have hone : τ m x = 1 := by
            refine regStep_eq_one_of_ge (hδm_pos m) ?_
            have h1 : δ_m m ≤ 1 / (2 * ((m : ℝ) + 1)) := min_le_right _ _
            have hm_pos : (0 : ℝ) < (m : ℝ) + 1 := by positivity
            have h2 : 1 / (2 * ((m : ℝ) + 1)) + 1 / (2 * ((m : ℝ) + 1)) =
                1 / ((m : ℝ) + 1) := by field_simp; ring
            change δ_m m ≤ u x - v x - δ_m m
            linarith
          rw [hone, one_mul]
        exact tendsto_const_nhds.congr' (hev.mono fun _ h1 ↦ h1.symm)
      · rw [indicator_of_notMem hx]
        rw [hE₀_eq] at hx
        have hle0 : u x - v x ≤ 0 := le_of_not_gt hx
        have hzero : ∀ m : ℕ, τ m x = 0 := fun m ↦ by
          refine regStep_eq_zero_of_le_neg (hδm_pos m) ?_
          linarith
        simp_rw [hzero, zero_mul]
        exact tendsto_const_nhds
  have hlt_bound : ∫ x in E₀, Real.exp (h x) ∂hω.kahlerVolMeasure < (19 / 30 : ℝ) * Vω := by
    linarith [hE₀_le, hVω_pos]
  obtain ⟨m, hm⟩ := (hlim.eventually (gt_mem_nhds hlt_bound)).exists
  set I₁ : ℝ := ∫ x, τ m x * Real.exp (h x) ∂hω.kahlerVolMeasure
  set I₂ : ℝ := ∫ x, (1 - τ m x) * Real.exp (h x) ∂hω.kahlerVolMeasure
  have hI₁_int : Integrable (fun x : M ↦ τ m x * Real.exp (h x)) hω.kahlerVolMeasure :=
    ((hτ_cont m).mul heh_cont).integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)
  have hI₂_int : Integrable (fun x : M ↦ (1 - τ m x) * Real.exp (h x)) hω.kahlerVolMeasure :=
    ((continuous_const.sub (hτ_cont m)).mul heh_cont).integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)
  have hI₁_nn : 0 ≤ I₁ :=
    integral_nonneg fun x ↦ mul_nonneg (hτ_mem m x).1 (Real.exp_nonneg _)
  have hI₁_le : I₁ ≤ (19 / 30 : ℝ) * Vω := hm.le
  have hI_sum : I₁ + I₂ = Vω := by
    dsimp only [I₁, I₂]
    rw [← integral_add hI₁_int hI₂_int, ← hh_int]
    refine integral_congr_ae (ae_of_all _ fun x ↦ ?_)
    ring
  have hI₂_ge : (11 / 30 : ℝ) * Vω ≤ I₂ := by linarith
  have hI₂_pos : 0 < I₂ := by linarith
  have hI₂_le : I₂ ≤ Vω := by linarith
  set c : ℝ := (Vω - (3 / 2 : ℝ) * I₁) / I₂
  have hc_ge : (1 / 20 : ℝ) ≤ c := by
    have hnum : (1 / 20 : ℝ) * Vω ≤ Vω - (3 / 2 : ℝ) * I₁ := by linarith
    dsimp only [c]
    rw [le_div_iff₀ hI₂_pos]
    nlinarith
  have hc_le : c ≤ 3 := by
    have hnum : Vω - (3 / 2 : ℝ) * I₁ ≤ Vω := by linarith
    dsimp only [c]
    rw [div_le_iff₀ hI₂_pos]
    linarith
  let w : M → ℝ := fun x ↦ (3 / 2 : ℝ) * τ m x + c * (1 - τ m x)
  have hw_lo : ∀ x : M, (1 / 20 : ℝ) ≤ w x := fun x ↦ by
    have h0 := (hτ_mem m x).1
    have h1 := (hτ_mem m x).2
    dsimp only [w]
    nlinarith
  have hw_hi : ∀ x : M, w x ≤ 3 := fun x ↦ by
    have h0 := (hτ_mem m x).1
    have h1 := (hτ_mem m x).2
    dsimp only [w]
    nlinarith
  have hw_cd : ContMDiff 𝓘(ℝ, E) 𝓘(ℝ, ℝ) ∞ w := by
    have hτ_md : ContMDiff 𝓘(ℝ, E) 𝓘(ℝ, ℝ) ∞ (τ m) :=
      (hτ_cd m).contMDiff.comp (u.contMDiff.sub v.contMDiff)
    exact (contMDiff_const.mul hτ_md).add (contMDiff_const.mul (contMDiff_const.sub hτ_md))
  have hlogw_cd : ContMDiff 𝓘(ℝ, E) 𝓘(ℝ, ℝ) ∞ (fun x : M ↦ Real.log (w x)) := fun x ↦
    (Real.contDiffAt_log.mpr (by linarith [hw_lo x] : w x ≠ 0)).contMDiffAt.comp x (hw_cd x)
  let h_tilde : C^∞⟮𝓘(ℝ, E), M; 𝓘(ℝ, ℝ), ℝ⟯ :=
    ⟨fun x ↦ h x + Real.log (w x), h.contMDiff.add hlogw_cd⟩
  have hexp_h_tilde : ∀ x : M, Real.exp (h_tilde x) = w x * Real.exp (h x) := fun x ↦ by
    change Real.exp (h x + Real.log (w x)) = w x * Real.exp (h x)
    rw [Real.exp_add, Real.exp_log (by linarith [hw_lo x]), mul_comm]
  refine ⟨h_tilde, fun x ↦ ?_, fun x ↦ ?_, fun x hgap ↦ ?_, ?_⟩
  · rw [hexp_h_tilde x]
    exact mul_le_mul_of_nonneg_right (hw_lo x) (Real.exp_nonneg _)
  · rw [hexp_h_tilde x]
    exact mul_le_mul_of_nonneg_right (hw_hi x) (Real.exp_nonneg _)
  · rw [hexp_h_tilde x]
    simp only [w, hτ_gap m x hgap, sub_self, mul_one, mul_zero, add_zero]
  · simp_rw [hexp_h_tilde]
    have heq : (∫ x, w x * Real.exp (h x) ∂hω.kahlerVolMeasure) =
        (3 / 2 : ℝ) * I₁ + c * I₂ := by
      dsimp only [I₁, I₂]
      rw [← integral_const_mul, ← integral_const_mul,
        ← integral_add (hI₁_int.const_mul _) (hI₂_int.const_mul _)]
      refine integral_congr_ae (ae_of_all _ fun x ↦ ?_)
      dsimp only [w]; ring
    rw [heq]
    dsimp only [c]
    rw [div_mul_cancel₀ _ hI₂_pos.ne']
    ring

omit [T2Space M] in
/-- Case I Orlicz norm bound `l1LogLPNorm p1 (exp ∘ h_tilde) ≤ 3 ^ (p1 + 1) * K` when
`0 ≤ exp ∘ h_tilde ≤ 3 * exp ∘ h`. -/
theorem l1LogLPNorm_exp_smoothed_le {«ω» : SmoothTwoForm 𝓘(ℝ, E) M} (hω : «ω».IsKahler E)
    {p1 K : ℝ} (hp1 : 0 ≤ p1) (h h_tilde : C^∞⟮𝓘(ℝ, E), M; 𝓘(ℝ, ℝ), ℝ⟯)
    (hle : ∀ x : M, Real.exp (h_tilde x) ≤ 3 * Real.exp (h x))
    (hK : l1LogLPNorm p1 (fun x ↦ Real.exp (h x)) hω.kahlerVolMeasure ≤ K) :
    l1LogLPNorm p1 (fun x ↦ Real.exp (h_tilde x)) hω.kahlerVolMeasure ≤ 3 ^ (p1 + 1) * K := by
  let _ : IsFiniteMeasure hω.kahlerVolMeasure := hω.isFiniteMeasure_kahlerVolMeasure
  have hexp_h_cont : Continuous (fun x : M ↦ Real.exp (h x)) :=
    Real.continuous_exp.comp h.contMDiff.continuous
  have hexp_h_tilde_cont : Continuous (fun x : M ↦ Real.exp (h_tilde x)) :=
    Real.continuous_exp.comp h_tilde.contMDiff.continuous
  have hlog_h_cont : Continuous (fun x : M ↦ Real.log (Real.exp 1 + |Real.exp (h x)|)) :=
    continuous_iff_continuousAt.mpr fun x ↦
      (Real.continuousAt_log (by positivity)).comp
        (continuous_const.add hexp_h_cont.abs).continuousAt
  have hlog_h_tilde_cont :
      Continuous (fun x : M ↦ Real.log (Real.exp 1 + |Real.exp (h_tilde x)|)) :=
    continuous_iff_continuousAt.mpr fun x ↦
      (Real.continuousAt_log (by positivity)).comp
        (continuous_const.add hexp_h_tilde_cont.abs).continuousAt
  have hint_lhs : Integrable
      (fun x : M ↦ |Real.exp (h_tilde x)| * (Real.log (Real.exp 1 + |Real.exp (h_tilde x)|)) ^ p1)
      hω.kahlerVolMeasure :=
    (hexp_h_tilde_cont.abs.mul (hlog_h_tilde_cont.rpow_const fun x ↦
      Or.inl (ne_of_gt (Real.log_pos (by
        have := Real.add_one_le_exp (1 : ℝ); have := abs_nonneg (Real.exp (h_tilde x))
        linarith))))).integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)
  have hint_rhs : Integrable
      (fun x : M ↦ 3 ^ (p1 + 1) *
        (|Real.exp (h x)| * (Real.log (Real.exp 1 + |Real.exp (h x)|)) ^ p1))
      hω.kahlerVolMeasure :=
    ((hexp_h_cont.abs.mul (hlog_h_cont.rpow_const fun x ↦
      Or.inl (ne_of_gt (Real.log_pos (by
        have := Real.add_one_le_exp (1 : ℝ); have := abs_nonneg (Real.exp (h x))
        linarith))))).const_mul _).integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)
  have hlog3_le2 : Real.log 3 ≤ 2 := by
    rw [Real.log_le_iff_le_exp (by norm_num)]
    have he2 : (2 : ℝ) ≤ Real.exp 1 := by linarith [Real.add_one_le_exp (1 : ℝ)]
    have hexp2 : Real.exp 2 = Real.exp 1 * Real.exp 1 := by
      rw [show (2 : ℝ) = 1 + 1 by norm_num, Real.exp_add]
    nlinarith
  have hint_mono :
      l1LogLPNorm p1 (fun x ↦ Real.exp (h_tilde x)) hω.kahlerVolMeasure ≤
        3 ^ (p1 + 1) * l1LogLPNorm p1 (fun x ↦ Real.exp (h x)) hω.kahlerVolMeasure := by
    rw [l1LogLPNorm_def, l1LogLPNorm_def]
    rw [← integral_const_mul]
    refine integral_mono hint_lhs hint_rhs fun x ↦ ?_
    have hy : 0 ≤ Real.exp (h x) := Real.exp_nonneg _
    have hy_tilde : 0 ≤ Real.exp (h_tilde x) := Real.exp_nonneg _
    rw [abs_of_nonneg hy, abs_of_nonneg hy_tilde]
    have hlog_ge1 : 1 ≤ Real.log (Real.exp 1 + Real.exp (h x)) := by
      calc (1 : ℝ) = Real.log (Real.exp 1) := (Real.log_exp 1).symm
        _ ≤ Real.log (Real.exp 1 + Real.exp (h x)) :=
            Real.log_le_log (Real.exp_pos 1) (le_add_of_nonneg_right hy)
    have hlog_le : Real.log (Real.exp 1 + Real.exp (h_tilde x)) ≤
        3 * Real.log (Real.exp 1 + Real.exp (h x)) := by
      have harg : Real.exp 1 + Real.exp (h_tilde x) ≤ 3 * (Real.exp 1 + Real.exp (h x)) := by
        linarith [hle x, Real.exp_pos 1]
      calc Real.log (Real.exp 1 + Real.exp (h_tilde x))
          ≤ Real.log (3 * (Real.exp 1 + Real.exp (h x))) :=
              Real.log_le_log (by positivity) harg
        _ = Real.log 3 + Real.log (Real.exp 1 + Real.exp (h x)) :=
              Real.log_mul (by norm_num) (by positivity)
        _ ≤ 2 * Real.log (Real.exp 1 + Real.exp (h x)) +
              Real.log (Real.exp 1 + Real.exp (h x)) := by linarith
        _ = 3 * Real.log (Real.exp 1 + Real.exp (h x)) := by ring
    have hrpow_le : (Real.log (Real.exp 1 + Real.exp (h_tilde x))) ^ p1 ≤
        3 ^ p1 * (Real.log (Real.exp 1 + Real.exp (h x))) ^ p1 := by
      calc (Real.log (Real.exp 1 + Real.exp (h_tilde x))) ^ p1
          ≤ (3 * Real.log (Real.exp 1 + Real.exp (h x))) ^ p1 :=
              Real.rpow_le_rpow (Real.log_nonneg (by linarith [Real.add_one_le_exp (1 : ℝ)]))
                hlog_le hp1
        _ = 3 ^ p1 * (Real.log (Real.exp 1 + Real.exp (h x))) ^ p1 :=
              Real.mul_rpow (by norm_num) (by linarith)
    calc Real.exp (h_tilde x) * (Real.log (Real.exp 1 + Real.exp (h_tilde x))) ^ p1
        ≤ (3 * Real.exp (h x)) *
            (3 ^ p1 * (Real.log (Real.exp 1 + Real.exp (h x))) ^ p1) :=
          mul_le_mul (hle x) hrpow_le
            (Real.rpow_nonneg (Real.log_nonneg (by
              linarith [Real.add_one_le_exp (1 : ℝ), Real.exp_nonneg (h_tilde x)])) _)
            (by positivity)
      _ = (3 ^ p1 * 3) * (Real.exp (h x) * (Real.log (Real.exp 1 + Real.exp (h x))) ^ p1) := by
          ring
      _ = 3 ^ (p1 + 1) * (Real.exp (h x) * (Real.log (Real.exp 1 + Real.exp (h x))) ^ p1) := by
          rw [Real.rpow_add (by norm_num), Real.rpow_one]
  exact hint_mono.trans (mul_le_mul_of_nonneg_left hK (by positivity))

omit [T2Space M] in
/-- Cases II and III $L^p$ norm bound `lpDensityNorm p (exp ∘ h_tilde) ≤ 3 * K` when
`0 ≤ exp ∘ h_tilde ≤ 3 * exp ∘ h`. -/
theorem lpDensityNorm_exp_smoothed_le {«ω» : SmoothTwoForm 𝓘(ℝ, E) M} (hω : «ω».IsKahler E)
    {p K : ℝ} (hp : 0 < p) (h h_tilde : C^∞⟮𝓘(ℝ, E), M; 𝓘(ℝ, ℝ), ℝ⟯)
    (hle : ∀ x : M, Real.exp (h_tilde x) ≤ 3 * Real.exp (h x))
    (hK : lpDensityNorm p (fun x ↦ Real.exp (h x)) hω.kahlerVolMeasure ≤ K) :
    lpDensityNorm p (fun x ↦ Real.exp (h_tilde x)) hω.kahlerVolMeasure ≤ 3 * K := by
  let _ : IsFiniteMeasure hω.kahlerVolMeasure := hω.isFiniteMeasure_kahlerVolMeasure
  have hexp_h_cont : Continuous (fun x : M ↦ Real.exp (h x)) :=
    Real.continuous_exp.comp h.contMDiff.continuous
  have hexp_h_tilde_cont : Continuous (fun x : M ↦ Real.exp (h_tilde x)) :=
    Real.continuous_exp.comp h_tilde.contMDiff.continuous
  have hint_lhs : Integrable (fun x : M ↦ |Real.exp (h_tilde x)| ^ p) hω.kahlerVolMeasure :=
    (hexp_h_tilde_cont.abs.rpow_const fun _ ↦ Or.inr hp.le).integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)
  have hint_rhs : Integrable (fun x : M ↦ 3 ^ p * |Real.exp (h x)| ^ p) hω.kahlerVolMeasure :=
    ((hexp_h_cont.abs.rpow_const fun _ ↦ Or.inr hp.le).const_mul _).integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)
  have hint_le : ∫ x, |Real.exp (h_tilde x)| ^ p ∂hω.kahlerVolMeasure ≤
      3 ^ p * ∫ x, |Real.exp (h x)| ^ p ∂hω.kahlerVolMeasure := by
    rw [← integral_const_mul]
    refine integral_mono hint_lhs hint_rhs fun x ↦ ?_
    have hy : 0 ≤ Real.exp (h x) := Real.exp_nonneg _
    have hy_tilde : 0 ≤ Real.exp (h_tilde x) := Real.exp_nonneg _
    rw [abs_of_nonneg hy, abs_of_nonneg hy_tilde]
    calc Real.exp (h_tilde x) ^ p ≤ (3 * Real.exp (h x)) ^ p :=
          Real.rpow_le_rpow hy_tilde (hle x) hp.le
      _ = 3 ^ p * Real.exp (h x) ^ p :=
          Real.mul_rpow (by norm_num) hy
  have hnorm_le : lpDensityNorm p (fun x ↦ Real.exp (h_tilde x)) hω.kahlerVolMeasure ≤
      3 * lpDensityNorm p (fun x ↦ Real.exp (h x)) hω.kahlerVolMeasure := by
    rw [lpDensityNorm_def, lpDensityNorm_def]
    have h1 : (∫ x, |Real.exp (h_tilde x)| ^ p ∂hω.kahlerVolMeasure) ^ ((1 : ℝ) / p) ≤
        (3 ^ p * ∫ x, |Real.exp (h x)| ^ p ∂hω.kahlerVolMeasure) ^ ((1 : ℝ) / p) :=
      Real.rpow_le_rpow (integral_nonneg fun _ ↦ Real.rpow_nonneg (abs_nonneg _) _)
        hint_le (by positivity)
    rw [Real.mul_rpow (by positivity)
      (integral_nonneg fun _ ↦ Real.rpow_nonneg (abs_nonneg _) _),
      ← Real.rpow_mul (by norm_num), mul_one_div_cancel hp.ne', Real.rpow_one] at h1
    exact h1
  exact hnorm_le.trans (mul_le_mul_of_nonneg_left hK (by norm_num))

end SmoothedDensity

/-! ### Part 3: Lemma 1 -/

section LemmaKolodziej

variable {E M : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] [FiniteDimensional ℂ E]
  [TopologicalSpace M] [ChartedSpace E M] [IsManifold 𝓘(ℂ, E) ∞ M]
  [MeasurableSpace M] [BorelSpace M] [CompactSpace M] [T2Space M]

omit [T2Space M] in
/-- Defect set integral estimate `\label{eqn:G estimate}` (`main.tex` line 398):
for $0 < r$ and $\int_M |e^f - e^h|\,d\mu_\omega \le \gamma r^{n+3}$,
$\int_G e^h\,d\mu_\omega \le \gamma r^{n+1}$. -/
theorem integral_exp_kolodziejBadDensitySet_le {«ω» : SmoothTwoForm 𝓘(ℝ, E) M} (hω : «ω».IsKahler E)
    {n : ℕ} {γ r : ℝ} (hr0 : 0 < r)
    (f h : C^∞⟮𝓘(ℝ, E), M; 𝓘(ℝ, ℝ), ℝ⟯)
    (hl1 : ∫ x, |Real.exp (f x) - Real.exp (h x)| ∂hω.kahlerVolMeasure ≤ γ * r ^ (n + 3)) :
    ∫ x in kolodziejBadDensitySet f h r, Real.exp (h x) ∂hω.kahlerVolMeasure ≤
      γ * r ^ (n + 1) := by
  let _ : IsFiniteMeasure hω.kahlerVolMeasure := hω.isFiniteMeasure_kahlerVolMeasure
  let G := kolodziejBadDensitySet f h r
  have hG_meas : MeasurableSet G := measurableSet_kolodziejBadDensitySet f h r
  have hf_int : Integrable (fun x : M ↦ Real.exp (f x)) hω.kahlerVolMeasure :=
    (Real.continuous_exp.comp f.contMDiff.continuous).integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)
  have hh_int : Integrable (fun x : M ↦ Real.exp (h x)) hω.kahlerVolMeasure :=
    (Real.continuous_exp.comp h.contMDiff.continuous).integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)
  have hdiff_int : Integrable (fun x : M ↦ |Real.exp (f x) - Real.exp (h x)|) hω.kahlerVolMeasure :=
    ((Real.continuous_exp.comp f.contMDiff.continuous).sub
      (Real.continuous_exp.comp h.contMDiff.continuous)).abs.integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)
  have hr2_pos : 0 < r ^ 2 := sq_pos_of_pos hr0
  have hr2_int : r ^ 2 * ∫ x in G, Real.exp (h x) ∂hω.kahlerVolMeasure ≤
      ∫ x in G, |Real.exp (f x) - Real.exp (h x)| ∂hω.kahlerVolMeasure := by
    rw [← integral_const_mul]
    refine setIntegral_mono_on (hh_int.const_mul _).integrableOn
      hdiff_int.integrableOn hG_meas fun x hx ↦ ?_
    change Real.exp (f x) ≤ (1 - r ^ 2) * Real.exp (h x) at hx
    have habs : Real.exp (h x) - Real.exp (f x) ≤ |Real.exp (f x) - Real.exp (h x)| := by
      rw [abs_sub_comm]; exact le_abs_self _
    nlinarith
  have hG_le_univ : ∫ x in G, |Real.exp (f x) - Real.exp (h x)| ∂hω.kahlerVolMeasure ≤
      ∫ x, |Real.exp (f x) - Real.exp (h x)| ∂hω.kahlerVolMeasure :=
    setIntegral_le_integral hdiff_int (ae_of_all _ fun _ ↦ abs_nonneg _)
  have hpow_eq : r ^ (n + 3) = r ^ 2 * r ^ (n + 1) := by
    rw [← pow_add]; congr 1; omega
  have hcomb : r ^ 2 * ∫ x in G, Real.exp (h x) ∂hω.kahlerVolMeasure ≤
      r ^ 2 * (γ * r ^ (n + 1)) := by
    calc r ^ 2 * ∫ x in G, Real.exp (h x) ∂hω.kahlerVolMeasure
        ≤ ∫ x, |Real.exp (f x) - Real.exp (h x)| ∂hω.kahlerVolMeasure :=
            hr2_int.trans hG_le_univ
      _ ≤ γ * r ^ (n + 3) := hl1
      _ = r ^ 2 * (γ * r ^ (n + 1)) := by rw [hpow_eq]; ring
  exact le_of_mul_le_mul_left hcomb hr2_pos

/-- **Lemma 1**: on a compact connected Kähler manifold `(M, ω)` of
complex dimension `n`, given `1 ≤ k ≤ n`, closed `J_M`-invariant nonnegative `χ`, `t ∈ (0, 1]`,
smooth admissible solutions `u_t, v_t` of `(ω_t + i∂∂̄ u_t)^k ∧ ω^{n-k} = c_t e^f ω^n` and
`(ω_t + i∂∂̄ v_t)^k ∧ ω^{n-k} = c_t e^h ω^n` normalized by `-\beta_0 \le u_t \le 0` and
`\int_{\{v_t \le u_t\}} (e^f + e^h)\,d\mu_\omega \le V_\omega`, together with a smoothed auxiliary
solution `ρ` solving `(\omega_t + i∂∂̄ ρ)^k ∧ ω^{n-k} = c_t e^{\tilde h} ω^n` with
`-\beta_0 \le ρ \le 0`, we have
$$\int_{E_2} e^h \, d\mu_\omega \le C_0 \gamma r^n$$
whenever `0 < r ≤ min (1 / 2) (kolodziejB0 k)` and
`\|e^f - e^h\|_{L^1(\mu_\omega)} \le \gamma r^{n+3}`. -/
theorem kolodziej_sublevel_exp_integral_bound [Nonempty M]
    {«ω» : SmoothTwoForm 𝓘(ℝ, E) M} (hω : «ω».IsKahler E)
    {n k : ℕ} (hn : Module.finrank ℂ E = n) (hk1 : 1 ≤ k) (hkn : k ≤ n)
    {χ : SmoothTwoForm 𝓘(ℝ, E) M} (hχ_closed : χ.IsClosed)
    (hχ_inv : χ.Invariant (SmoothAlmostComplexStructure.ofComplexManifold E M))
    (hχ_nn : ∀ y v, 0 ≤ χ.eval₂ y v (SmoothAlmostComplexStructure.ofComplexManifold E M y v))
    {t : ℝ} (ht0 : 0 < t)
    {β₀ γ r : ℝ} (hr0 : 0 < r) (hr_half : r ≤ 1 / 2) (hr_b0 : r ≤ kolodziejB0 k)
    (u v ρ f h h_tilde : C^∞⟮𝓘(ℝ, E), M; 𝓘(ℝ, ℝ), ℝ⟯)
    (hu_sol : IsKHessianDensitySol hω hn χ t k u f)
    (hv_sol : IsKHessianDensitySol hω hn χ t k v h)
    (hρ_sol : IsKHessianDensitySol hω hn χ t k ρ h_tilde)
    (hu_lo : ∀ x : M, 1 - β₀ ≤ u x) (hu_hi : ∀ x : M, u x ≤ 0)
    (hρ_lo : ∀ x : M, -β₀ ≤ ρ x) (hρ_hi : ∀ x : M, ρ x ≤ 0)
    (hh_tilde_gap : ∀ x : M, r ≤ u x - v x → Real.exp (h_tilde x) = (3 / 2 : ℝ) * Real.exp (h x))
    (hl1 : ∫ x, |Real.exp (f x) - Real.exp (h x)| ∂hω.kahlerVolMeasure ≤ γ * r ^ (n + 3)) :
    ∫ x in kolodziejSublevel u v β₀ r 2, Real.exp (h x) ∂hω.kahlerVolMeasure ≤
      kolodziejConst k * γ * r ^ n := by
  let _ : IsFiniteMeasure hω.kahlerVolMeasure := hω.isFiniteMeasure_kahlerVolMeasure
  let _ : Measure.IsOpenPosMeasure hω.kahlerVolMeasure := hω.isOpenPosMeasure_kahlerVolMeasure
  have hk_pos : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.mpr hk1
  have hr_lt1 : r < 1 := by linarith
  have hct_pos : 0 < kHessianMass hω hn χ t k :=
    kHessianMass_pos hω hn hk1 hkn hχ_closed hχ_inv hχ_nn ht0
  set c_t : ℝ := kHessianMass hω hn χ t k
  set b₀ : ℝ := kolodziejB0 k
  have hb₀_pos : 0 < b₀ := kolodziejB0_pos hk1
  let ω_t := degeneratingForm χ «ω» t
  have hωt : ω_t.IsKahler E := isKahler_degeneratingForm hχ_closed hχ_inv hχ_nn hω ht0
  let w : C^∞⟮𝓘(ℝ, E), M; 𝓘(ℝ, ℝ), ℝ⟯ :=
    ⟨fun x ↦ r * ρ x + (1 - r) * u x,
      (contMDiff_const.mul ρ.contMDiff).add (contMDiff_const.mul u.contMDiff)⟩
  let w_shift : C^∞⟮𝓘(ℝ, E), M; 𝓘(ℝ, ℝ), ℝ⟯ :=
    ⟨fun x ↦ w x - β₀ * r, w.contMDiff.sub contMDiff_const⟩
  have hform_eq : ω_t.perturbedForm w_shift =
      (1 - r) • ω_t.perturbedForm u + r • ω_t.perturbedForm ρ := by
    have hshift : ω_t.perturbedForm w_shift = ω_t.perturbedForm w := by
      let c_const : C^∞⟮𝓘(ℝ, E), M; 𝓘(ℝ, ℝ), ℝ⟯ := ⟨fun _ ↦ β₀ * r, contMDiff_const⟩
      have hw_diff : w = w_shift + c_const := by
        ext x
        change w x = (w x - β₀ * r) + β₀ * r
        ring
      have hc_zero : realIDelDelBar E c_const = 0 := by
        change realIDelDelBar E (ContMDiffMap.const (β₀ * r)) = 0
        exact realIDelDelBar_const (β₀ * r)
      rw [hw_diff, SmoothTwoForm.perturbedForm_def, SmoothTwoForm.perturbedForm_def,
        map_add, hc_zero, add_zero]
    rw [hshift]
    have hw_lin : w = r • ρ + (1 - r) • u := rfl
    rw [hw_lin, SmoothTwoForm.perturbedForm_def, SmoothTwoForm.perturbedForm_def,
      SmoothTwoForm.perturbedForm_def, map_add, map_smul, map_smul]
    module
  have hcomb := isKPositive_and_rpow_convexCombo hω hn hk1 hkn hu_sol.1 hρ_sol.1
    ⟨hr0.le, hr_lt1.le⟩
  have hw_kpos : IsKPositive hω hn k (ω_t.perturbedForm w_shift) := by
    rw [hform_eq]; exact hcomb.1
  let E₂ := kolodziejSublevel u v β₀ r 2
  let Eset : Set M := {x : M | v x ≤ w_shift x}
  let G := kolodziejBadDensitySet f h r
  have hE₂_meas : MeasurableSet E₂ := measurableSet_kolodziejSublevel u v β₀ r 2
  have hEset_meas : MeasurableSet Eset :=
    (isClosed_le v.contMDiff.continuous w_shift.contMDiff.continuous).measurableSet
  have hG_meas : MeasurableSet G := measurableSet_kolodziejBadDensitySet f h r
  obtain ⟨hE₂_sub, _⟩ := kolodziejSublevel_subset_chain hr0
    (fun x ↦ by linarith [hu_lo x]) hu_hi hρ_lo hρ_hi
  have hE₂_sub' : E₂ ⊆ Eset := hE₂_sub
  -- Pointwise lower bound \label{eqn:new one} on Eset \ G
  have hpt_EsetG : ∀ x ∈ Eset \ G,
      c_t * (1 + b₀ * r) * Real.exp (h x) ≤
        wedgePowerRatio hω hn (ω_t.perturbedForm w_shift) k x := by
    intro x hx
    have hxE : x ∈ Eset := hx.1
    have hxG : x ∉ G := hx.2
    have hgap : r ≤ u x - v x := by
      change v x ≤ r * ρ x + (1 - r) * u x - β₀ * r at hxE
      have h1 := hu_lo x
      have h2 := hρ_hi x
      nlinarith
    have hfh : (1 - r ^ 2) * Real.exp (h x) ≤ Real.exp (f x) :=
      le_of_not_ge (show ¬ Real.exp (f x) ≤ (1 - r ^ 2) * Real.exp (h x) from hxG)
    have h1mr2_nn : 0 ≤ 1 - r ^ 2 := by nlinarith
    have hFu_ge : (c_t * (1 - r ^ 2) * Real.exp (h x)) ^ ((1 : ℝ) / (k : ℝ)) ≤
        wedgePowerRatio hω hn (ω_t.perturbedForm u) k x ^ ((1 : ℝ) / (k : ℝ)) := by
      rw [hu_sol.2 x]
      exact Real.rpow_le_rpow (by positivity)
        (by nlinarith [hct_pos, Real.exp_pos (h x)]) (by positivity)
    have hFρ_ge : (c_t * (3 / 2 : ℝ) * Real.exp (h x)) ^ ((1 : ℝ) / (k : ℝ)) ≤
        wedgePowerRatio hω hn (ω_t.perturbedForm ρ) k x ^ ((1 : ℝ) / (k : ℝ)) := by
      rw [hρ_sol.2 x, hh_tilde_gap x hgap]
      exact Real.rpow_le_rpow (by positivity)
        (by nlinarith [hct_pos, Real.exp_pos (h x)]) (by positivity)
    have hbase_nn : 0 ≤ (c_t * Real.exp (h x)) ^ ((1 : ℝ) / (k : ℝ)) :=
      Real.rpow_nonneg (by positivity) _
    have hFu_split :
        (c_t * (1 - r ^ 2) * Real.exp (h x)) ^ ((1 : ℝ) / (k : ℝ)) =
          (1 - r ^ 2) ^ ((1 : ℝ) / (k : ℝ)) *
            (c_t * Real.exp (h x)) ^ ((1 : ℝ) / (k : ℝ)) := by
      rw [show c_t * (1 - r ^ 2) * Real.exp (h x) = (1 - r ^ 2) * (c_t * Real.exp (h x)) by ring]
      exact Real.mul_rpow h1mr2_nn (by positivity)
    have hFρ_split :
        (c_t * (3 / 2 : ℝ) * Real.exp (h x)) ^ ((1 : ℝ) / (k : ℝ)) =
          (3 / 2 : ℝ) ^ ((1 : ℝ) / (k : ℝ)) *
            (c_t * Real.exp (h x)) ^ ((1 : ℝ) / (k : ℝ)) := by
      rw [show c_t * (3 / 2 : ℝ) * Real.exp (h x) = (3 / 2 : ℝ) * (c_t * Real.exp (h x)) by ring]
      exact Real.mul_rpow (by norm_num) (by positivity)
    have hrpow_comb := hcomb.2 x
    rw [← hform_eq] at hrpow_comb
    have hlin :
        ((1 - r) * (1 - r ^ 2) ^ ((1 : ℝ) / (k : ℝ)) +
          r * (3 / 2 : ℝ) ^ ((1 : ℝ) / (k : ℝ))) *
            (c_t * Real.exp (h x)) ^ ((1 : ℝ) / (k : ℝ)) ≤
          wedgePowerRatio hω hn (ω_t.perturbedForm w_shift) k x ^ ((1 : ℝ) / (k : ℝ)) := by
      calc ((1 - r) * (1 - r ^ 2) ^ ((1 : ℝ) / (k : ℝ)) +
            r * (3 / 2 : ℝ) ^ ((1 : ℝ) / (k : ℝ))) *
              (c_t * Real.exp (h x)) ^ ((1 : ℝ) / (k : ℝ))
          = (1 - r) * ((1 - r ^ 2) ^ ((1 : ℝ) / (k : ℝ)) *
              (c_t * Real.exp (h x)) ^ ((1 : ℝ) / (k : ℝ))) +
            r * ((3 / 2 : ℝ) ^ ((1 : ℝ) / (k : ℝ)) *
              (c_t * Real.exp (h x)) ^ ((1 : ℝ) / (k : ℝ))) := by ring
        _ = (1 - r) * (c_t * (1 - r ^ 2) * Real.exp (h x)) ^ ((1 : ℝ) / (k : ℝ)) +
            r * (c_t * (3 / 2 : ℝ) * Real.exp (h x)) ^ ((1 : ℝ) / (k : ℝ)) := by
              rw [hFu_split, hFρ_split]
        _ ≤ (1 - r) * wedgePowerRatio hω hn (ω_t.perturbedForm u) k x ^ ((1 : ℝ) / (k : ℝ)) +
            r * wedgePowerRatio hω hn (ω_t.perturbedForm ρ) k x ^ ((1 : ℝ) / (k : ℝ)) :=
              add_le_add (mul_le_mul_of_nonneg_left hFu_ge (by linarith))
                (mul_le_mul_of_nonneg_left hFρ_ge hr0.le)
        _ ≤ wedgePowerRatio hω hn (ω_t.perturbedForm w_shift) k x ^ ((1 : ℝ) / (k : ℝ)) :=
              hrpow_comb
    have hpow_k := pow_le_pow_left₀ (mul_nonneg (by positivity) hbase_nn) hlin k
    rw [mul_pow, ← Real.rpow_natCast ((c_t * Real.exp (h x)) ^ ((1 : ℝ) / (k : ℝ))) k,
      ← Real.rpow_mul (by positivity), one_div_mul_cancel hk_pos.ne', Real.rpow_one,
      ← Real.rpow_natCast (wedgePowerRatio hω hn (ω_t.perturbedForm w_shift) k x ^
        ((1 : ℝ) / (k : ℝ))) k,
      ← Real.rpow_mul (hw_kpos.2 x k (Finset.mem_Icc.mpr ⟨hk1, le_rfl⟩)).le,
      one_div_mul_cancel hk_pos.ne', Real.rpow_one] at hpow_k
    have halg := one_add_b0_mul_le_rpow_k hk1 hr0 hr_half hr_b0
    calc c_t * (1 + b₀ * r) * Real.exp (h x)
        = (1 + b₀ * r) * (c_t * Real.exp (h x)) := by ring
      _ ≤ ((1 - r) * (1 - r ^ 2) ^ ((1 : ℝ) / (k : ℝ)) +
            r * (3 / 2 : ℝ) ^ ((1 : ℝ) / (k : ℝ))) ^ k * (c_t * Real.exp (h x)) :=
          mul_le_mul_of_nonneg_right halg (by positivity)
      _ ≤ wedgePowerRatio hω hn (ω_t.perturbedForm w_shift) k x := hpow_k
  -- Apply smooth sublevel comparison principle on Eset = {v ≤ w_shift}
  have hcomp_int := integral_wedgePowerRatio_le_of_le hω hn hk1 hkn hωt.isClosed
    hv_sol.1 hw_kpos
  have heh_int : Integrable (fun x : M ↦ Real.exp (h x)) hω.kahlerVolMeasure :=
    (Real.continuous_exp.comp h.contMDiff.continuous).integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)
  have hFw_int : Integrable (wedgePowerRatio hω hn (ω_t.perturbedForm w_shift) k)
      hω.kahlerVolMeasure :=
    (contMDiff_wedgePowerRatio hω hn _ k).continuous.integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)
  have hFw_nn : ∀ x : M, 0 ≤ wedgePowerRatio hω hn (ω_t.perturbedForm w_shift) k x := fun x ↦
    (hw_kpos.2 x k (Finset.mem_Icc.mpr ⟨hk1, le_rfl⟩)).le
  have hlhs_ge : c_t * (1 + b₀ * r) * ∫ x in Eset \ G, Real.exp (h x) ∂hω.kahlerVolMeasure ≤
      ∫ x in Eset, wedgePowerRatio hω hn (ω_t.perturbedForm w_shift) k x ∂hω.kahlerVolMeasure := by
    calc c_t * (1 + b₀ * r) * ∫ x in Eset \ G, Real.exp (h x) ∂hω.kahlerVolMeasure
        = ∫ x in Eset \ G, c_t * (1 + b₀ * r) * Real.exp (h x) ∂hω.kahlerVolMeasure := by
            rw [← integral_const_mul]
      _ ≤ ∫ x in Eset \ G, wedgePowerRatio hω hn (ω_t.perturbedForm w_shift) k x
            ∂hω.kahlerVolMeasure :=
            setIntegral_mono_on (heh_int.const_mul _).integrableOn hFw_int.integrableOn
              (hEset_meas.diff hG_meas) hpt_EsetG
      _ ≤ ∫ x in Eset, wedgePowerRatio hω hn (ω_t.perturbedForm w_shift) k x
            ∂hω.kahlerVolMeasure :=
            setIntegral_mono_set hFw_int.integrableOn (ae_of_all _ hFw_nn)
              (Eventually.of_forall fun _ hx ↦ hx.1)
  have hrhs_eq :
      (∫ x in Eset, wedgePowerRatio hω hn (ω_t.perturbedForm v) k x ∂hω.kahlerVolMeasure) =
        c_t * (∫ x in Eset \ G, Real.exp (h x) ∂hω.kahlerVolMeasure) +
          c_t * (∫ x in Eset ∩ G, Real.exp (h x) ∂hω.kahlerVolMeasure) := by
    have hpart :
        (∫ x in Eset \ G, Real.exp (h x) ∂hω.kahlerVolMeasure) +
          ∫ x in Eset ∩ G, Real.exp (h x) ∂hω.kahlerVolMeasure =
          ∫ x in Eset, Real.exp (h x) ∂hω.kahlerVolMeasure := by
      rw [← setIntegral_union disjoint_sdiff_inter (hEset_meas.inter hG_meas)
        heh_int.integrableOn heh_int.integrableOn, Set.sdiff_union_inter]
    have hv_eq :
        (∫ x in Eset, wedgePowerRatio hω hn (ω_t.perturbedForm v) k x ∂hω.kahlerVolMeasure) =
          c_t * ∫ x in Eset, Real.exp (h x) ∂hω.kahlerVolMeasure := by
      rw [← integral_const_mul]
      refine setIntegral_congr_fun hEset_meas fun x _ ↦ ?_
      exact hv_sol.2 x
    rw [hv_eq, ← hpart, mul_add]
  have hEG_le_G :
      ∫ x in Eset ∩ G, Real.exp (h x) ∂hω.kahlerVolMeasure ≤
        ∫ x in G, Real.exp (h x) ∂hω.kahlerVolMeasure :=
    setIntegral_mono_set heh_int.integrableOn (ae_of_all _ fun _ ↦ Real.exp_nonneg _)
      (Eventually.of_forall fun _ hx ↦ hx.2)
  have hG_bound := integral_exp_kolodziejBadDensitySet_le hω hr0 f h hl1
  have hct_cancel :
      (1 + b₀ * r) * ∫ x in Eset \ G, Real.exp (h x) ∂hω.kahlerVolMeasure ≤
        (∫ x in Eset \ G, Real.exp (h x) ∂hω.kahlerVolMeasure) + γ * r ^ (n + 1) := by
    have h1 : c_t * ((1 + b₀ * r) * ∫ x in Eset \ G, Real.exp (h x) ∂hω.kahlerVolMeasure) ≤
        c_t * ((∫ x in Eset \ G, Real.exp (h x) ∂hω.kahlerVolMeasure) + γ * r ^ (n + 1)) := by
      calc c_t * ((1 + b₀ * r) * ∫ x in Eset \ G, Real.exp (h x) ∂hω.kahlerVolMeasure)
          = c_t * (1 + b₀ * r) * ∫ x in Eset \ G, Real.exp (h x) ∂hω.kahlerVolMeasure := by ring
        _ ≤ ∫ x in Eset, wedgePowerRatio hω hn (ω_t.perturbedForm v) k x ∂hω.kahlerVolMeasure :=
            hlhs_ge.trans hcomp_int
        _ = c_t * (∫ x in Eset \ G, Real.exp (h x) ∂hω.kahlerVolMeasure) +
              c_t * (∫ x in Eset ∩ G, Real.exp (h x) ∂hω.kahlerVolMeasure) := hrhs_eq
        _ ≤ c_t * (∫ x in Eset \ G, Real.exp (h x) ∂hω.kahlerVolMeasure) +
              c_t * (∫ x in G, Real.exp (h x) ∂hω.kahlerVolMeasure) := by gcongr
        _ ≤ c_t * (∫ x in Eset \ G, Real.exp (h x) ∂hω.kahlerVolMeasure) +
              c_t * (γ * r ^ (n + 1)) := by gcongr
        _ = c_t * ((∫ x in Eset \ G, Real.exp (h x) ∂hω.kahlerVolMeasure) + γ * r ^ (n + 1)) := by
            ring
    exact le_of_mul_le_mul_left h1 hct_pos
  have hEdiff_le :
      ∫ x in Eset \ G, Real.exp (h x) ∂hω.kahlerVolMeasure ≤ (1 / b₀) * γ * r ^ n := by
    have hpow_eq : r ^ (n + 1) = r * r ^ n := by rw [pow_succ']
    have h1 : (b₀ * r) * ∫ x in Eset \ G, Real.exp (h x) ∂hω.kahlerVolMeasure ≤
        r * (γ * r ^ n) := by
      have hdist : (1 + b₀ * r) * ∫ x in Eset \ G, Real.exp (h x) ∂hω.kahlerVolMeasure =
          (∫ x in Eset \ G, Real.exp (h x) ∂hω.kahlerVolMeasure) +
            (b₀ * r) * ∫ x in Eset \ G, Real.exp (h x) ∂hω.kahlerVolMeasure := by ring
      rw [hdist, hpow_eq] at hct_cancel
      linarith
    have h2 : b₀ * ∫ x in Eset \ G, Real.exp (h x) ∂hω.kahlerVolMeasure ≤ γ * r ^ n := by
      have h1' : r * (b₀ * ∫ x in Eset \ G, Real.exp (h x) ∂hω.kahlerVolMeasure) ≤
          r * (γ * r ^ n) := by linarith
      exact le_of_mul_le_mul_left h1' hr0
    rw [one_div, mul_assoc, ← div_eq_inv_mul, le_div_iff₀ hb₀_pos, mul_comm]
    exact h2
  have hE₂_split :
      ∫ x in E₂, Real.exp (h x) ∂hω.kahlerVolMeasure ≤
        (∫ x in Eset \ G, Real.exp (h x) ∂hω.kahlerVolMeasure) +
          ∫ x in G, Real.exp (h x) ∂hω.kahlerVolMeasure := by
    have hE₂_le_E :
        ∫ x in E₂, Real.exp (h x) ∂hω.kahlerVolMeasure ≤
          ∫ x in Eset, Real.exp (h x) ∂hω.kahlerVolMeasure :=
      setIntegral_mono_set heh_int.integrableOn (ae_of_all _ fun _ ↦ Real.exp_nonneg _)
        (Eventually.of_forall hE₂_sub')
    have hpart :
        (∫ x in Eset \ G, Real.exp (h x) ∂hω.kahlerVolMeasure) +
          ∫ x in Eset ∩ G, Real.exp (h x) ∂hω.kahlerVolMeasure =
          ∫ x in Eset, Real.exp (h x) ∂hω.kahlerVolMeasure := by
      rw [← setIntegral_union disjoint_sdiff_inter (hEset_meas.inter hG_meas)
        heh_int.integrableOn heh_int.integrableOn, Set.sdiff_union_inter]
    linarith [hE₂_le_E, hpart, hEG_le_G]
  have hG_rn : ∫ x in G, Real.exp (h x) ∂hω.kahlerVolMeasure ≤ γ * r ^ n := by
    have hγ_nn : 0 ≤ γ := by
      have h0 : 0 ≤ ∫ x, |Real.exp (f x) - Real.exp (h x)| ∂hω.kahlerVolMeasure :=
        integral_nonneg fun _ ↦ abs_nonneg _
      have hpos : 0 < r ^ (n + 3) := pow_pos hr0 _
      exact nonneg_of_mul_nonneg_left (h0.trans hl1) hpos
    have hr_pow : r ^ (n + 1) ≤ r ^ n := by
      rw [pow_succ']
      exact mul_le_of_le_one_left (pow_nonneg hr0.le n) hr_lt1.le
    exact hG_bound.trans (mul_le_mul_of_nonneg_left hr_pow hγ_nn)
  calc ∫ x in E₂, Real.exp (h x) ∂hω.kahlerVolMeasure
      ≤ (∫ x in Eset \ G, Real.exp (h x) ∂hω.kahlerVolMeasure) +
          ∫ x in G, Real.exp (h x) ∂hω.kahlerVolMeasure := hE₂_split
    _ ≤ (1 / b₀) * γ * r ^ n + γ * r ^ n := add_le_add hEdiff_le hG_rn
    _ = (1 + 1 / b₀) * γ * r ^ n := by ring
    _ = kolodziejConst k * γ * r ^ n := by rw [kolodziejConst_eq_one_add_inv_b0]

end LemmaKolodziej

end Papers.arxiv_2106_03913
