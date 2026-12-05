module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Philipp Grohs, Lukas Liehr, "Stable Gabor
   phase retrieval in Gaussian shift-invariant spaces via biorthogonality", arXiv:2109.02494v4,
   https://arxiv.org/abs/2109.02494, DOI: https://doi.org/10.1007/s00365-023-09629-1. Original
   paper copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2109_02494.Algorithm
public import Papers.arxiv_2109_02494.SamplingAlgorithm
public import Papers.arxiv_2109_02494.Stability

import Mathlib.Analysis.Complex.ExponentialBounds
import Papers.arxiv_2109_02494.ExplicitDecay

/-!
# Main Theorems 1.1–1.4 and Joint Non-Vacuity Witnesses (`arXiv:2109.02494v4`)

Top-level theorems from Section 1.2 ("Main results", `main.tex:231-340`) of Grohs–Liehr
(*Constr. Approx.* 59 (2024), 61–111, `arXiv:2109.02494v4`) under standard Lean axioms, together
with joint non-vacuity witnesses on a genuine complex-valued signal in
$V_\beta^\infty(\varphi^\sigma) \setminus L^2(\mathbb{R})$:

- **Theorem 1.1** (`thmA_explicit_reconstruction`, `main.tex:235-245`): explicit inversion formula
  on $\frac{\beta}{2}\mathbb{Z} \times \mathbb{R}$ via the parametrized dual tensor generators
  $\widetilde{\varphi^\sigma_\omega}$.
- **Theorem 1.2** (`thmB_stability`, `thmB_stability_iInf`, `main.tex:255-263`): global
  $(\sigma, \beta)$-stability bound under Condition **(P)** on $I = [p_0 - r, p_{J-1} + r]$.
- **Theorem 1.3** (`thmC_numerical_approx`, `thmC_numerical_approx_asymptotic`,
  `main.tex:306-317`): qualitative and asymptotic grid/noise reconstruction bounds for the
  numerical approximation routine $\mathcal{R}$.
- **Theorem 1.4** (`thmD_sample_complexity`, `thmD_sample_complexity_sInf`, `main.tex:323-330`):
  sample-complexity upper growth estimate $\mathcal{N}(s) \lesssim_{\sigma,\beta,r}
  (\log \frac{s\|c\|_\infty^2}{\varepsilon})^{3/2}(s + \log \frac{s\|c\|_\infty^2}{\varepsilon})$.
- **Joint Non-Vacuity Witnesses** (`witness_complex_nonL2_signal`, `thmA_to_D_joint_nonvacuity`,
  `witness_algorithm1_repaired_nonvacuity`): genuine non-real, non-$L^2$ signal in
  $V_1^\infty(\varphi^1)$ simultaneously satisfying all hypotheses of Theorems A–D and
  `thm_numerical_sampling_repaired` / `IsAlgoDetectedPartition`.
-/

public section

noncomputable section

open MeasureTheory Complex Filter Set
open scoped ENNReal FourierTransform ComplexConjugate Real Topology

namespace Papers.arxiv_2109_02494

/-! ### 1. Theorem 1.1: Explicit Reconstruction Formula (`main.tex:235-245`) -/

/-- Explicit reconstruction formula in Gaussian shift-invariant spaces: for $\sigma, \beta > 0$,
$f \in V_\beta^\infty(\varphi^\sigma)$, and $p \in \mathbb{R}$ with $f(p) \neq 0$, let
$C = \sum_{n \in \mathbb{Z}} (\int_{\mathbb{R}} |\mathcal{G}_\sigma f(\frac{\beta}{2}n, t)|^2\,dt)
T_{\frac{\beta}{2}n}\widetilde{\varphi^\sigma_0}(p)$. Then $C \neq 0$, the defining series
converges unconditionally to $C$, and there exists a unimodular constant $\tau \in \mathbb{T}$
(`‖τ‖ = 1`) such that for every $\omega \in \mathbb{R}$,
$$f(p + \omega) = \tau C^{-\frac{1}{2}} \sum_{n \in \mathbb{Z}} \left(\int_{\mathbb{R}}
  |\mathcal{G}_\sigma f(\tfrac{\beta}{2}n, t)|^2 e^{2\pi i \omega t}\,dt\right)
  T_{\frac{\beta}{2}n}\widetilde{\varphi^\sigma_\omega}(p + \omega).$$ -/
theorem thmA_explicit_reconstruction {σ β : ℝ} (hσ : 0 < σ) (hβ : 0 < β) {f : ℝ → ℂ}
    (hf : InShiftSpace ⊤ β (gaussianPhi σ) f) {p : ℝ} (hp : f p ≠ 0) :
    let C : ℂ := ∑' n : ℤ,
      (∫ t : ℝ, ((‖gaborTransform σ f (β / 2 * n) t‖ ^ 2 : ℝ) : ℂ)) *
        Gabor.translateFun (β / 2 * n) (dualTensorGaussian σ β 0) p
    C ≠ 0 ∧
      HasSum (fun n : ℤ ↦
          (∫ t : ℝ, ((‖gaborTransform σ f (β / 2 * n) t‖ ^ 2 : ℝ) : ℂ)) *
            Gabor.translateFun (β / 2 * n) (dualTensorGaussian σ β 0) p) C ∧
      ∃ τ : ℂ, ‖τ‖ = 1 ∧
        ∀ ω : ℝ,
          HasSum (fun n : ℤ ↦
              (τ * (C ^ (-(1 / 2 : ℂ)))) *
                ((∫ t : ℝ, ((‖gaborTransform σ f (β / 2 * n) t‖ ^ 2 : ℝ) : ℂ) *
                  Complex.exp (2 * Real.pi * Complex.I * (ω : ℂ) * (t : ℂ))) *
                Gabor.translateFun (β / 2 * n) (dualTensorGaussian σ β ω) (p + ω)))
            (f (p + ω)) ∧
          f (p + ω) = τ * (C ^ (-(1 / 2 : ℂ))) * ∑' n : ℤ,
            (∫ t : ℝ, ((‖gaborTransform σ f (β / 2 * n) t‖ ^ 2 : ℝ) : ℂ) *
              Complex.exp (2 * Real.pi * Complex.I * (ω : ℂ) * (t : ℂ))) *
            Gabor.translateFun (β / 2 * n) (dualTensorGaussian σ β ω) (p + ω) := by
  intro C
  obtain ⟨τ, hτ_norm, hsum_ω, hsum_C⟩ := thm_explicit_reconstruction hσ hβ hf hp
  have hC_eq : C = tensorProd f 0 p := hsum_C.tsum_eq
  have hC_ne : C ≠ 0 := by
    rw [hC_eq, tensorProd_zero, Complex.ofReal_ne_zero]
    exact pow_ne_zero 2 (norm_ne_zero_iff.mpr hp)
  have hC_has : HasSum (fun n : ℤ ↦
      (∫ t : ℝ, ((‖gaborTransform σ f (β / 2 * n) t‖ ^ 2 : ℝ) : ℂ)) *
        Gabor.translateFun (β / 2 * n) (dualTensorGaussian σ β 0) p) C := by
    rwa [hC_eq]
  refine ⟨hC_ne, hC_has, τ, hτ_norm, fun ω ↦ ?_⟩
  have hω' := hsum_ω ω
  rw [← hC_eq] at hω'
  refine ⟨hω', ?_⟩
  rw [← hω'.tsum_eq, tsum_mul_left]

/-! ### 2. Theorem 1.2: Global Stability Under Condition (P) (`main.tex:255-263`) -/

/-- Global phase-retrieval stability under Condition **(P)**: given $\sigma, \beta > 0$,
there exists an explicit constant $K > 0$ depending only on $(\sigma, \beta)$ such that for
every $\gamma > 0$, every $f, g \in V_\beta^\infty(\varphi^\sigma)$, and every partition
$p_0 < \dots < p_{J-1}$ ($J \ge 2$) satisfying $|f(p_j)| \ge \gamma$ (`SatisfiesCondP f p γ`),
with $r = \max_{j} (p_{j+1} - p_j)$ and $I = [p_0 - r, p_{J-1} + r]$,
$$\min_{\tau \in \mathbb{T}} \|f - \tau g\|_{L^\infty(I)}
  \le K (J - 1) e^{r^2 / (4\sigma^2)}
  \frac{\max\{\|f\|_{L^\infty(I)}^2, \|f\|_{L^\infty(I)} + \|g\|_{L^\infty(I)}\}}
    {\min\{\gamma, \gamma^3\}}
  \||\mathcal{G}_\sigma f|^2 - |\mathcal{G}_\sigma g|^2\|_{\beta/2, \infty}.$$ -/
theorem thmB_stability {σ β : ℝ} (hσ : 0 < σ) (hβ : 0 < β) :
    ∃ K > 0,
      ∀ {γ : ℝ} {J : ℕ} {f g : ℝ → ℂ} {p : Fin J → ℝ} (hP : SatisfiesCondP f p γ),
        InShiftSpace ⊤ β (gaussianPhi σ) f →
        InShiftSpace ⊤ β (gaussianPhi σ) g →
        let hJ := hP.1
        let r := condPMesh hJ p
        let I := Set.Icc (p ⟨0, by omega⟩ - r) (p ⟨J - 1, by omega⟩ + r)
        ∃ τ : ℂ, ‖τ‖ = 1 ∧
          linfNormOn I (fun t ↦ f t - τ * g t) ≤
            K * ((J : ℝ) - 1) * Real.exp (r ^ 2 / (4 * σ ^ 2)) *
              (max (linfNormOn I f ^ 2) (linfNormOn I f + linfNormOn I g) /
                min γ (γ ^ 3)) *
              mixedNorm (β / 2) ⊤
                (fun x s ↦ (((‖gaborTransform σ f x s‖ ^ 2 -
                  ‖gaborTransform σ g x s‖ ^ 2) : ℝ) : ℂ)) := by
  have hK_pos : 0 < (32 * Real.sqrt 2 / 3) * stabilityConst σ β :=
    mul_pos (by positivity) (stabilityConst_pos hσ hβ)
  refine ⟨(32 * Real.sqrt 2 / 3) * stabilityConst σ β, hK_pos, ?_⟩
  intro γ J f g p hP hf hg
  exact thm_main_stability hσ hβ hP hf hg

/-- Infimum formulation of global phase-retrieval stability under Condition **(P)**. -/
theorem thmB_stability_iInf {σ β : ℝ} (hσ : 0 < σ) (hβ : 0 < β) :
    ∃ K > 0,
      ∀ {γ : ℝ} {J : ℕ} {f g : ℝ → ℂ} {p : Fin J → ℝ} (hP : SatisfiesCondP f p γ),
        InShiftSpace ⊤ β (gaussianPhi σ) f →
        InShiftSpace ⊤ β (gaussianPhi σ) g →
        let hJ := hP.1
        let r := condPMesh hJ p
        let I := Set.Icc (p ⟨0, by omega⟩ - r) (p ⟨J - 1, by omega⟩ + r)
        (⨅ τ : {z : ℂ // ‖z‖ = 1}, linfNormOn I (fun t ↦ f t - τ.1 * g t)) ≤
          K * ((J : ℝ) - 1) * Real.exp (r ^ 2 / (4 * σ ^ 2)) *
            (max (linfNormOn I f ^ 2) (linfNormOn I f + linfNormOn I g) /
              min γ (γ ^ 3)) *
            mixedNorm (β / 2) ⊤
              (fun x s ↦ (((‖gaborTransform σ f x s‖ ^ 2 -
                ‖gaborTransform σ g x s‖ ^ 2) : ℝ) : ℂ)) := by
  have hK_pos : 0 < (32 * Real.sqrt 2 / 3) * stabilityConst σ β :=
    mul_pos (by positivity) (stabilityConst_pos hσ hβ)
  refine ⟨(32 * Real.sqrt 2 / 3) * stabilityConst σ β, hK_pos, ?_⟩
  intro γ J f g p hP hf hg
  exact thm_main_stability_iInf hσ hβ hP hf hg

/-! ### 3. Theorem 1.3: Numerical Approximation Routine (`main.tex:306-317`) -/

/-- Quantitative numerical approximation error bound with explicit parameter thresholds:
for $\sigma, \beta, r > 0$, there exist constants $D, a, b > 0$ depending only on
$(\sigma, \beta, r)$ such that for any $f \in V_\beta^\infty(\varphi^\sigma)$ with
$\|c\|_\infty \le C_0$ satisfying Condition **(P)** on $-s = p_0 < p_1 < \dots < p_{J-1} = s$
with mesh $\le r$, any $0 < \varepsilon \le \min\{\frac{\gamma^2}{2\sqrt{8}},
\frac{\gamma^3}{4\|f\|_{L^\infty(I)}}\}$, and any grid $(h, H, N)$ and noise $\eta$
satisfying the logarithmic density and $\|\eta\|_\infty \le \frac{\varepsilon}{4 h J D}$
bounds, the numerical approximation routine $\mathcal{R}$ satisfies
$$\min_{\tau \in \mathbb{T}} \|f - \tau \mathcal{R}\|_{L^\infty(I)}
  \le 32 \frac{\max\{1, \|f\|_{L^\infty(I)}^2\}}{\min\{\gamma, \gamma^5\}}
  (\varepsilon + \varepsilon^2).$$ -/
theorem thmC_numerical_approx {σ β r : ℝ} (hσ : 0 < σ) (hβ : 0 < β) (hr : 0 < r) :
    ∃ D a b : ℝ, 0 < D ∧ 0 < a ∧ 0 < b ∧
      ∀ {s h C₀ : ℝ} {c : ℤ → ℂ} {f : ℝ → ℂ} {η : ℤ → ℤ → ℝ}
        {N H J : ℕ} {p : Fin J → ℝ} {γ ε : ℝ},
        0 < s → 0 < h →
        (∀ n : ℤ, ‖c n‖ ≤ C₀) →
        HasShiftExpansion ⊤ β (gaussianPhi σ) c f →
        (hcondP : SatisfiesCondP f p γ) →
        p ⟨0, by have := hcondP.1; omega⟩ = -s →
        p ⟨J - 1, by have := hcondP.1; omega⟩ = s →
        (∀ (j : ℕ) (hj : j + 1 < J), p ⟨j + 1, hj⟩ - p ⟨j, by omega⟩ ≤ r) →
        0 < ε →
        ε ≤ min (γ ^ 2 / (2 * Real.sqrt 8))
          (γ ^ 3 / (4 * linfNormOn (Set.Icc (-s) s) f)) →
        σ * Real.log (4 * D * C₀ ^ 2 * (J : ℝ) / ε + 1) ≤ 1 / h →
        (1 / h) *
          Real.sqrt ((1 / b) * Real.log (4 * D * C₀ ^ 2 * (J : ℝ) / ε)) ≤ (H : ℝ) →
        Nat.ceil (2 / β * (s + r / 2)) ≤ N →
        (Nat.ceil (2 / β * (s + r / 2)) : ℝ) +
          (1 / a) * Real.log (4 * D * C₀ ^ 2 * (J : ℝ) / ε) ≤ (N : ℝ) →
        noiseOpNorm N H η ≤ ε / (4 * h * (J : ℝ) * D) →
        let samples := noisySpectrogram σ β h f η
        (∃ τ : ℂ, ‖τ‖ = 1 ∧
          linfNormOn (Set.Icc (-s) s)
            (fun t ↦ f t - τ * numericalApproxRoutine σ β h N H samples p t) ≤
            32 * (max 1 (linfNormOn (Set.Icc (-s) s) f ^ 2) / min γ (γ ^ 5)) *
              (ε + ε ^ 2)) ∧
        (⨅ τ : {z : ℂ // ‖z‖ = 1},
          linfNormOn (Set.Icc (-s) s)
            (fun t ↦ f t - τ.1 * numericalApproxRoutine σ β h N H samples p t)) ≤
          32 * (max 1 (linfNormOn (Set.Icc (-s) s) f ^ 2) / min γ (γ ^ 5)) *
            (ε + ε ^ 2) := by
  obtain ⟨D, a, b, hqual⟩ := exists_isQualitativeErrorBound hσ hβ hr
  have hqual' := hqual
  rw [isQualitativeErrorBound_def] at hqual'
  obtain ⟨hD, ha, hb, _⟩ := hqual'
  refine ⟨D, a, b, hD, ha, hb, ?_⟩
  intro s h C₀ c f η N H J p γ ε hs hh hc hf hcondP hp0 hpJ hr_mesh hε_pos hε_hi
    hh_inv hH hN_base hN hη
  have hJ2 : 2 ≤ J := hcondP.1
  have hJ1_pos : (0 : ℝ) < ((J - 1 : ℕ) : ℝ) := by exact_mod_cast (by omega : 0 < J - 1)
  have hJ1_le : ((J - 1 : ℕ) : ℝ) ≤ (J : ℝ) := by exact_mod_cast Nat.sub_le J 1
  have hC₀_pos : 0 < C₀ :=
    lt_of_lt_of_le (iSup_norm_coeff_pos_of_norm_ge hf.1 hf.2 hcondP.2.2.1
      (hcondP.2.2.2 ⟨0, by omega⟩)) (ciSup_le hc)
  have hQ1_pos : 0 < 4 * D * C₀ ^ 2 * ((J - 1 : ℕ) : ℝ) / ε := by positivity
  have hQ_le : 4 * D * C₀ ^ 2 * ((J - 1 : ℕ) : ℝ) / ε ≤ 4 * D * C₀ ^ 2 * (J : ℝ) / ε := by
    gcongr
  have hlog_le : Real.log (4 * D * C₀ ^ 2 * ((J - 1 : ℕ) : ℝ) / ε) ≤
      Real.log (4 * D * C₀ ^ 2 * (J : ℝ) / ε) :=
    Real.log_le_log hQ1_pos hQ_le
  have hlog1_le : Real.log (4 * D * C₀ ^ 2 * ((J - 1 : ℕ) : ℝ) / ε + 1) ≤
      Real.log (4 * D * C₀ ^ 2 * (J : ℝ) / ε + 1) :=
    Real.log_le_log (by positivity) (by linarith)
  have hh_inv' : σ * Real.log (4 * D * C₀ ^ 2 * ((J - 1 : ℕ) : ℝ) / ε + 1) ≤ 1 / h :=
    (mul_le_mul_of_nonneg_left hlog1_le hσ.le).trans hh_inv
  have hH' : (1 / h) *
      Real.sqrt ((1 / b) * Real.log (4 * D * C₀ ^ 2 * ((J - 1 : ℕ) : ℝ) / ε)) ≤ (H : ℝ) := by
    refine (mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt ?_) (by positivity)).trans hH
    exact mul_le_mul_of_nonneg_left hlog_le (by positivity)
  have hN' : (Nat.ceil (2 / β * (s + r / 2)) : ℝ) +
      (1 / a) * Real.log (4 * D * C₀ ^ 2 * ((J - 1 : ℕ) : ℝ) / ε) ≤ (N : ℝ) := by
    have hmul := mul_le_mul_of_nonneg_left hlog_le (by positivity : (0 : ℝ) ≤ 1 / a)
    linarith
  have hη' : noiseOpNorm N H η ≤ ε / (4 * h * ((J - 1 : ℕ) : ℝ) * D) := by
    refine hη.trans (div_le_div_of_nonneg_left hε_pos.le (by positivity) ?_)
    have h4hD : 0 ≤ 4 * h * D := by positivity
    calc 4 * h * ((J - 1 : ℕ) : ℝ) * D
        = (4 * h * D) * ((J - 1 : ℕ) : ℝ) := by ring
      _ ≤ (4 * h * D) * (J : ℝ) := mul_le_mul_of_nonneg_left hJ1_le h4hD
      _ = 4 * h * (J : ℝ) * D := by ring
  exact thm_qualitative hσ hβ hr hs hh hqual hc hf hcondP hp0 hpJ hr_mesh
    hε_pos hε_hi hh_inv' hH' hN_base hN' hη'

/-- Asymptotic numerical approximation error bound:
under $s \ge 1$ and $e \le \frac{J \|c\|_\infty^2}{\varepsilon}$, there exist pure multiplicative
constants $K_1, K_2, K_3, K_4 > 0$ depending only on $(\sigma, \beta, r)$ so that
$\frac{1}{h} \ge K_1 \log(\frac{J \|c\|_\infty^2}{\varepsilon} + 1)$,
$N \ge K_2 (s + \log \frac{J \|c\|_\infty^2}{\varepsilon})$,
$H \ge K_3 \frac{1}{h} (\log \frac{J \|c\|_\infty^2}{\varepsilon})^{1/2}$, and
$\|\eta\|_\infty \le K_4 \frac{\varepsilon}{h J}$ imply the quotient-distance bound
$32 \frac{\max\{1, \|f\|_{L^\infty(I)}^2\}}{\min\{\gamma, \gamma^5\}}
(\varepsilon + \varepsilon^2)$. -/
theorem thmC_numerical_approx_asymptotic {σ β r : ℝ}
    (hσ : 0 < σ) (hβ : 0 < β) (hr : 0 < r) :
    ∃ K₁ K₂ K₃ K₄ : ℝ, 0 < K₁ ∧ 0 < K₂ ∧ 0 < K₃ ∧ 0 < K₄ ∧
      ∀ {s h C₀ : ℝ} {c : ℤ → ℂ} {f : ℝ → ℂ} {η : ℤ → ℤ → ℝ}
        {N H J : ℕ} {p : Fin J → ℝ} {γ ε : ℝ},
        1 ≤ s → 0 < h →
        (∀ n : ℤ, ‖c n‖ ≤ C₀) →
        HasShiftExpansion ⊤ β (gaussianPhi σ) c f →
        (hcondP : SatisfiesCondP f p γ) →
        p ⟨0, by have := hcondP.1; omega⟩ = -s →
        p ⟨J - 1, by have := hcondP.1; omega⟩ = s →
        (∀ (j : ℕ) (hj : j + 1 < J), p ⟨j + 1, hj⟩ - p ⟨j, by omega⟩ ≤ r) →
        0 < ε →
        ε ≤ min (γ ^ 2 / (2 * Real.sqrt 8))
          (γ ^ 3 / (4 * linfNormOn (Set.Icc (-s) s) f)) →
        Real.exp 1 ≤ (J : ℝ) * C₀ ^ 2 / ε →
        K₁ * Real.log ((J : ℝ) * C₀ ^ 2 / ε + 1) ≤ 1 / h →
        K₂ * (s + Real.log ((J : ℝ) * C₀ ^ 2 / ε)) ≤ (N : ℝ) →
        K₃ * (1 / h) * Real.sqrt (Real.log ((J : ℝ) * C₀ ^ 2 / ε)) ≤ (H : ℝ) →
        noiseOpNorm N H η ≤ K₄ * (ε / (h * (J : ℝ))) →
        let samples := noisySpectrogram σ β h f η
        (∃ τ : ℂ, ‖τ‖ = 1 ∧
          linfNormOn (Set.Icc (-s) s)
            (fun t ↦ f t - τ * numericalApproxRoutine σ β h N H samples p t) ≤
            32 * (max 1 (linfNormOn (Set.Icc (-s) s) f ^ 2) / min γ (γ ^ 5)) *
              (ε + ε ^ 2)) ∧
        (⨅ τ : {z : ℂ // ‖z‖ = 1},
          linfNormOn (Set.Icc (-s) s)
            (fun t ↦ f t - τ.1 * numericalApproxRoutine σ β h N H samples p t)) ≤
          32 * (max 1 (linfNormOn (Set.Icc (-s) s) f ^ 2) / min γ (γ ^ 5)) *
            (ε + ε ^ 2) := by
  obtain ⟨D, a, b, hqual⟩ := exists_isQualitativeErrorBound hσ hβ hr
  have hqual' := hqual
  rw [isQualitativeErrorBound_def] at hqual'
  obtain ⟨hD, ha, hb, _⟩ := hqual'
  let M_log : ℝ := max 1 (Real.log (4 * D + 1)) + 1
  let K₁ : ℝ := σ * M_log
  let K₂ : ℝ := max (2 / β * (1 + r / 2) + 1) ((1 / a) * M_log)
  let K₃ : ℝ := Real.sqrt ((1 / b) * M_log)
  let K₄ : ℝ := 1 / (4 * D)
  have hM_pos : 0 < M_log := by dsimp only [M_log]; positivity
  refine ⟨K₁, K₂, K₃, K₄, by positivity, by positivity, by positivity, by positivity, ?_⟩
  intro s h C₀ c f η N H J p γ ε hs1 hh hc hf hcondP hp0 hpJ hr_mesh hε_pos hε_hi
    hratio hh_inv hN hH hη
  have hs : 0 < s := lt_of_lt_of_le zero_lt_one hs1
  have hJ2 : 2 ≤ J := hcondP.1
  have hJ1_pos : (0 : ℝ) < ((J - 1 : ℕ) : ℝ) := by exact_mod_cast (by omega : 0 < J - 1)
  have hJ1_le : ((J - 1 : ℕ) : ℝ) ≤ (J : ℝ) := by exact_mod_cast Nat.sub_le J 1
  have hC₀_pos : 0 < C₀ :=
    lt_of_lt_of_le (iSup_norm_coeff_pos_of_norm_ge hf.1 hf.2 hcondP.2.2.1
      (hcondP.2.2.2 ⟨0, by omega⟩)) (ciSup_le hc)
  set X : ℝ := (J : ℝ) * C₀ ^ 2 / ε
  have hL_ge1 : 1 ≤ Real.log X := by
    have h1 := Real.log_le_log (Real.exp_pos 1) hratio
    rwa [Real.log_exp] at h1
  have hX_ge1 : 1 ≤ X :=
    (by linarith [Real.add_one_le_exp (1 : ℝ)] : (1 : ℝ) ≤ Real.exp 1).trans hratio
  have hlog_bound : Real.log (4 * D * C₀ ^ 2 * ((J - 1 : ℕ) : ℝ) / ε + 1) ≤
      M_log * Real.log X := by
    have harg_le : 4 * D * C₀ ^ 2 * ((J - 1 : ℕ) : ℝ) / ε + 1 ≤ (4 * D + 1) * X := by
      have h1 : 4 * D * C₀ ^ 2 * ((J - 1 : ℕ) : ℝ) / ε ≤ 4 * D * X := by
        dsimp only [X]
        calc 4 * D * C₀ ^ 2 * ((J - 1 : ℕ) : ℝ) / ε
            ≤ 4 * D * C₀ ^ 2 * (J : ℝ) / ε := by gcongr
          _ = 4 * D * ((J : ℝ) * C₀ ^ 2 / ε) := by ring
      linarith
    have hQ1_pos : 0 < 4 * D * C₀ ^ 2 * ((J - 1 : ℕ) : ℝ) / ε + 1 := by positivity
    have h1 := (Real.log_le_log hQ1_pos harg_le).trans_eq
      (Real.log_mul (by positivity) (by positivity))
    have h2 : Real.log (4 * D + 1) ≤ (M_log - 1) * Real.log X := by
      have hle : Real.log (4 * D + 1) ≤ max 1 (Real.log (4 * D + 1)) := le_max_right _ _
      have hnn : 0 ≤ max 1 (Real.log (4 * D + 1)) := by positivity
      calc Real.log (4 * D + 1)
          ≤ max 1 (Real.log (4 * D + 1)) := hle
        _ ≤ max 1 (Real.log (4 * D + 1)) * Real.log X := le_mul_of_one_le_right hnn hL_ge1
        _ = (M_log - 1) * Real.log X := by dsimp only [M_log]; ring
    linarith
  have hh_inv' : σ * Real.log (4 * D * C₀ ^ 2 * ((J - 1 : ℕ) : ℝ) / ε + 1) ≤ 1 / h := by
    have hlogX_le : Real.log X ≤ Real.log (X + 1) :=
      Real.log_le_log (by positivity) (by linarith)
    calc σ * Real.log (4 * D * C₀ ^ 2 * ((J - 1 : ℕ) : ℝ) / ε + 1)
        ≤ σ * (M_log * Real.log X) := mul_le_mul_of_nonneg_left hlog_bound hσ.le
      _ ≤ K₁ * Real.log (X + 1) := by
          dsimp only [K₁]
          rw [mul_assoc]
          exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hlogX_le hM_pos.le) hσ.le
      _ ≤ 1 / h := hh_inv
  have hQ_pos : 0 < 4 * D * C₀ ^ 2 * ((J - 1 : ℕ) : ℝ) / ε := by positivity
  have hlog_raw : Real.log (4 * D * C₀ ^ 2 * ((J - 1 : ℕ) : ℝ) / ε) ≤ M_log * Real.log X :=
    (Real.log_le_log hQ_pos (by linarith)).trans hlog_bound
  have hH' : (1 / h) *
      Real.sqrt ((1 / b) * Real.log (4 * D * C₀ ^ 2 * ((J - 1 : ℕ) : ℝ) / ε)) ≤ (H : ℝ) := by
    calc (1 / h) * Real.sqrt ((1 / b) * Real.log (4 * D * C₀ ^ 2 * ((J - 1 : ℕ) : ℝ) / ε))
        ≤ (1 / h) * Real.sqrt ((1 / b) * (M_log * Real.log X)) := by gcongr
      _ = (1 / h) * (K₃ * Real.sqrt (Real.log X)) := by
          dsimp only [K₃]
          rw [← mul_assoc, Real.sqrt_mul (by positivity)]
      _ = K₃ * (1 / h) * Real.sqrt (Real.log X) := by ring
      _ ≤ (H : ℝ) := hH
  have hceil_s : (Nat.ceil (2 / β * (s + r / 2)) : ℝ) ≤ (2 / β * (1 + r / 2) + 1) * s := by
    have h1 := (Nat.ceil_lt_add_one (by positivity : 0 ≤ 2 / β * (s + r / 2))).le
    have h2 : s + r / 2 ≤ (1 + r / 2) * s := by nlinarith only [hs1, hr]
    have h3 : 2 / β * (s + r / 2) ≤ 2 / β * ((1 + r / 2) * s) :=
      mul_le_mul_of_nonneg_left h2 (by positivity)
    linarith only [h1, h3, hs1]
  have hN' : (Nat.ceil (2 / β * (s + r / 2)) : ℝ) +
      (1 / a) * Real.log (4 * D * C₀ ^ 2 * ((J - 1 : ℕ) : ℝ) / ε) ≤ (N : ℝ) := by
    have hk2_1 : 2 / β * (1 + r / 2) + 1 ≤ K₂ := le_max_left _ _
    have hk2_2 : (1 / a) * M_log ≤ K₂ := le_max_right _ _
    calc (Nat.ceil (2 / β * (s + r / 2)) : ℝ) +
          (1 / a) * Real.log (4 * D * C₀ ^ 2 * ((J - 1 : ℕ) : ℝ) / ε)
        ≤ (2 / β * (1 + r / 2) + 1) * s + (1 / a) * (M_log * Real.log X) := by
          gcongr
      _ = (2 / β * (1 + r / 2) + 1) * s + ((1 / a) * M_log) * Real.log X := by ring
      _ ≤ K₂ * s + K₂ * Real.log X := by
          exact add_le_add (mul_le_mul_of_nonneg_right hk2_1 hs.le)
            (mul_le_mul_of_nonneg_right hk2_2 (by linarith))
      _ = K₂ * (s + Real.log X) := by ring
      _ ≤ (N : ℝ) := hN
  have hN_base : Nat.ceil (2 / β * (s + r / 2)) ≤ N := by
    refine Nat.ceil_le.mpr ?_
    have hk2_1 : 2 / β * (1 + r / 2) + 1 ≤ K₂ := le_max_left _ _
    have h2 : 2 / β * (s + r / 2) ≤ (2 / β * (1 + r / 2) + 1) * s := by
      have hsr : s + r / 2 ≤ (1 + r / 2) * s := by nlinarith only [hs1, hr]
      have hm := mul_le_mul_of_nonneg_left hsr (by positivity : (0 : ℝ) ≤ 2 / β)
      linarith only [hm, hs1]
    calc 2 / β * (s + r / 2) ≤ (2 / β * (1 + r / 2) + 1) * s := h2
      _ ≤ K₂ * s := mul_le_mul_of_nonneg_right hk2_1 hs.le
      _ ≤ K₂ * (s + Real.log X) := mul_le_mul_of_nonneg_left (by linarith) (by positivity)
      _ ≤ (N : ℝ) := hN
  have hη' : noiseOpNorm N H η ≤ ε / (4 * h * ((J - 1 : ℕ) : ℝ) * D) := by
    have heq : K₄ * (ε / (h * (J : ℝ))) = ε / (4 * h * (J : ℝ) * D) := by
      dsimp only [K₄]; ring
    refine hη.trans (heq.symm ▸ div_le_div_of_nonneg_left hε_pos.le (by positivity) ?_)
    have h4hD : 0 ≤ 4 * h * D := by positivity
    calc 4 * h * ((J - 1 : ℕ) : ℝ) * D
        = (4 * h * D) * ((J - 1 : ℕ) : ℝ) := by ring
      _ ≤ (4 * h * D) * (J : ℝ) := mul_le_mul_of_nonneg_left hJ1_le h4hD
      _ = 4 * h * (J : ℝ) * D := by ring
  exact thm_qualitative hσ hβ hr hs hh hqual hc hf hcondP hp0 hpJ hr_mesh
    hε_pos hε_hi hh_inv' hH' hN_base hN' hη'

/-! ### 4. Theorem 1.4: Sample-Complexity Growth Estimate (`main.tex:323-330`) -/

/-- Sample-complexity growth estimate on $[-s, s]$ in the noiseless regime:
given $\sigma, \beta > 0$ and mesh upper bound $r > 0$, there exists a constant
$C_{\mathrm{growth}} > 0$ depending only on $(\sigma, \beta, r)$ such that for every
$f \in V_\beta^\infty(\varphi^\sigma)$ with $\|c\|_\infty \le C_0$, every bi-infinite partition
$\cdots < p_{-1} < p_0 < p_1 < \cdots$ covering $\mathbb{R}$ with $|f(p_k)| \ge \gamma > 0$ and
$\sup_k (p_{k+1} - p_k) \le r$, every $s \ge 1$, and every $0 < \varepsilon \le
\min\{\frac{\gamma^2}{2\sqrt{8}}, \frac{\gamma^3}{4\|f\|_{L^\infty[-s, s]}}\}$ with
$e \le \frac{s C_0^2}{\varepsilon}$, there exist grid parameters $(N, H, h)$ and a finite
sub-partition $q : \mathrm{Fin}\,J \to \mathbb{R}$ achieving the quotient-distance error bound
$32 \frac{\max\{1, \|f\|_{L^\infty[-s, s]}^2\}}{\min\{\gamma, \gamma^5\}}
(\varepsilon + \varepsilon^2)$ on $[-s, s]$ with at most
$$(2N + 1)(2H + 1) \le C_{\mathrm{growth}}
  \left(\log \frac{s C_0^2}{\varepsilon}\right)^{3/2}
  \left(s + \log \frac{s C_0^2}{\varepsilon}\right)$$
noiseless spectrogram samples. -/
theorem thmD_sample_complexity {σ β r : ℝ} (hσ : 0 < σ) (hβ : 0 < β) (hr : 0 < r) :
    ∃ C_growth > 0,
      ∀ {s C₀ γ ε : ℝ} {c : ℤ → ℂ} {f : ℝ → ℂ} {p : ℤ → ℝ},
        1 ≤ s →
        (∀ n : ℤ, ‖c n‖ ≤ C₀) →
        HasShiftExpansion ⊤ β (gaussianPhi σ) c f →
        StrictMono p → Tendsto p atTop atTop → Tendsto p atBot atBot →
        0 < γ → (∀ k : ℤ, γ ≤ ‖f (p k)‖) → (∀ k : ℤ, p (k + 1) - p k ≤ r) →
        0 < ε →
        ε ≤ min (γ ^ 2 / (2 * Real.sqrt 8))
          (γ ^ 3 / (4 * linfNormOn (Set.Icc (-s) s) f)) →
        Real.exp 1 ≤ s * C₀ ^ 2 / ε →
        ∃ (J N H : ℕ) (h : ℝ) (q : Fin J → ℝ),
          2 ≤ J ∧ 0 < h ∧
          ((2 * N + 1) * (2 * H + 1) : ℝ) ≤
            C_growth * (Real.log (s * C₀ ^ 2 / ε)) ^ (3 / 2 : ℝ) *
              (s + Real.log (s * C₀ ^ 2 / ε)) ∧
          (∃ τ : ℂ, ‖τ‖ = 1 ∧
            linfNormOn (Set.Icc (-s) s)
              (fun t ↦ f t - τ * numericalApproxRoutine σ β h N H
                (noisySpectrogram σ β h f (fun _ _ ↦ 0)) q t) ≤
              32 * (max 1 (linfNormOn (Set.Icc (-s) s) f ^ 2) / min γ (γ ^ 5)) *
                (ε + ε ^ 2)) ∧
          (⨅ τ : {z : ℂ // ‖z‖ = 1},
            linfNormOn (Set.Icc (-s) s)
              (fun t ↦ f t - τ.1 * numericalApproxRoutine σ β h N H
                (noisySpectrogram σ β h f (fun _ _ ↦ 0)) q t)) ≤
            32 * (max 1 (linfNormOn (Set.Icc (-s) s) f ^ 2) / min γ (γ ^ 5)) *
              (ε + ε ^ 2) := by
  obtain ⟨D, a, b, hqual⟩ := exists_isQualitativeErrorBound hσ hβ hr
  obtain ⟨C_growth, hCg_pos, hcor⟩ := cor_upper_growth_estimate hσ hβ hr hqual
  refine ⟨C_growth, hCg_pos, ?_⟩
  intro s C₀ γ ε c f p hs1 hc hf hp_mono hp_top hp_bot hγ hfp hmesh hε_pos hε_hi hratio
  obtain ⟨J, N, H, h, q, hJ2, hh_pos, hcount, τ, hτ_norm, hτ_err⟩ :=
    hcor hs1 hc hf hp_mono hp_top hp_bot hγ hfp hmesh hε_pos hε_hi hratio
  have hbdd_inf : BddBelow (Set.range fun u : {z : ℂ // ‖z‖ = 1} ↦
      linfNormOn (Set.Icc (-s) s)
        (fun t ↦ f t - u.1 * numericalApproxRoutine σ β h N H
          (noisySpectrogram σ β h f (fun _ _ ↦ 0)) q t)) :=
    ⟨0, by rintro _ ⟨u, rfl⟩; exact linfNormOn_nonneg _ _⟩
  exact ⟨J, N, H, h, q, hJ2, hh_pos, hcount, ⟨τ, hτ_norm, hτ_err⟩,
    (ciInf_le hbdd_inf ⟨τ, hτ_norm⟩).trans hτ_err⟩

/-- Minimal-sample-count (`sInf`) sample-complexity bound:
for $\mathcal{N}(s)$ defined as the minimum of $(2N + 1)(2H + 1)$ over all grids $(N, H, h, q)$
achieving the quotient-distance error bound on $[-s, s]$ in the noiseless regime,
$\mathcal{N}(s) \le C_{\mathrm{growth}} (\log \frac{s C_0^2}{\varepsilon})^{3/2}
(s + \log \frac{s C_0^2}{\varepsilon})$. -/
theorem thmD_sample_complexity_sInf {σ β r : ℝ} (hσ : 0 < σ) (hβ : 0 < β) (hr : 0 < r) :
    ∃ C_growth > 0,
      ∀ {s C₀ γ ε : ℝ} {c : ℤ → ℂ} {f : ℝ → ℂ} {p : ℤ → ℝ},
        1 ≤ s →
        (∀ n : ℤ, ‖c n‖ ≤ C₀) →
        HasShiftExpansion ⊤ β (gaussianPhi σ) c f →
        StrictMono p → Tendsto p atTop atTop → Tendsto p atBot atBot →
        0 < γ → (∀ k : ℤ, γ ≤ ‖f (p k)‖) → (∀ k : ℤ, p (k + 1) - p k ≤ r) →
        0 < ε →
        ε ≤ min (γ ^ 2 / (2 * Real.sqrt 8))
          (γ ^ 3 / (4 * linfNormOn (Set.Icc (-s) s) f)) →
        Real.exp 1 ≤ s * C₀ ^ 2 / ε →
        let N_min : ℕ := sInf {M : ℕ | ∃ (J N H : ℕ) (h : ℝ) (q : Fin J → ℝ),
          M = (2 * N + 1) * (2 * H + 1) ∧ 2 ≤ J ∧ 0 < h ∧
          (⨅ τ : {z : ℂ // ‖z‖ = 1},
            linfNormOn (Set.Icc (-s) s)
              (fun t ↦ f t - τ.1 * numericalApproxRoutine σ β h N H
                (noisySpectrogram σ β h f (fun _ _ ↦ 0)) q t)) ≤
            32 * (max 1 (linfNormOn (Set.Icc (-s) s) f ^ 2) / min γ (γ ^ 5)) * (ε + ε ^ 2)}
        (N_min : ℝ) ≤
          C_growth * (Real.log (s * C₀ ^ 2 / ε)) ^ (3 / 2 : ℝ) *
            (s + Real.log (s * C₀ ^ 2 / ε)) := by
  obtain ⟨C_growth, hCg_pos, hD⟩ := thmD_sample_complexity hσ hβ hr
  refine ⟨C_growth, hCg_pos, ?_⟩
  intro s C₀ γ ε c f p hs1 hc hf hp_mono hp_top hp_bot hγ hfp hmesh hε_pos hε_hi hratio
  dsimp only
  obtain ⟨J, N, H, h, q, hJ2, hh_pos, hcount, _, hinf_err⟩ :=
    hD hs1 hc hf hp_mono hp_top hp_bot hγ hfp hmesh hε_pos hε_hi hratio
  have hmem : (2 * N + 1) * (2 * H + 1) ∈ {M : ℕ | ∃ (J N H : ℕ) (h : ℝ) (q : Fin J → ℝ),
      M = (2 * N + 1) * (2 * H + 1) ∧ 2 ≤ J ∧ 0 < h ∧
      (⨅ τ : {z : ℂ // ‖z‖ = 1},
        linfNormOn (Set.Icc (-s) s)
          (fun t ↦ f t - τ.1 * numericalApproxRoutine σ β h N H
            (noisySpectrogram σ β h f (fun _ _ ↦ 0)) q t)) ≤
        32 * (max 1 (linfNormOn (Set.Icc (-s) s) f ^ 2) / min γ (γ ^ 5)) * (ε + ε ^ 2)} :=
    ⟨J, N, H, h, q, rfl, hJ2, hh_pos, hinf_err⟩
  have hsInf_le : ((sInf {M : ℕ | ∃ (J N H : ℕ) (h : ℝ) (q : Fin J → ℝ),
      M = (2 * N + 1) * (2 * H + 1) ∧ 2 ≤ J ∧ 0 < h ∧
      (⨅ τ : {z : ℂ // ‖z‖ = 1},
        linfNormOn (Set.Icc (-s) s)
          (fun t ↦ f t - τ.1 * numericalApproxRoutine σ β h N H
            (noisySpectrogram σ β h f (fun _ _ ↦ 0)) q t)) ≤
        32 * (max 1 (linfNormOn (Set.Icc (-s) s) f ^ 2) / min γ (γ ^ 5)) * (ε + ε ^ 2)} : ℕ) : ℝ) ≤
      ((2 * N + 1) * (2 * H + 1) : ℝ) := by
    exact_mod_cast Nat.sInf_le hmem
  exact hsInf_le.trans (by exact_mod_cast hcount)

/-! ### 5. Joint Non-Vacuity Witnesses on a Genuine Complex Non-$L^2$ Signal -/

private lemma exp_neg_half_gt_half : (1 / 2 : ℝ) < Real.exp (-1 / 2) := by
  have hexp_sq : Real.exp (1 / 2 : ℝ) ^ 2 = Real.exp 1 := by
    rw [← Real.exp_nat_mul]; norm_num
  have hexp_half_lt2 : Real.exp (1 / 2 : ℝ) < 2 := by
    have hlt4 : Real.exp (1 / 2 : ℝ) ^ 2 < 2 ^ 2 :=
      hexp_sq.symm ▸ (Real.exp_one_lt_d9.trans (by norm_num))
    nlinarith [Real.exp_pos (1 / 2 : ℝ)]
  rw [show (-1 / 2 : ℝ) = -(1 / 2) by ring, Real.exp_neg, ← one_div]
  exact one_div_lt_one_div_of_lt (Real.exp_pos _) hexp_half_lt2

/-- Canonical non-real, non-$L^2$ witness signal $f \in V_1^\infty(\varphi^1)$ with defining
sequence $c_n = 1 + i \mathbf{1}_{\text{Even}(n)} \in \ell^\infty(\mathbb{Z}) \setminus
\ell^2(\mathbb{Z})$: satisfies $\forall t \in \mathbb{R}$, $\mathrm{Im}(f(t)) > 0$,
$\frac{1}{2} \le |f(t)|$, and $f \notin L^2(\mathbb{R})$. -/
theorem witness_complex_nonL2_signal :
    let c : ℤ → ℂ := fun n ↦ 1 + if Even n then Complex.I else 0
    let f : ℝ → ℂ := fun t ↦ ∑' n : ℤ, c n * gaussianPhi 1 (t - (n : ℝ))
    (∀ n : ℤ, ‖c n‖ ≤ Real.sqrt 2) ∧
    HasShiftExpansion ⊤ 1 (gaussianPhi 1) c f ∧
    (∀ t : ℝ, 0 < (f t).im) ∧
    (∀ t : ℝ, 1 / 2 ≤ ‖f t‖) ∧
    ¬ MemLp f 2 volume := by
  intro c f
  have hc_bd : ∀ n : ℤ, ‖c n‖ ≤ Real.sqrt 2 := fun n ↦ by
    dsimp only [c]
    by_cases hn : Even n
    · simp only [hn, ↓reduceIte]
      have hsq : ‖(1 : ℂ) + Complex.I‖ ^ 2 = 2 := by
        rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]; norm_num
      exact (Real.sqrt_sq (norm_nonneg _)).symm.trans_le (by rw [hsq])
    · simp only [hn, ↓reduceIte, add_zero, norm_one]
      exact (Real.le_sqrt zero_le_one zero_le_two).mpr (by norm_num)
  have hc_mem : Memℓp c ⊤ := memℓp_infty ⟨Real.sqrt 2, by rintro _ ⟨n, rfl⟩; exact hc_bd n⟩
  have hphi_wiener : Gabor.MemWienerShiftSpace (gaussianPhi 1) :=
    Gabor.memWienerShiftSpace_of_exp_decay (continuous_gaussianPhi 1).aestronglyMeasurable
      zero_lt_one (Real.exp_pos (1 / 2 : ℝ)).le fun t ↦ by
        rw [norm_gaussianPhi, ← Real.exp_add]; refine Real.exp_le_exp.mpr ?_
        have hsq : 0 ≤ (|t| - 1) ^ 2 / 2 := by positivity
        have habs : |t| ^ 2 = t ^ 2 := sq_abs t
        linarith
  have hsum_abs : ∀ t : ℝ, Summable (fun n : ℤ ↦ ‖gaussianPhi 1 (t - (n : ℝ))‖) := fun t ↦ by
    obtain ⟨_, _, hM⟩ := hphi_wiener.summable_shift_scaled zero_lt_one
    have hcomp : ((fun k : ℤ ↦ ‖gaussianPhi 1 (t + 1 * (k : ℝ))‖) ∘ Equiv.neg ℤ) =
        fun n : ℤ ↦ ‖gaussianPhi 1 (t - (n : ℝ))‖ := by
      funext n; simp [Function.comp_apply, sub_eq_add_neg]
    rw [← hcomp]
    exact (Equiv.neg ℤ).summable_iff.mpr (hM t).1
  have hsum_term : ∀ t : ℝ, Summable (fun n : ℤ ↦ c n * gaussianPhi 1 (t - (n : ℝ))) := fun t ↦
    ((hsum_abs t).mul_left (Real.sqrt 2)).of_norm_bounded fun n ↦ by
      rw [norm_mul]; exact mul_le_mul_of_nonneg_right (hc_bd n) (norm_nonneg _)
  have hf_exp : HasShiftExpansion ⊤ 1 (gaussianPhi 1) c f := by
    refine ⟨hc_mem, fun t ↦ ?_⟩
    simpa only [one_mul] using (hsum_term t).hasSum
  have him_pos : ∀ t : ℝ, 0 < (f t).im := fun t ↦ by
    have him_eq : (∑' n : ℤ, c n * gaussianPhi 1 (t - (n : ℝ))).im =
        ∑' n : ℤ, (c n * gaussianPhi 1 (t - (n : ℝ))).im :=
      Complex.imCLM.map_tsum (hsum_term t)
    dsimp only [f]
    rw [him_eq]
    have hsummable_im : Summable fun n : ℤ ↦ (c n * gaussianPhi 1 (t - (n : ℝ))).im :=
      ((hsum_term t).norm.of_nonneg_of_le (fun _ ↦ abs_nonneg _)
        fun n ↦ Complex.abs_im_le_norm _) |>.of_abs
    have hterm_nn : ∀ n : ℤ, 0 ≤ (c n * gaussianPhi 1 (t - (n : ℝ))).im := fun n ↦ by
      rw [gaussianPhi_apply, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, mul_zero,
        zero_add]
      by_cases hn : Even n
      · simp only [c, hn, ↓reduceIte, Complex.add_im, Complex.one_im, Complex.I_im, zero_add]
        positivity
      · simp [c, hn]
    have h0_pos : 0 < (c 0 * gaussianPhi 1 (t - (0 : ℤ))).im := by
      have h0_ite : (if Even (0 : ℤ) then Complex.I else 0) = Complex.I := by
        simp [show Even (0 : ℤ) from ⟨0, rfl⟩]
      dsimp only [c]
      rw [h0_ite, Int.cast_zero, sub_zero, gaussianPhi_apply,
        Complex.mul_im, Complex.add_im, Complex.one_im, Complex.I_im, zero_add,
        Complex.ofReal_re, Complex.ofReal_im, mul_zero, zero_add, one_mul]
      exact Real.exp_pos _
    exact h0_pos.trans_le (hsummable_im.le_tsum 0 fun n _ ↦ hterm_nn n)
  have hnorm_ge : ∀ t : ℝ, 1 / 2 ≤ ‖f t‖ := fun t ↦ by
    have hre_eq : (∑' n : ℤ, c n * gaussianPhi 1 (t - (n : ℝ))).re =
        ∑' n : ℤ, (c n * gaussianPhi 1 (t - (n : ℝ))).re :=
      Complex.reCLM.map_tsum (hsum_term t)
    dsimp only [f]
    have hsummable_re : Summable fun n : ℤ ↦ (c n * gaussianPhi 1 (t - (n : ℝ))).re :=
      ((hsum_term t).norm.of_nonneg_of_le (fun _ ↦ abs_nonneg _)
        fun n ↦ Complex.abs_re_le_norm _) |>.of_abs
    have hterm_re : ∀ n : ℤ,
        (c n * gaussianPhi 1 (t - (n : ℝ))).re = Real.exp (-(t - n) ^ 2 / (2 * 1 ^ 2)) :=
      fun n ↦ by
        rw [gaussianPhi_apply, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, mul_zero,
          sub_zero]
        have hcre : (c n).re = 1 := by
          by_cases hn : Even n <;> simp [c, hn]
        rw [hcre, one_mul]
    have hterm_nn : ∀ n : ℤ, 0 ≤ (c n * gaussianPhi 1 (t - (n : ℝ))).re := fun n ↦ by
      rw [hterm_re n]; exact (Real.exp_pos _).le
    let k : ℤ := ⌊t⌋
    have hk_le : 0 ≤ t - (k : ℝ) ∧ t - (k : ℝ) < 1 :=
      ⟨sub_nonneg.mpr (Int.floor_le t), sub_lt_iff_lt_add'.mpr (Int.lt_floor_add_one t)⟩
    have hsq_le : (t - (k : ℝ)) ^ 2 ≤ 1 := by nlinarith [hk_le.1, hk_le.2]
    have hk_ge : (1 / 2 : ℝ) ≤ (c k * gaussianPhi 1 (t - (k : ℝ))).re := by
      rw [hterm_re k]
      refine exp_neg_half_gt_half.le.trans (Real.exp_le_exp.mpr ?_)
      linarith
    have hle_re : (1 / 2 : ℝ) ≤ (∑' n : ℤ, c n * gaussianPhi 1 (t - (n : ℝ))).re :=
      hk_ge.trans (hre_eq ▸ hsummable_re.le_tsum k fun n _ ↦ hterm_nn n)
    exact hle_re.trans ((le_abs_self _).trans (Complex.abs_re_le_norm _))
  have hnot_L2 : ¬ MemLp f 2 volume := by
    intro hf2
    have hint_sq : Integrable (fun t : ℝ ↦ ‖f t‖ ^ 2) volume := hf2.norm.integrable_sq
    set M : ℝ := 4 * (∫ t : ℝ, ‖f t‖ ^ 2) + 8
    have hM_pos : 0 < M := by
      have : 0 ≤ ∫ t : ℝ, ‖f t‖ ^ 2 := integral_nonneg fun _ ↦ sq_nonneg _
      linarith
    have hset_le : ∫ t in Set.Icc (0 : ℝ) M, (1 / 4 : ℝ) ≤ ∫ t in Set.Icc (0 : ℝ) M, ‖f t‖ ^ 2 :=
      setIntegral_mono_on (Continuous.integrableOn_Icc continuous_const) hint_sq.integrableOn
        measurableSet_Icc fun t _ ↦ by
          have := hnorm_ge t
          nlinarith
    rw [setIntegral_const, smul_eq_mul, Real.volume_real_Icc, sub_zero,
      max_eq_left hM_pos.le] at hset_le
    have hle_full : ∫ t in Set.Icc (0 : ℝ) M, ‖f t‖ ^ 2 ≤ ∫ t : ℝ, ‖f t‖ ^ 2 :=
      setIntegral_le_integral hint_sq (.of_forall fun _ ↦ sq_nonneg _)
    linarith
  exact ⟨hc_bd, hf_exp, him_pos, hnorm_ge, hnot_L2⟩

/-- **Joint non-vacuity for the main reconstruction, stability, and sampling results**: the
genuine complex non-$L^2$ signal `f` from `witness_complex_nonL2_signal` ($\sigma = \beta = 1$)
simultaneously satisfies all hypotheses of `thmA_explicit_reconstruction`, `thmB_stability` (with
$g = 2f$), `thmC_numerical_approx`, and `thmD_sample_complexity` (with bi-infinite integer
partition $p_k = k$, $r = 1$, $\gamma = \frac{1}{2}$). -/
theorem thmA_to_D_joint_nonvacuity :
    ∃ (f : ℝ → ℂ) (c : ℤ → ℂ) (τA τB : ℂ),
      HasShiftExpansion ⊤ 1 (gaussianPhi 1) c f ∧
      (∀ t : ℝ, 0 < (f t).im) ∧ ¬ MemLp f 2 volume ∧
      ‖τA‖ = 1 ∧ ‖τB‖ = 1 ∧
      SatisfiesCondP f (![-1, 0, 1] : Fin 3 → ℝ) (1 / 2) ∧
      (∀ t ∈ Set.Icc (-2 : ℝ) 2,
        ‖f t - τB * ((2 : ℂ) • f) t‖ ≤
          ((32 * Real.sqrt 2 / 3) * stabilityConst 1 1) * ((3 : ℝ) - 1) *
            Real.exp (1 ^ 2 / (4 * 1 ^ 2)) *
            (max (linfNormOn (Set.Icc (-2 : ℝ) 2) f ^ 2)
                (linfNormOn (Set.Icc (-2 : ℝ) 2) f +
                  linfNormOn (Set.Icc (-2 : ℝ) 2) ((2 : ℂ) • f)) /
              min (1 / 2 : ℝ) ((1 / 2 : ℝ) ^ 3)) *
            mixedNorm (1 / 2) ⊤
              (fun x s ↦ (((‖gaborTransform 1 f x s‖ ^ 2 -
                ‖gaborTransform 1 ((2 : ℂ) • f) x s‖ ^ 2) : ℝ) : ℂ))) ∧
      (∃ (C_growth : ℝ), 0 < C_growth ∧
        ∀ {s ε : ℝ}, 1 ≤ s → 0 < ε →
          ε ≤ min ((1 / 2 : ℝ) ^ 2 / (2 * Real.sqrt 8))
            ((1 / 2 : ℝ) ^ 3 / (4 * linfNormOn (Set.Icc (-s) s) f)) →
          Real.exp 1 ≤ s * (Real.sqrt 2) ^ 2 / ε →
          ∃ (J N H : ℕ) (h : ℝ) (q : Fin J → ℝ),
            2 ≤ J ∧ 0 < h ∧
            ((2 * N + 1) * (2 * H + 1) : ℝ) ≤
              C_growth * (Real.log (s * (Real.sqrt 2) ^ 2 / ε)) ^ (3 / 2 : ℝ) *
                (s + Real.log (s * (Real.sqrt 2) ^ 2 / ε)) ∧
            (∃ τ : ℂ, ‖τ‖ = 1 ∧
              linfNormOn (Set.Icc (-s) s)
                (fun t ↦ f t - τ * numericalApproxRoutine 1 1 h N H
                  (noisySpectrogram 1 1 h f (fun _ _ ↦ 0)) q t) ≤
                32 * (max 1 (linfNormOn (Set.Icc (-s) s) f ^ 2) /
                  min (1 / 2 : ℝ) ((1 / 2 : ℝ) ^ 5)) * (ε + ε ^ 2))) := by
  let c : ℤ → ℂ := fun n ↦ 1 + if Even n then Complex.I else 0
  let f : ℝ → ℂ := fun t ↦ ∑' n : ℤ, c n * gaussianPhi 1 (t - (n : ℝ))
  obtain ⟨hc_bd, hf_exp, him_pos, hnorm_ge, hnot_L2⟩ := witness_complex_nonL2_signal
  have hf_in : InShiftSpace ⊤ 1 (gaussianPhi 1) f := ⟨c, hf_exp⟩
  have hf0_ne : f 0 ≠ 0 := norm_ne_zero_iff.mp (by linarith [hnorm_ge 0])
  obtain ⟨_, _, τA, hτA_norm, _⟩ :=
    thmA_explicit_reconstruction zero_lt_one zero_lt_one hf_in hf0_ne
  let p : Fin 3 → ℝ := ![-1, 0, 1]
  have hp_mono : StrictMono p := Fin.strictMono_iff_lt_succ.mpr fun i ↦ by
    fin_cases i <;> simp [p]
  have hP : SatisfiesCondP f p (1 / 2) := ⟨by omega, hp_mono, by norm_num, fun j ↦ hnorm_ge (p j)⟩
  let g : ℝ → ℂ := (2 : ℂ) • f
  have hg_in : InShiftSpace ⊤ 1 (gaussianPhi 1) g := by
    refine ⟨fun n ↦ 2 * c n, hc_mem_scale c hf_exp.1, fun t ↦ ?_⟩
    have hs := (hf_exp.2 t).mul_left (2 : ℂ)
    refine hs.congr_fun fun n ↦ by dsimp only [c]; simp [mul_assoc]
  have hr_eq : condPMesh hP.1 p = 1 := by
    rw [condPMesh_def]
    refine le_antisymm
      (Finset.sup'_le _ _ fun j _ ↦ by fin_cases j <;> simp [p]) ?_
    exact (Finset.le_sup' (fun j : Fin 2 ↦ p ⟨j.1 + 1, by omega⟩ - p ⟨j.1, by omega⟩)
      (Finset.mem_univ 0)).trans_eq' (by simp [p])
  have hI_eq : Set.Icc (p ⟨0, by omega⟩ - condPMesh hP.1 p)
      (p ⟨3 - 1, by omega⟩ + condPMesh hP.1 p) = Set.Icc (-2 : ℝ) 2 := by
    rw [hr_eq]
    have hp0 : p ⟨0, by omega⟩ = -1 := by simp [p]
    have hp2 : p ⟨3 - 1, by omega⟩ = 1 := by simp [p]
    rw [hp0, hp2]
    ring_nf
  obtain ⟨τB, hτB_norm, hB_bd⟩ := thm_main_stability zero_lt_one zero_lt_one hP hf_in hg_in
  have hB_bd' := hB_bd
  rw [hI_eq, hr_eq] at hB_bd'
  have hbdd_I : BddAbove (Set.range fun t : Set.Icc (-2 : ℝ) 2 ↦ ‖f t.1 - τB * g t.1‖) := by
    obtain ⟨_, Mf, _, hMf⟩ := continuous_and_bdd_of_inShiftSpace_top zero_lt_one zero_lt_one hf_in
    obtain ⟨_, Mg, _, hMg⟩ := continuous_and_bdd_of_inShiftSpace_top zero_lt_one zero_lt_one hg_in
    exact ⟨Mf + Mg, by
      rintro _ ⟨t, rfl⟩
      exact (norm_sub_le _ _).trans
        (by rw [norm_mul, hτB_norm, one_mul]; exact add_le_add (hMf t.1) (hMg t.1))⟩
  obtain ⟨C_growth, hCg_pos, hD⟩ := thmD_sample_complexity zero_lt_one zero_lt_one zero_lt_one
  have hpZ_mono : StrictMono (fun k : ℤ ↦ (k : ℝ)) := fun _ _ h ↦ Int.cast_lt.mpr h
  have hpZ_top : Tendsto (fun k : ℤ ↦ (k : ℝ)) atTop atTop := tendsto_intCast_atTop_atTop
  have hpZ_bot : Tendsto (fun k : ℤ ↦ (k : ℝ)) atBot atBot :=
    tendsto_atBot_atBot.mpr fun b ↦
      ⟨⌊b⌋, fun k hk ↦ (Int.cast_le.mpr hk).trans (Int.floor_le b)⟩
  refine ⟨f, c, τA, τB, hf_exp, him_pos, hnot_L2, hτA_norm, hτB_norm, hP,
    fun t ht ↦ (norm_le_linfNormOn hbdd_I ht).trans hB_bd', C_growth, hCg_pos, ?_⟩
  intro s ε hs1 hε_pos hε_hi hratio
  obtain ⟨J, N, H, h, q, hJ2, hh_pos, hcount, hτD, _⟩ :=
    hD hs1 hc_bd hf_exp hpZ_mono hpZ_top hpZ_bot (by norm_num) (fun k ↦ hnorm_ge k)
      (fun k ↦ by push_cast; norm_num) hε_pos hε_hi hratio
  exact ⟨J, N, H, h, q, hJ2, hh_pos, hcount, hτD⟩
where
  hc_mem_scale (c : ℤ → ℂ) (hc : Memℓp c ⊤) : Memℓp (fun n : ℤ ↦ 2 * c n) ⊤ := by
    obtain ⟨C, hC⟩ := hc.bddAbove
    refine memℓp_infty ⟨2 * C, ?_⟩
    rintro _ ⟨n, rfl⟩
    dsimp only
    rw [norm_mul, Complex.norm_ofNat]
    exact mul_le_mul_of_nonneg_left (hC ⟨n, rfl⟩) zero_le_two

/-- Non-vacuity witness for `thm_numerical_sampling_repaired`: on the
genuine complex non-$L^2$ signal $f \in V_1^\infty(\varphi^1)$ from `witness_complex_nonL2_signal`
with $\gamma = \frac{1}{4}$, $s = 1$, $r = 1$, zero noise $\eta = 0$, and $p = (-1, 0, 1)$,
explicit grid parameters $(h, H, N)$ satisfy every assumption of `thm_numerical_sampling_repaired`,
satisfy `IsAlgoDetectedPartition` with $\tilde{\gamma} = \frac{3}{2}\gamma^2$, and yield
`AlgoReconstructsWithin`. -/
theorem witness_algorithm1_repaired_nonvacuity :
    ∃ (f : ℝ → ℂ) (c : ℤ → ℂ) (D a b L_bd r γ s ε h : ℝ) (H N : ℕ) (p : Fin 3 → ℝ),
      ¬ MemLp f 2 volume ∧ (∀ t : ℝ, 0 < (f t).im) ∧
      HasShiftExpansion ⊤ 1 (gaussianPhi 1) c f ∧
      IsQualitativeErrorBound 1 1 r D a b ∧
      IsAlgoDetectedPartition 1 1 h N H (noisySpectrogram 1 1 h f (fun _ _ ↦ 0))
        r (3 / 2 * γ ^ 2) s p ∧
      AlgoReconstructsWithin 1 1 h γ ε L_bd N H (fun _ _ ↦ 0) f (by omega) p := by
  let c : ℤ → ℂ := fun n ↦ 1 + if Even n then Complex.I else 0
  let f : ℝ → ℂ := fun t ↦ ∑' n : ℤ, c n * gaussianPhi 1 (t - (n : ℝ))
  obtain ⟨hc_bd, hf_exp, him_pos, hnorm_ge, hnot_L2⟩ := witness_complex_nonL2_signal
  obtain ⟨_, Mf, _, hMf_bd⟩ :=
    continuous_and_bdd_of_inShiftSpace_top zero_lt_one zero_lt_one ⟨c, hf_exp⟩
  let L_bd : ℝ := max (Real.sqrt 2) Mf
  have hL_ge : Real.sqrt 2 ≤ L_bd := le_max_left _ _
  have hMf_le : Mf ≤ L_bd := le_max_right _ _
  have hf_L : ∀ t : ℝ, ‖f t‖ ≤ L_bd := fun t ↦ (hMf_bd t).trans hMf_le
  have hc_L : ∀ n : ℤ, ‖c n‖ ≤ L_bd := fun n ↦ (hc_bd n).trans hL_ge
  have hL_pos : 0 < L_bd := lt_of_lt_of_le (Real.sqrt_pos.mpr zero_lt_two) hL_ge
  let r : ℝ := 1
  let γ : ℝ := 1 / 4
  let s : ℝ := 1
  obtain ⟨D, a, b, hqual⟩ :=
    exists_isQualitativeErrorBound zero_lt_one zero_lt_one (by norm_num : (0 : ℝ) < 1)
  have hqual' := hqual
  rw [isQualitativeErrorBound_def] at hqual'
  obtain ⟨hD, ha, hb, hbound⟩ := hqual'
  let ε : ℝ := min (γ ^ 2 / (2 * Real.sqrt 8)) (γ ^ 3 / (4 * L_bd))
  have hε_pos : 0 < ε := by dsimp only [ε, γ]; positivity
  let Q : ℝ := 4 * D * L_bd ^ 2 * (4 * s / r + 1) / ε
  have hQ_pos : 0 < Q := by dsimp only [Q, s, r]; positivity
  let h : ℝ := 1 / Real.log (Q + 1)
  have hlogQ1_pos : 0 < Real.log (Q + 1) := Real.log_pos (by linarith)
  have hh_pos : 0 < h := by dsimp only [h]; positivity
  let H : ℕ := Nat.ceil ((1 / h) * Real.sqrt ((1 / b) * Real.log Q))
  let N : ℕ := Nat.ceil (2 / (1 : ℝ) * (s + r / 2)) + Nat.ceil (max 0 ((1 / a) * Real.log Q))
  let p : Fin 3 → ℝ := ![-1, 0, 1]
  have hp_mono : StrictMono p := Fin.strictMono_iff_lt_succ.mpr fun i ↦ by
    fin_cases i <;> simp [p]
  have hp_mem : ∀ j : Fin 3, p j ∈ Set.Icc (-s) s := fun j ↦ by
    fin_cases j <;> simp [p, s]
  let h0 : ℤ → ℤ → ℝ := fun _ _ ↦ 0
  have h0_norm : noiseOpNorm N H h0 = 0 := by
    rw [noiseOpNorm_def]
    simp only [h0, abs_zero, Finset.sum_const_zero]
    exact Finset.sup'_eq_of_forall _ _ fun _ _ ↦ rfl
  let m : ℕ := Nat.ceil (max 0 ((1 / a) * Real.log Q))
  have hN_eq : N = Nat.ceil (2 / (1 : ℝ) * (s + r / 2)) + m := rfl
  have hm_ge : (1 / a) * Real.log Q ≤ (m : ℝ) :=
    (le_max_right 0 _).trans (Nat.le_ceil _)
  have hF_ge : ∀ j : Fin 3,
      3 / 2 * γ ^ 2 ≤ algoModulusEst 1 1 h N H (noisySpectrogram 1 1 h f h0) (p j) := fun j ↦ by
    have herr := hbound H (η := h0) zero_lt_one hh_pos hc_L hf_exp hN_eq (hp_mem j)
      ⟨le_rfl, zero_le_one⟩
    rw [add_zero, h0_norm, mul_zero, add_zero] at herr
    have hq_id : D * (L_bd ^ 2 * (1 / Q)) = ε / (4 * (4 * s / r + 1)) := by
      dsimp only [Q]; field_simp [hD.ne', hL_pos.ne', hε_pos.ne']
    have ht1 : D * (L_bd ^ 2 * Real.exp (-a * m)) ≤ ε / (4 * (4 * s / r + 1)) := by
      have hle : -a * (m : ℝ) ≤ -Real.log Q := by
        have hm' := mul_le_mul_of_nonneg_left hm_ge ha.le
        rw [← mul_assoc, mul_one_div_cancel ha.ne', one_mul] at hm'
        linarith
      have hexp : Real.exp (-a * m) ≤ 1 / Q :=
        (Real.exp_le_exp.mpr hle).trans_eq (by rw [Real.exp_neg, Real.exp_log hQ_pos, one_div])
      exact (mul_le_mul_of_nonneg_left
        (mul_le_mul_of_nonneg_left hexp (sq_nonneg L_bd)) hD.le).trans_eq hq_id
    have ht2 : D * (L_bd ^ 2 * (1 / (Real.exp (1 / (1 * h)) - 1))) ≤
        ε / (4 * (4 * s / r + 1)) := by
      have hdiv : Real.log (Q + 1) ≤ 1 / (1 * h) := by
        dsimp only [h]; rw [one_mul, one_div_one_div]
      have hexp_ge : Q + 1 ≤ Real.exp (1 / (1 * h)) :=
        (Real.exp_log (by linarith)).symm.trans_le (Real.exp_le_exp.mpr hdiv)
      have hinv : 1 / (Real.exp (1 / (1 * h)) - 1) ≤ 1 / Q :=
        one_div_le_one_div_of_le hQ_pos (by linarith)
      exact (mul_le_mul_of_nonneg_left
        (mul_le_mul_of_nonneg_left hinv (sq_nonneg L_bd)) hD.le).trans_eq hq_id
    have ht3 : D * (L_bd ^ 2 * Real.exp (-b * (H * h) ^ 2)) ≤ ε / (4 * (4 * s / r + 1)) := by
      have hsq_ge : (1 / b) * Real.log Q ≤ ((H : ℝ) * h) ^ 2 := by
        rcases le_or_gt ((1 / b) * Real.log Q) 0 with hnp | hpos
        · exact hnp.trans (sq_nonneg _)
        · have hHh : Real.sqrt ((1 / b) * Real.log Q) ≤ (H : ℝ) * h := by
            have hm := mul_le_mul_of_nonneg_right (Nat.le_ceil _ : _ ≤ (H : ℝ)) hh_pos.le
            rw [show (1 / h * Real.sqrt ((1 / b) * Real.log Q)) * h =
              Real.sqrt ((1 / b) * Real.log Q) by field_simp [hh_pos.ne']] at hm
            exact hm
          rw [← Real.sq_sqrt hpos.le]
          exact pow_le_pow_left₀ (Real.sqrt_nonneg _) hHh 2
      have hle : -b * ((H : ℝ) * h) ^ 2 ≤ -Real.log Q := by
        have hm := mul_le_mul_of_nonneg_left hsq_ge hb.le
        rw [← mul_assoc, mul_one_div_cancel hb.ne', one_mul] at hm
        linarith
      have hexp : Real.exp (-b * (H * h) ^ 2) ≤ 1 / Q :=
        (Real.exp_le_exp.mpr hle).trans_eq (by rw [Real.exp_neg, Real.exp_log hQ_pos, one_div])
      exact (mul_le_mul_of_nonneg_left
        (mul_le_mul_of_nonneg_left hexp (sq_nonneg L_bd)) hD.le).trans_eq hq_id
    have herr_bd : ‖tensorProd f 0 (p j) -
        dualApproxSum 1 1 h N H (noisySpectrogram 1 1 h f h0) (p j) 0‖ ≤ ε := by
      have hsum3 : D * (L_bd ^ 2 * Real.exp (-a * m) +
          L_bd ^ 2 * (1 / (Real.exp (1 / (1 * h)) - 1)) +
          L_bd ^ 2 * Real.exp (-b * (H * h) ^ 2)) ≤ 3 * (ε / (4 * (4 * s / r + 1))) := by
        linarith
      have h4sr : (1 : ℝ) ≤ 4 * s / r + 1 := by dsimp only [s, r]; norm_num
      have hle_eps : 3 * (ε / (4 * (4 * s / r + 1))) ≤ ε := by
        have hpos1 : 0 ≤ ε := hε_pos.le
        have hden : (4 : ℝ) ≤ 4 * (4 * s / r + 1) := by linarith
        calc 3 * (ε / (4 * (4 * s / r + 1))) ≤ 3 * (ε / 4) :=
              mul_le_mul_of_nonneg_left
                (div_le_div_of_nonneg_left hpos1 (by norm_num) hden) (by norm_num)
          _ ≤ ε := by linarith
      exact herr.trans (hsum3.trans hle_eps)
    have hre_diff := (Complex.abs_re_le_norm _).trans herr_bd
    rw [tensorProd_zero, Complex.sub_re, Complex.ofReal_re, ← approxConstant_def,
      ← algoModulusEst_def] at hre_diff
    have hε_half : ε ≤ γ ^ 2 / 2 := by
      have h1 : ε ≤ γ ^ 2 / (2 * Real.sqrt 8) := min_le_left _ _
      have hsqrt8 : (2 : ℝ) < Real.sqrt 8 := (Real.lt_sqrt zero_le_two).mpr (by norm_num)
      exact h1.trans (div_le_div_of_nonneg_left (sq_nonneg γ) zero_lt_two (by linarith))
    have hfj_sq : (1 / 4 : ℝ) ≤ ‖f (p j)‖ ^ 2 := by
      have h1 := hnorm_ge (p j)
      nlinarith
    have hdiff_lo := (abs_le.mp hre_diff).2
    have hγ_num : 3 / 2 * γ ^ 2 ≤ (1 / 4 : ℝ) - γ ^ 2 / 2 := by dsimp only [γ]; norm_num
    linarith
  have hdet : IsAlgoDetectedPartition 1 1 h N H (noisySpectrogram 1 1 h f h0)
      r (3 / 2 * γ ^ 2) s p :=
    ⟨by omega, hp_mono, hp_mem, hF_ge,
      fun j hj ↦ by
        have : j < 2 := by omega
        interval_cases j <;> simp [p, r],
      fun j hj ↦ by
        obtain rfl : j = 0 := by omega
        simp [p, r]⟩
  have hh_inv : (1 : ℝ) * Real.log (4 * D * L_bd ^ 2 * (4 * s / r + 1) / ε + 1) ≤ 1 / h := by
    dsimp only [h, Q]; rw [one_mul, one_div_one_div]
  have hH_le : (1 / h) * Real.sqrt ((1 / b) * Real.log Q) ≤ (H : ℝ) := Nat.le_ceil _
  have hN_base : Nat.ceil (2 / (1 : ℝ) * (s + r / 2)) ≤ N := Nat.le_add_right _ _
  have hN_le : (Nat.ceil (2 / (1 : ℝ) * (s + r / 2)) : ℝ) +
      (1 / a) * Real.log Q ≤ (N : ℝ) := by
    dsimp only [N]; push_cast; linarith
  have hη_le : noiseOpNorm N H h0 ≤ ε / (4 * h * D * (4 * s / r + 1)) := by
    rw [h0_norm]; positivity
  have hrec := thm_numerical_sampling_repaired zero_lt_one zero_lt_one (by norm_num : (0 : ℝ) < r)
    (by norm_num : (0 : ℝ) < γ) (by norm_num : (0 : ℝ) < s) hh_pos hqual hf_exp hf_L hc_L
    hε_pos (le_rfl) hh_inv hH_le hN_base hN_le hη_le hdet
  exact ⟨f, c, D, a, b, L_bd, r, γ, s, ε, h, H, N, p, hnot_L2, him_pos, hf_exp, hqual, hdet, hrec⟩

end Papers.arxiv_2109_02494
end
