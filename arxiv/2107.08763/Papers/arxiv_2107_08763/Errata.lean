module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Antonious M. Girgis, Deepesh Data, Suhas
   Diggavi, "Renyi Differential Privacy of the Subsampled Shuffle Model in Distributed
   Learning", arXiv:2107.08763 (v1), https://arxiv.org/abs/2107.08763. Public domain dedication
   under CC0 1.0 (https://creativecommons.org/publicdomain/zero/1.0/), provided without
   warranties (see https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications:
   formalized in Lean 4; no endorsement by the original authors is implied. See
   README.md.
-/

public import Papers.arxiv_2107_08763.CldpSgd

/-!
# Intended-Domain Non-Vacuity Witnesses and Source Discrepancy Counterexamples

This module establishes:
1. **Joint intended-domain non-vacuity** (`isUnbiasedBoundedVarLdp_threePointLdp`,
   `isUnbiasedBoundedVarLdp_twoDimThreePoint`, `exists_cldpSgd_intended_domain_nonvacuous`):
   concrete non-degenerate $\varepsilon_0$-LDP unbiased bounded-variance local randomizers on
   $\mathcal{B}_2^1(1)$ and $\mathcal{B}_2^2(1)$ instantiating `IsUnbiasedBoundedVarLdp`, and a
   multi-dimensional CLDP-SGD witness ($d = 2$, $B = 6$, $n = 4$, $k = 2$, $T = 2$) inhabiting
   every hypothesis of `cldpSgd_privacy_and_convergence` on a non-constant convex Lipschitz
   distributed ERM problem.
2. **Source discrepancy counterexamples** (`README.md#formalization-notes`) on genuine
intended-domain
   carriers satisfying
   all standing assumptions of `arXiv:2107.08763v1`:
   - `counterexample_thm_lower_bound_universal` (`thm:lower_bound`, `main_results.tex:31-38`,
     Theorem 2): disproves the universal reading over arbitrary $\varepsilon_0$-LDP mechanisms
     $\mathcal{R}$.
   - `counterexample_app_lower_bound_swapped_mixture` (`app_lower_bound.tex:12`, Section 7):
     disproves the swapped mixture weights $(1 - \gamma)\mu_1(m) + \gamma\mu_0(m)$ on 2RR.
   - `counterexample_lemma8_hardcoded_bound` (`lem:2nd-moment-bound`,
     `app_optimization_performance.tex:11-17`, Lemma 8 / Section 8): disproves the hardcoded
     second-moment display for general randomizers satisfying Conditions (i)–(iv).
   - `counterexample_lemma8_step_b_variance` (`app_optimization_performance.tex:24`, step `(b)`
     of Lemma 8 / Section 8): disproves $\mathbb{E}\|\overline{\mathbf{g}}_t -
     \mathbb{E}[\overline{\mathbf{g}}_t]\|_2^2 \le G_p^2(L)/k$ for $1 \le k < n$ when $G_p^2(L)$
     is the exact supremum variance across $\mathcal{B}_p^d(L)$.
   - `counterexample_lem_Em_decreasing_typo_and_E0_eq` (`lem:E_m-decreasing`,
     `app_ternary_special_case_DD.tex:14-16, 32`, Lemma 10 / Appendix B): disproves literal
     `eq:E_m-decreasing` with $\mathcal{D}_{m+1}''^{(k)}$ in the numerator and the equality
     $E_0 = (e^{\varepsilon_0} - e^{-\varepsilon_0})^\alpha$.
   - `not_bddBelow_rdpToDpEps_of_one_le_delta` (`lem:RDP_DP`, `preliminaries.tex:47`, Lemma 1):
     shows the unconstrained infimum $\inf_{\lambda > 1} \mathrm{rdpToDpEps}(\lambda, 0, \delta)$
     diverges to $-\infty$ when $\delta \ge 1$.

## Source correspondence

From `arXiv:2107.08763v1`:
- `main_results.tex:40-62`, `thm:main-opt-result` (Theorem 3):
  `twoDimThreePointKernel`, `twoDimThreePointDecode`, `isUnbiasedBoundedVarLdp_twoDimThreePoint`,
  `exists_cldpSgd_intended_domain_nonvacuous`.
- `preliminaries.tex:47` (``, Lemma 1):
  `not_bddBelow_rdpToDpEps_of_one_le_delta`.
- `main_results.tex:31-38`, `app_lower_bound.tex:12` (``, Theorem 2 /
  Section 7): `counterexample_thm_lower_bound_universal`,
  `counterexample_app_lower_bound_swapped_mixture`.
- `app_optimization_performance.tex:11-28` (``, Lemma 8 / Section 8):
  `counterexample_lemma8_hardcoded_bound`, `counterexample_lemma8_step_b_variance`.
- `app_ternary_special_case_DD.tex:14-16, 32` (``, Lemma 10 /
  Appendix B): `counterexample_lem_Em_decreasing_typo_and_E0_eq`.
-/

@[expose] public section

open Finset MeasureTheory ProbabilityTheory InformationTheory Optimization
open scoped BigOperators ENNReal NNReal InnerProductSpace

namespace Papers.arxiv_2107_08763

/-! ### 1. Concrete Constant-Variance $\varepsilon_0$-LDP Randomizers & Multi-Dim Non-Vacuity -/

section NonVacuityAndThreePointMechanism

/-- Clamping function onto `[-1, 1]`, used to extend local randomizers totalized outside
`lpBall d 2 1` while preserving $\varepsilon_0$-LDP across the entire ambient space. -/
noncomputable def clampUnit (t : ℝ) : ℝ :=
  max (-1) (min 1 t)

lemma clampUnit_mem_Icc (t : ℝ) : clampUnit t ∈ Set.Icc (-1 : ℝ) 1 := by
  unfold clampUnit
  refine ⟨le_max_left _ _, max_le (by norm_num) (min_le_left _ _)⟩

lemma clampUnit_eq_self {t : ℝ} (ht : |t| ≤ 1) : clampUnit t = t := by
  rcases abs_le.mp ht with ⟨hlo, hhi⟩
  unfold clampUnit
  rw [min_eq_right hhi, max_eq_right hlo]

private lemma thirteen_fifths_le_exp_one : (13 / 5 : ℝ) ≤ Real.exp 1 := by
  have h12 := Real.add_one_le_exp (1 / 12 : ℝ)
  have hp12 : ((13 / 12 : ℝ) ^ 12) ≤ (Real.exp (1 / 12)) ^ 12 :=
    pow_le_pow_left₀ (by norm_num) (by linarith) 12
  have hexp12 : (Real.exp (1 / 12)) ^ 12 = Real.exp 1 := by
    rw [← Real.exp_nat_mul]; norm_num
  linarith [show (13 / 5 : ℝ) ≤ (13 / 12 : ℝ) ^ 12 by norm_num, hp12, hexp12]

/-- Concrete 3-message local randomizer `R : EuclideanSpace ℝ (Fin 1) → Fin 3 → ℝ` taking decoded
values in `{-4, 0, +4}` with probabilities:
- `b = 0` (`-4`): `(8 + u^2 - 4 u) / 32`,
- `b = 1` (`0`): `(8 - u^2) / 16`,
- `b = 2` (`+4`): `(8 + u^2 + 4 u) / 32`,
where `u = clampUnit (x.ofLp 0) ∈ [-1, 1]`.
On `lpBall 1 2 1` (`|x_0| ≤ 1`), `R` is exact unbiased (`E[decode(R(x))] = x`) and has
**constant** conditional variance `E[‖decode(R(x)) - x‖₂^2] = 8` for every `x ∈ lpBall 1 2 1`,
while satisfying `1`-LDP (`max p / min p ≤ 13/5 < e^1`). -/
noncomputable def threePointLdpKernel (x : WithLp 2 (Fin 1 → ℝ)) (b : Fin 3) : ℝ :=
  let u := clampUnit (x.ofLp 0)
  match b with
  | ⟨0, _⟩ => (8 + u ^ 2 - 4 * u) / 32
  | ⟨1, _⟩ => (8 - u ^ 2) / 16
  | ⟨2, _⟩ => (8 + u ^ 2 + 4 * u) / 32

/-- Euclidean decoder `Fin 3 → EuclideanSpace ℝ (Fin 1)` mapping `0 ↦ -4`, `1 ↦ 0`, `2 ↦ +4`. -/
noncomputable def threePointDecode (b : Fin 3) : EuclideanSpace ℝ (Fin 1) :=
  WithLp.toLp 2 fun _ : Fin 1 ↦
    match b with
    | ⟨0, _⟩ => (-4 : ℝ)
    | ⟨1, _⟩ => (0 : ℝ)
    | ⟨2, _⟩ => (4 : ℝ)

lemma isDiscreteMarkovKernel_threePointLdpKernel :
    IsDiscreteMarkovKernel threePointLdpKernel := by
  rw [isDiscreteMarkovKernel_iff_nonneg_and_sum_eq_one]
  refine ⟨fun x b ↦ ?_, fun x ↦ ?_⟩
  · obtain ⟨hlo, hhi⟩ := clampUnit_mem_Icc (x.ofLp 0)
    fin_cases b <;> dsimp [threePointLdpKernel] <;> nlinarith
  · rw [Fin.sum_univ_three]
    dsimp [threePointLdpKernel]
    ring

lemma isLocalDP_threePointLdpKernel : isLocalDP threePointLdpKernel 1 := by
  have hexp_ge := thirteen_fifths_le_exp_one
  rw [isLocalDP_iff_pointwise]
  intro x₁ x₂ b
  obtain ⟨hlo₁, hhi₁⟩ := clampUnit_mem_Icc (x₁.ofLp 0)
  obtain ⟨hlo₂, hhi₂⟩ := clampUnit_mem_Icc (x₂.ofLp 0)
  have hu₁_sq : (clampUnit (x₁.ofLp 0)) ^ 2 ≤ 1 := by nlinarith
  have hu₂_sq : (clampUnit (x₂.ofLp 0)) ^ 2 ≤ 1 := by nlinarith
  fin_cases b
  · dsimp [threePointLdpKernel]
    have hmax : (8 + clampUnit (x₁.ofLp 0) ^ 2 - 4 * clampUnit (x₁.ofLp 0)) / 32 ≤ 13 / 32 := by
      nlinarith
    have hmin : 5 / 32 ≤ (8 + clampUnit (x₂.ofLp 0) ^ 2 - 4 * clampUnit (x₂.ofLp 0)) / 32 := by
      nlinarith
    calc
      (8 + clampUnit (x₁.ofLp 0) ^ 2 - 4 * clampUnit (x₁.ofLp 0)) / 32
        ≤ 13 / 32 := hmax
      _ = (13 / 5 : ℝ) * (5 / 32) := by norm_num
      _ ≤ Real.exp 1 * ((8 + clampUnit (x₂.ofLp 0) ^ 2 - 4 * clampUnit (x₂.ofLp 0)) / 32) :=
          mul_le_mul hexp_ge hmin (by norm_num) (Real.exp_pos 1).le
  · dsimp [threePointLdpKernel]
    have hmax : (8 - clampUnit (x₁.ofLp 0) ^ 2) / 16 ≤ 8 / 16 := by nlinarith
    have hmin : 7 / 16 ≤ (8 - clampUnit (x₂.ofLp 0) ^ 2) / 16 := by nlinarith
    have hratio : (8 / 7 : ℝ) ≤ Real.exp 1 := by linarith
    calc
      (8 - clampUnit (x₁.ofLp 0) ^ 2) / 16 ≤ 8 / 16 := hmax
      _ = (8 / 7 : ℝ) * (7 / 16) := by norm_num
      _ ≤ Real.exp 1 * ((8 - clampUnit (x₂.ofLp 0) ^ 2) / 16) :=
          mul_le_mul hratio hmin (by norm_num) (Real.exp_pos 1).le
  · dsimp [threePointLdpKernel]
    have hmax : (8 + clampUnit (x₁.ofLp 0) ^ 2 + 4 * clampUnit (x₁.ofLp 0)) / 32 ≤ 13 / 32 := by
      nlinarith
    have hmin : 5 / 32 ≤ (8 + clampUnit (x₂.ofLp 0) ^ 2 + 4 * clampUnit (x₂.ofLp 0)) / 32 := by
      nlinarith
    calc
      (8 + clampUnit (x₁.ofLp 0) ^ 2 + 4 * clampUnit (x₁.ofLp 0)) / 32
        ≤ 13 / 32 := hmax
      _ = (13 / 5 : ℝ) * (5 / 32) := by norm_num
      _ ≤ Real.exp 1 * ((8 + clampUnit (x₂.ofLp 0) ^ 2 + 4 * clampUnit (x₂.ofLp 0)) / 32) :=
          mul_le_mul hexp_ge hmin (by norm_num) (Real.exp_pos 1).le

/-- Exact conditional variance of `threePointLdpKernel` on `lpBall 1 2 1`: for every `x` with
`‖x‖₂ ≤ 1`, the conditional variance `∑ b, R x b * ‖decode b - x‖₂^2` is identically `8`. -/
lemma threePointLdpKernel_variance_eq_eight {x : WithLp 2 (Fin 1 → ℝ)}
    (hx : x ∈ lpBall 1 2 1) :
    ∑ b : Fin 3,
        threePointLdpKernel x b *
          ‖threePointDecode b - (WithLp.toLp 2 x.ofLp : EuclideanSpace ℝ (Fin 1))‖ ^ 2 = 8 := by
  have hx_abs : |x.ofLp 0| ≤ 1 := by
    have h1 : ‖x‖ ≤ 1 := mem_lpBall_iff.mp hx
    rwa [PiLp.norm_eq_of_L2, Fin.sum_univ_one, Real.norm_eq_abs, sq_abs,
      Real.sqrt_sq_eq_abs] at h1
  have hclamp : clampUnit (x.ofLp 0) = x.ofLp 0 := clampUnit_eq_self hx_abs
  have hnorm_sub : ∀ b : Fin 3,
      ‖threePointDecode b - (WithLp.toLp 2 x.ofLp : EuclideanSpace ℝ (Fin 1))‖ ^ 2 =
        ((threePointDecode b).ofLp 0 - x.ofLp 0) ^ 2 := fun b ↦ by
    rw [PiLp.norm_eq_of_L2, Real.sq_sqrt (Finset.sum_nonneg fun i _ ↦ sq_nonneg _),
      Fin.sum_univ_one, WithLp.ofLp_sub, Pi.sub_apply, Real.norm_eq_abs, sq_abs]
  simp_rw [hnorm_sub]
  rw [Fin.sum_univ_three]
  dsimp [threePointLdpKernel, threePointDecode]
  rw [hclamp]
  ring

/-- `threePointLdpKernel` satisfies Conditions (i)–(iv) (`IsUnbiasedBoundedVarLdp 2 1 1`) with
exact worst-case variance bound `GpSq = fun _ ↦ 8`. -/
theorem isUnbiasedBoundedVarLdp_threePointLdp :
    IsUnbiasedBoundedVarLdp 2 1 1 threePointLdpKernel threePointDecode (fun _ ↦ 8) := by
  refine ⟨isDiscreteMarkovKernel_threePointLdpKernel, isLocalDP_threePointLdpKernel, ?_, ?_⟩
  · intro x hx j
    fin_cases j
    have hx_abs : |x.ofLp 0| ≤ 1 := by
      have h1 : ‖x‖ ≤ 1 := mem_lpBall_iff.mp hx
      rwa [PiLp.norm_eq_of_L2, Fin.sum_univ_one, Real.norm_eq_abs, sq_abs,
        Real.sqrt_sq_eq_abs] at h1
    rw [Fin.sum_univ_three]
    dsimp [threePointLdpKernel, threePointDecode]
    rw [clampUnit_eq_self hx_abs]
    ring
  · intro x hx
    exact (threePointLdpKernel_variance_eq_eight hx).le

/-- Two-dimensional 6-message local randomizer `WithLp 2 (Fin 2 → ℝ) → Fin 6 → ℝ` that chooses a
coordinate `j = c.val / 3 ∈ Fin 2` uniformly with probability `1 / 2` and applies
`threePointLdpKernel` to coordinate `j` for message `c.val % 3`. -/
noncomputable def twoDimThreePointKernel (x : WithLp 2 (Fin 2 → ℝ)) (c : Fin 6) : ℝ :=
  let u := clampUnit (x.ofLp (if c.val < 3 then 0 else 1))
  let m := c.val % 3
  (1 / 2 : ℝ) *
    (if m = 0 then (8 + u ^ 2 - 4 * u) / 32
    else if m = 1 then (8 - u ^ 2) / 16
    else (8 + u ^ 2 + 4 * u) / 32)

/-- Two-dimensional Euclidean decoder `Fin 6 → EuclideanSpace ℝ (Fin 2)`: scales the decoded
1D coordinate value from `{-4, 0, +4}` by `2` along coordinate `c.val / 3 ∈ Fin 2` to cancel
the `1 / 2` coordinate-sampling probability. -/
noncomputable def twoDimThreePointDecode (c : Fin 6) : EuclideanSpace ℝ (Fin 2) :=
  let coord : Fin 2 := if c.val < 3 then 0 else 1
  let m := c.val % 3
  let v : ℝ := if m = 0 then -8 else if m = 1 then 0 else 8
  WithLp.toLp 2 (fun j : Fin 2 ↦ if j = coord then v else 0)

lemma isDiscreteMarkovKernel_twoDimThreePointKernel :
    IsDiscreteMarkovKernel twoDimThreePointKernel := by
  rw [isDiscreteMarkovKernel_iff_nonneg_and_sum_eq_one]
  refine ⟨fun x c ↦ ?_, fun x ↦ ?_⟩
  · obtain ⟨hlo0, hhi0⟩ := clampUnit_mem_Icc (x.ofLp 0)
    obtain ⟨hlo1, hhi1⟩ := clampUnit_mem_Icc (x.ofLp 1)
    fin_cases c <;> dsimp [twoDimThreePointKernel] <;> norm_num <;> nlinarith
  · rw [Fin.sum_univ_six]
    simp only [twoDimThreePointKernel, Fin.val_zero, Fin.val_one, Fin.val_two]
    norm_num
    ring

lemma isLocalDP_twoDimThreePointKernel : isLocalDP twoDimThreePointKernel 1 := by
  have hexp_ge := thirteen_fifths_le_exp_one
  have hratio : (8 / 7 : ℝ) ≤ Real.exp 1 := by linarith
  rw [isLocalDP_iff_pointwise]
  intro x₁ x₂ c
  have hbnd1 : ∀ j : Fin 2,
      (1 / 2 : ℝ) * ((8 + clampUnit (x₁.ofLp j) ^ 2 - 4 * clampUnit (x₁.ofLp j)) / 32) ≤
        Real.exp 1 *
          ((1 / 2 : ℝ) * ((8 + clampUnit (x₂.ofLp j) ^ 2 - 4 * clampUnit (x₂.ofLp j)) / 32)) := by
    intro j
    obtain ⟨hlo₁, hhi₁⟩ := clampUnit_mem_Icc (x₁.ofLp j)
    obtain ⟨hlo₂, hhi₂⟩ := clampUnit_mem_Icc (x₂.ofLp j)
    have hmax :
        (8 + clampUnit (x₁.ofLp j) ^ 2 - 4 * clampUnit (x₁.ofLp j)) / 32 ≤ 13 / 32 := by
      nlinarith
    have hmin :
        5 / 32 ≤ (8 + clampUnit (x₂.ofLp j) ^ 2 - 4 * clampUnit (x₂.ofLp j)) / 32 := by
      nlinarith
    calc
      (1 / 2 : ℝ) * ((8 + clampUnit (x₁.ofLp j) ^ 2 - 4 * clampUnit (x₁.ofLp j)) / 32)
        ≤ (1 / 2 : ℝ) * (13 / 32) := by linarith
      _ = (13 / 5 : ℝ) * ((1 / 2 : ℝ) * (5 / 32)) := by norm_num
      _ ≤ Real.exp 1 *
            ((1 / 2 : ℝ) * ((8 + clampUnit (x₂.ofLp j) ^ 2 - 4 * clampUnit (x₂.ofLp j)) / 32)) :=
          mul_le_mul hexp_ge (by linarith) (by norm_num) (Real.exp_pos 1).le
  have hbnd2 : ∀ j : Fin 2,
      (1 / 2 : ℝ) * ((8 - clampUnit (x₁.ofLp j) ^ 2) / 16) ≤
        Real.exp 1 * ((1 / 2 : ℝ) * ((8 - clampUnit (x₂.ofLp j) ^ 2) / 16)) := by
    intro j
    obtain ⟨hlo₁, hhi₁⟩ := clampUnit_mem_Icc (x₁.ofLp j)
    obtain ⟨hlo₂, hhi₂⟩ := clampUnit_mem_Icc (x₂.ofLp j)
    have hmax : (8 - clampUnit (x₁.ofLp j) ^ 2) / 16 ≤ 8 / 16 := by nlinarith
    have hmin : 7 / 16 ≤ (8 - clampUnit (x₂.ofLp j) ^ 2) / 16 := by nlinarith
    calc
      (1 / 2 : ℝ) * ((8 - clampUnit (x₁.ofLp j) ^ 2) / 16)
        ≤ (1 / 2 : ℝ) * (8 / 16) := by linarith
      _ = (8 / 7 : ℝ) * ((1 / 2 : ℝ) * (7 / 16)) := by norm_num
      _ ≤ Real.exp 1 * ((1 / 2 : ℝ) * ((8 - clampUnit (x₂.ofLp j) ^ 2) / 16)) :=
          mul_le_mul hratio (by linarith) (by norm_num) (Real.exp_pos 1).le
  have hbnd3 : ∀ j : Fin 2,
      (1 / 2 : ℝ) * ((8 + clampUnit (x₁.ofLp j) ^ 2 + 4 * clampUnit (x₁.ofLp j)) / 32) ≤
        Real.exp 1 *
          ((1 / 2 : ℝ) * ((8 + clampUnit (x₂.ofLp j) ^ 2 + 4 * clampUnit (x₂.ofLp j)) / 32)) := by
    intro j
    obtain ⟨hlo₁, hhi₁⟩ := clampUnit_mem_Icc (x₁.ofLp j)
    obtain ⟨hlo₂, hhi₂⟩ := clampUnit_mem_Icc (x₂.ofLp j)
    have hmax :
        (8 + clampUnit (x₁.ofLp j) ^ 2 + 4 * clampUnit (x₁.ofLp j)) / 32 ≤ 13 / 32 := by
      nlinarith
    have hmin :
        5 / 32 ≤ (8 + clampUnit (x₂.ofLp j) ^ 2 + 4 * clampUnit (x₂.ofLp j)) / 32 := by
      nlinarith
    calc
      (1 / 2 : ℝ) * ((8 + clampUnit (x₁.ofLp j) ^ 2 + 4 * clampUnit (x₁.ofLp j)) / 32)
        ≤ (1 / 2 : ℝ) * (13 / 32) := by linarith
      _ = (13 / 5 : ℝ) * ((1 / 2 : ℝ) * (5 / 32)) := by norm_num
      _ ≤ Real.exp 1 *
            ((1 / 2 : ℝ) * ((8 + clampUnit (x₂.ofLp j) ^ 2 + 4 * clampUnit (x₂.ofLp j)) / 32)) :=
          mul_le_mul hexp_ge (by linarith) (by norm_num) (Real.exp_pos 1).le
  fin_cases c <;>
    · dsimp [twoDimThreePointKernel]
      norm_num
      first | exact hbnd1 0 | exact hbnd2 0 | exact hbnd3 0 |
        exact hbnd1 1 | exact hbnd2 1 | exact hbnd3 1

/-- `twoDimThreePointKernel` satisfies Conditions (i)–(iv) (`IsUnbiasedBoundedVarLdp 2 1 1`) on
$\mathcal{B}_2^2(1)$ with variance bound `GpSq = fun _ ↦ 33`. -/
theorem isUnbiasedBoundedVarLdp_twoDimThreePoint :
    IsUnbiasedBoundedVarLdp 2 1 1 twoDimThreePointKernel twoDimThreePointDecode (fun _ ↦ 33) := by
  refine ⟨isDiscreteMarkovKernel_twoDimThreePointKernel, isLocalDP_twoDimThreePointKernel, ?_, ?_⟩
  · intro x hx j
    have hcoord_abs : ∀ i : Fin 2, |x.ofLp i| ≤ 1 := fun i ↦ by
      have h1 : ‖x‖ ≤ 1 := mem_lpBall_iff.mp hx
      have hsq_i : (x.ofLp i) ^ 2 ≤ ∑ r : Fin 2, ‖x.ofLp r‖ ^ 2 := by
        simpa [Real.norm_eq_abs, sq_abs] using
          Finset.single_le_sum (f := fun r : Fin 2 ↦ ‖x.ofLp r‖ ^ 2)
            (fun _ _ ↦ sq_nonneg _) (Finset.mem_univ i)
      rw [PiLp.norm_eq_of_L2, Real.sqrt_le_one] at h1
      have hsq : |x.ofLp i| ^ 2 ≤ 1 ^ 2 := by rw [sq_abs]; linarith
      exact abs_le.mpr ⟨by nlinarith [abs_nonneg (x.ofLp i)], by nlinarith [abs_nonneg (x.ofLp i)]⟩
    rw [Fin.sum_univ_six]
    fin_cases j <;>
      · simp only [twoDimThreePointKernel, twoDimThreePointDecode]
        norm_num
        rw [clampUnit_eq_self (hcoord_abs _)]
        ring
  · intro x hx
    have h1 : ‖x‖ ≤ 1 := mem_lpBall_iff.mp hx
    rw [PiLp.norm_eq_of_L2, Real.sqrt_le_one, Fin.sum_univ_two] at h1
    simp only [Real.norm_eq_abs, sq_abs] at h1
    have hcoord0 : |x.ofLp 0| ≤ 1 := by
      have hsq : (x.ofLp 0) ^ 2 ≤ 1 := by linarith [sq_nonneg (x.ofLp 1)]
      nlinarith [sq_abs (x.ofLp 0)]
    have hcoord1 : |x.ofLp 1| ≤ 1 := by
      have hsq : (x.ofLp 1) ^ 2 ≤ 1 := by linarith [sq_nonneg (x.ofLp 0)]
      nlinarith [sq_abs (x.ofLp 1)]
    have hnorm_sub : ∀ c : Fin 6,
        ‖twoDimThreePointDecode c - (WithLp.toLp 2 x.ofLp : EuclideanSpace ℝ (Fin 2))‖ ^ 2 =
          ((twoDimThreePointDecode c).ofLp 0 - x.ofLp 0) ^ 2 +
            ((twoDimThreePointDecode c).ofLp 1 - x.ofLp 1) ^ 2 := fun c ↦ by
      rw [PiLp.norm_eq_of_L2, Real.sq_sqrt (Finset.sum_nonneg fun i _ ↦ sq_nonneg _),
        Fin.sum_univ_two]
      simp only [WithLp.ofLp_sub, Pi.sub_apply, Real.norm_eq_abs, sq_abs]
    simp_rw [hnorm_sub]
    rw [Fin.sum_univ_six]
    simp only [twoDimThreePointKernel, twoDimThreePointDecode]
    norm_num
    rw [clampUnit_eq_self hcoord0, clampUnit_eq_self hcoord1]
    nlinarith [sq_nonneg (x.ofLp 0), sq_nonneg (x.ofLp 1)]

/-- Joint intended-domain non-vacuity witness for `cldpSgd_privacy_and_convergence`:
instantiates all hypotheses simultaneously in dimension $d = 2$ ($B = 6, n = 4, k = 2, T = 2$,
$p = g = 2$, $\mathcal{C} = \mathcal{B}_2^2(1)$ of diameter $D = 2$, $L = 1$, $\varepsilon_0 = 1$,
heterogeneous linear loss $f(\theta, x) = x \cdot (\frac{3}{5}\theta_0 + \frac{4}{5}\theta_1)$,
and `twoDimThreePointKernel`) and obtains both the $T$-round $(\varepsilon, \delta)$-DP bound
and the $T$-step last-iterate ERM convergence bound linked via
`sgdExpect_eq_sum_iteratedSubsampledShuffleMech`. -/
theorem exists_cldpSgd_intended_domain_nonvacuous :
    ∃ (Cset : Set (EuclideanSpace ℝ (Fin 2)))
      (f : EuclideanSpace ℝ (Fin 2) → Bool → ℝ)
      (gradMap : EuclideanSpace ℝ (Fin 2) → Bool → EuclideanSpace ℝ (Fin 2))
      (R : WithLp 2 (Fin 2 → ℝ) → Fin 6 → ℝ)
      (decode : Fin 6 → EuclideanSpace ℝ (Fin 2))
      (θ₀ : EuclideanSpace ℝ (Fin 2))
      (D_data : Fin 4 → Bool),
      IsClosed Cset ∧ Convex ℝ Cset ∧ θ₀ ∈ Cset ∧
      (∀ x ∈ Cset, ∀ y ∈ Cset, ‖x - y‖ ≤ 2) ∧
      (∀ (b : Bool) (θ₁ θ₂ : EuclideanSpace ℝ (Fin 2)),
        |f θ₁ b - f θ₂ b| ≤ 1 * ‖(WithLp.toLp 2 (θ₁.ofLp - θ₂.ofLp) : WithLp 2 (Fin 2 → ℝ))‖) ∧
      (∀ (θ : EuclideanSpace ℝ (Fin 2)) (b : Bool),
        gradMap θ b ∈ hilbertSubdiff (fun z ↦ f z b) θ) ∧
      f θ₀ true ≠ f θ₀ false ∧
      IsUnbiasedBoundedVarLdp 2 1 1 R decode (fun _ ↦ 33) ∧
      (∀ delta : ℝ, 0 < delta →
        isCentralDP
          (iteratedSubsampledShuffleMech 4 2 R
            (fun t tr x ↦ cldpClip 1
              (WithLp.toLp 2 (gradMap (sgdTraj Cset
                (fun s ↦ 2 / (Real.sqrt (lpToL2Factor 2 2 * 1 ^ 2 + 33 / ((2 / 4 : ℝ) * 4)) *
                  Real.sqrt ((s + 1 : ℕ) : ℝ)))
                (fun _ _ h ↦ decodeHistogramAvg decode h) θ₀ t tr) x).ofLp)) 2)
          (cldpSgdOptimalEps 4 2 2 1 delta) delta) ∧
      (let η : ℕ → ℝ := fun s ↦
        2 / (Real.sqrt (lpToL2Factor 2 2 * 1 ^ 2 + 33 / ((2 / 4 : ℝ) * 4)) *
          Real.sqrt ((s + 1 : ℕ) : ℝ))
      let gradVal : ℕ → EuclideanSpace ℝ (Fin 2) → histogramSet 6 2 → EuclideanSpace ℝ (Fin 2) :=
        fun _ _ h ↦ decodeHistogramAvg decode h
      let stepProb : ℕ → EuclideanSpace ℝ (Fin 2) → histogramSet 6 2 → ℝ :=
        fun _ θ ↦ subsampledShuffleMech 4 2 R
          (fun i ↦ cldpClip 1 (WithLp.toLp 2 (gradMap θ (D_data i)).ofLp))
      let clientMap : (t : ℕ) → (Fin t → histogramSet 6 2) → Bool → WithLp 2 (Fin 2 → ℝ) :=
        fun t tr x ↦
          cldpClip 1 (WithLp.toLp 2 (gradMap (sgdTraj Cset η gradVal θ₀ t tr) x).ofLp)
      sgdExpect Cset η gradVal stepProb θ₀ 2 (ermObj f D_data) =
        (∑ tr : Fin 2 → histogramSet 6 2,
          iteratedSubsampledShuffleMech 4 2 R clientMap 2 D_data tr *
            ermObj f D_data (sgdTraj Cset η gradVal θ₀ 2 tr)) ∧
      sgdExpect Cset η gradVal stepProb θ₀ 2 (ermObj f D_data) - ermObj f D_data 0 ≤
        2 * 2 * Real.sqrt (lpToL2Factor 2 2 * 1 ^ 2 + 33 / ((2 / 4 : ℝ) * 4)) *
          ((2 + Real.log 2) / Real.sqrt 2)) := by
  let Cset : Set (EuclideanSpace ℝ (Fin 2)) := Metric.closedBall 0 1
  let signBool : Bool → ℝ := fun b ↦ if b then 1 else -1
  let dir : Fin 2 → ℝ := ![3 / 5, 4 / 5]
  let f : EuclideanSpace ℝ (Fin 2) → Bool → ℝ := fun θ b ↦
    signBool b * ((3 / 5 : ℝ) * θ.ofLp 0 + (4 / 5 : ℝ) * θ.ofLp 1)
  let gradMap : EuclideanSpace ℝ (Fin 2) → Bool → EuclideanSpace ℝ (Fin 2) :=
    fun _ b ↦ WithLp.toLp 2 (fun i : Fin 2 ↦ signBool b * dir i)
  let θ₀ : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![3 / 5, 4 / 5]
  let D_data : Fin 4 → Bool := fun i ↦ i.val < 3
  have hclosed : IsClosed Cset := Metric.isClosed_closedBall
  have hconv : Convex ℝ Cset := convex_closedBall 0 1
  have hθ₀ : θ₀ ∈ Cset := by
    rw [Metric.mem_closedBall, dist_zero_right, PiLp.norm_eq_of_L2, Fin.sum_univ_two]
    simp only [θ₀, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one,
      Real.norm_eq_abs, sq_abs]
    norm_num
  have h0_mem : (0 : EuclideanSpace ℝ (Fin 2)) ∈ Cset :=
    Metric.mem_closedBall_self zero_le_one
  have hdiam : ∀ x ∈ Cset, ∀ y ∈ Cset, ‖x - y‖ ≤ 2 := fun x hx y hy ↦ by
    rw [Metric.mem_closedBall, dist_zero_right] at hx hy
    calc
      ‖x - y‖ ≤ ‖x‖ + ‖y‖ := norm_sub_le x y
      _ ≤ 1 + 1 := add_le_add hx hy
      _ = 2 := by norm_num
  have hdual : (2 : ℝ≥0∞)⁻¹ + (2 : ℝ≥0∞)⁻¹ = 1 := ENNReal.inv_two_add_inv_two
  have hLip : ∀ (b : Bool) (θ₁ θ₂ : EuclideanSpace ℝ (Fin 2)),
      |f θ₁ b - f θ₂ b| ≤ 1 * ‖(WithLp.toLp 2 (θ₁.ofLp - θ₂.ofLp) : WithLp 2 (Fin 2 → ℝ))‖ := by
    intro b θ₁ θ₂
    set w : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 (fun i : Fin 2 ↦ signBool b * dir i)
    set z : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 (θ₁.ofLp - θ₂.ofLp)
    have hnorm_w : ‖w‖ = 1 := by
      rw [PiLp.norm_eq_of_L2, Fin.sum_univ_two]
      simp only [w, dir, signBool, Matrix.cons_val_zero, Matrix.cons_val_one]
      cases b <;> norm_num
    have hinner : ⟪w, z⟫_ℝ = f θ₁ b - f θ₂ b := by
      rw [PiLp.inner_apply, Fin.sum_univ_two]
      simp only [w, z, f, dir, signBool, Pi.sub_apply, Matrix.cons_val_zero, Matrix.cons_val_one]
      cases b <;> simp <;> ring
    have hcs := abs_real_inner_le_norm w z
    rw [hinner, hnorm_w, one_mul] at hcs
    simpa [z] using hcs
  have hgrad : ∀ (θ : EuclideanSpace ℝ (Fin 2)) (b : Bool),
      gradMap θ b ∈ hilbertSubdiff (fun z ↦ f z b) θ := by
    intro θ b
    rw [mem_hilbertSubdiff_iff]
    intro y
    rw [PiLp.inner_apply, Fin.sum_univ_two]
    dsimp [f, gradMap, dir]
    simp only [conj_trivial]
    ring_nf
    exact le_rfl
  have hmain := cldpSgd_privacy_and_convergence
    (X := Bool) (d := 2) (B := 6) (n := 4) (k := 2) (T := 2) (p := 2) (g := 2)
    (by norm_num) (by norm_num) hdual (by omega) (by omega) (by omega)
    hclosed hconv (D := 2) (L := 1) (ε₀ := 1) (by norm_num) zero_lt_one zero_le_one
    hdiam hLip gradMap hgrad isUnbiasedBoundedVarLdp_twoDimThreePoint hθ₀
  refine ⟨Cset, f, gradMap, twoDimThreePointKernel, twoDimThreePointDecode, θ₀, D_data,
    hclosed, hconv, hθ₀, hdiam, hLip, hgrad, ?_, isUnbiasedBoundedVarLdp_twoDimThreePoint, ?_, ?_⟩
  · dsimp [f, signBool, θ₀]; norm_num
  · intro delta hdelta
    simpa using (hmain.1 delta hdelta).2
  · simpa using hmain.2 D_data 0 h0_mem

end NonVacuityAndThreePointMechanism

/-! ### 2. Compiling Counterexamples for Source Discrepancies (`arXiv:2107.08763v1`) -/

section SourceErrataCounterexamples

/-- For any $\delta \ge 1$ and $\varepsilon \equiv 0$ (witnessed by any constant mechanism),
`rdpToDpEps lam 0 delta` diverges to $-\infty$ as $\lambda \to 1^+$, so the unconstrained infimum
over $\lambda > 1$ is not bounded below (`¬ BddBelow`) unless $\delta < 1$. -/
theorem not_bddBelow_rdpToDpEps_of_one_le_delta {delta : ℝ} (hdelta : 1 ≤ delta) :
    ¬ BddBelow ((fun lam : ℝ ↦ rdpToDpEps lam 0 delta) '' Set.Ioi 1) := by
  intro ⟨B, hB⟩
  have hlog_inv : Real.log (1 / delta) ≤ 0 := by
    rw [one_div, Real.log_inv, neg_nonpos]
    exact Real.log_nonneg hdelta
  have hnot : ∀ N : ℕ, 1 ≤ N →
      rdpToDpEps (1 + 1 / (N : ℝ)) 0 delta ≤ -Real.log ((N : ℝ) + 1) := by
    intro N hN
    have hN_pos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr hN
    set lam : ℝ := 1 + 1 / (N : ℝ)
    have hlam_gt1 : 1 < lam := by dsimp [lam]; linarith [one_div_pos.mpr hN_pos]
    have hlam1_eq : lam - 1 = 1 / (N : ℝ) := by dsimp [lam]; ring
    have h1_sub : 1 - 1 / lam = 1 / ((N : ℝ) + 1) := by
      dsimp [lam]
      field_simp [hN_pos.ne']
      ring
    have hlog_lam_nn : 0 ≤ Real.log lam := Real.log_nonneg hlam_gt1.le
    rw [rdpToDpEps_def, zero_add, hlam1_eq, h1_sub]
    have hsplit :
        (Real.log (1 / delta) + (1 / (N : ℝ)) * Real.log (1 / ((N : ℝ) + 1)) - Real.log lam) /
            (1 / (N : ℝ)) =
          (N : ℝ) * Real.log (1 / delta) - Real.log ((N : ℝ) + 1) - (N : ℝ) * Real.log lam := by
      rw [one_div ((N : ℝ) + 1), Real.log_inv]
      field_simp [hN_pos.ne']
      ring
    rw [hsplit]
    have hterm1 : (N : ℝ) * Real.log (1 / delta) ≤ 0 :=
      mul_nonpos_of_nonneg_of_nonpos hN_pos.le hlog_inv
    have hterm3 : 0 ≤ (N : ℝ) * Real.log lam := mul_nonneg hN_pos.le hlog_lam_nn
    linarith
  obtain ⟨N, hN⟩ := exists_nat_gt (max 1 (Real.exp (-B + 1)))
  have hN1 : 1 ≤ N := by
    have : (1 : ℝ) < (N : ℝ) := lt_of_le_of_lt (le_max_left _ _) hN
    exact_mod_cast this.le
  have hN_pos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr hN1
  have hExp_lt : Real.exp (-B + 1) < (N : ℝ) + 1 :=
    (lt_of_le_of_lt (le_max_right _ _) hN).trans (lt_add_one (N : ℝ))
  have hlog_gt : -B + 1 < Real.log ((N : ℝ) + 1) := by
    rwa [Real.lt_log_iff_exp_lt (by linarith)]
  have hmem : rdpToDpEps (1 + 1 / (N : ℝ)) 0 delta ∈
      (fun lam : ℝ ↦ rdpToDpEps lam 0 delta) '' Set.Ioi 1 :=
    ⟨1 + 1 / (N : ℝ), lt_add_of_pos_right 1 (one_div_pos.mpr hN_pos), rfl⟩
  have hle_B : B ≤ rdpToDpEps (1 + 1 / (N : ℝ)) 0 delta := hB hmem
  have hupper := hnot N hN1
  linarith [hlog_gt]

/-- Any discrete Markov kernel $\mathcal{R}$ that is input-independent (for example
$\mathcal{R}(x)(b) = 1/2$ on `Bool → Fin 2`) satisfies `isLocalDP R 1` and induces identical
output distributions on all datasets — hence $(2, 0)$-RDP on `(n = 2, k = 1)` — whereas
`generalLowerBound 2 1 1 2 > 0`. Thus the minimax RDP lower bound holds existentially for
adversarial `isLocalDP` mechanisms rather than universally across every `isLocalDP` kernel. -/
theorem counterexample_thm_lower_bound_universal :
    ∃ (R : Bool → Fin 2 → ℝ) (hR : IsDiscreteMarkovKernel R),
      isLocalDP R 1 ∧
      isRenyiDP (isDiscreteMarkovKernel_subsampledShuffleMech (n := 2) (k := 1) (by omega) hR)
        (2 : ℝ) 0 ∧
      ¬ (generalLowerBound 2 1 1 2 ≤ 0) := by
  let R : Bool → Fin 2 → ℝ := fun _ _ ↦ 1 / 2
  have hR : IsDiscreteMarkovKernel R := by
    rw [isDiscreteMarkovKernel_iff_nonneg_and_sum_eq_one]
    exact ⟨fun _ _ ↦ by norm_num [R], fun _ ↦ by rw [Fin.sum_univ_two]; norm_num [R]⟩
  refine ⟨R, hR, ?_, ?_, ?_⟩
  · rw [isLocalDP_iff_pointwise]
    intro _ _ _
    dsimp [R]
    have h1 : (1 : ℝ) ≤ Real.exp 1 := Real.one_le_exp zero_le_one
    linarith
  · rw [isRenyiDP_iff_sum_pow_le _ one_lt_two]
    intro D D' _
    have hsame : subsampledShuffleMech 2 1 R D = subsampledShuffleMech 2 1 R D' := by
      ext h
      simp [subsampledShuffleMech_def, shuffleMech_eq_prodShuffleDist, prodShuffleDist_def, R]
    refine ⟨fun h h0 ↦ by rwa [hsame], ?_⟩
    rw [hsame, mul_zero, Real.exp_zero]
    let hM := isDiscreteMarkovKernel_subsampledShuffleMech (n := 2) (k := 1) (by omega) hR
    have hterm : ∀ h ∈ Finset.univ.filter (fun h ↦ 0 < subsampledShuffleMech 2 1 R D' h),
        subsampledShuffleMech 2 1 R D' h ^ (2 : ℝ) *
          subsampledShuffleMech 2 1 R D' h ^ (1 - (2 : ℝ)) =
        subsampledShuffleMech 2 1 R D' h := fun h hh ↦ by
      have hpos : 0 < subsampledShuffleMech 2 1 R D' h := (Finset.mem_filter.mp hh).2
      rw [← Real.rpow_add hpos, show (2 : ℝ) + (1 - 2) = 1 by ring, Real.rpow_one]
    rw [Finset.sum_congr rfl hterm]
    calc
      ∑ h ∈ Finset.univ.filter (fun h ↦ 0 < subsampledShuffleMech 2 1 R D' h),
          subsampledShuffleMech 2 1 R D' h
        ≤ ∑ h : histogramSet 2 1, subsampledShuffleMech 2 1 R D' h :=
          Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
            (fun h _ _ ↦ hM.nonneg D' h)
      _ = 1 := hM.sum_eq_one D'
  · rw [not_le, generalLowerBound_def]
    have hexp_gt1 : 1 < Real.exp 1 := by
      have := Real.add_one_le_exp (1 : ℝ)
      linarith
    have hIcc_empty : Finset.Icc 3 2 = ∅ := by ext j; simp
    rw [hIcc_empty, Finset.sum_empty, add_zero]
    have hpos_inner :
        0 < (Nat.choose 2 2 : ℝ) * ((1 : ℝ) / (2 : ℝ)) ^ 2 *
          ((Real.exp 1 - 1) ^ 2 / ((1 : ℝ) * Real.exp 1)) := by
      have hsub_pos : 0 < Real.exp 1 - 1 := sub_pos.mpr hexp_gt1
      have hch : (Nat.choose 2 2 : ℝ) = 1 := by norm_num
      rw [hch]
      positivity
    have hlog_pos : 0 < Real.log (1 + (Nat.choose 2 2 : ℝ) * ((1 : ℝ) / (2 : ℝ)) ^ 2 *
        ((Real.exp 1 - 1) ^ 2 / ((1 : ℝ) * Real.exp 1))) :=
      Real.log_pos (by linarith)
    norm_num at hlog_pos ⊢
    exact hlog_pos

/-- For the binary randomized response mechanism `rr2Kernel ε₀` ($\varepsilon_0 = 1 > 0$) and
neighboring datasets $\mathcal{D} = (0, \dots, 0)$, $\mathcal{D}' = (0, \dots, 0, 1)$, the
output probability on $\mathcal{D}'$ equals $(1 - \gamma)\mu_0(m) + \gamma\mu_1(m)$ rather than
the swapped mixture $(1 - \gamma)\mu_1(m) + \gamma\mu_0(m)$ (checked at $n = k = 1$, $\gamma = 1$,
$m = 1$). -/
theorem counterexample_app_lower_bound_swapped_mixture :
    let ε₀ : ℝ := 1
    let p : ℝ := 1 / (Real.exp ε₀ + 1)
    let γ : ℝ := (1 : ℝ) / (1 : ℝ)
    let D' : Fin 1 → Bool := fun _ ↦ true
    let h₁ : histogramSet 2 1 :=
      ⟨fun b ↦ if b = 0 then 0 else 1, by rw [mem_histogramSet_iff, Fin.sum_univ_two]; simp⟩
    subsampledShuffleMech 1 1 (rr2Kernel ε₀) D' h₁ =
      (1 - γ) * binomialMass 1 p 1 + γ * lowerBoundMu1 1 p 1 ∧
    subsampledShuffleMech 1 1 (rr2Kernel ε₀) D' h₁ ≠
      (1 - γ) * lowerBoundMu1 1 p 1 + γ * binomialMass 1 p 1 := by
  intro ε₀ p γ D' h₁
  have htrue_val : subsampledShuffleMech 1 1 (rr2Kernel ε₀) D' h₁ = 1 - p := by
    rw [subsampledShuffleMech_def]
    have hconst : ∀ S ∈ ((Finset.univ : Finset (Fin 1)).powersetCard 1).attach,
        shuffleMech (rr2Kernel ε₀)
          (fun i : Fin 1 ↦ D' (S.1.orderEmbOfFin (Finset.mem_powersetCard.mp S.2).2 i)) h₁ =
        1 - p := by
      intro S _
      rw [shuffleMech_eq_prodShuffleDist, prodShuffleDist_def]
      have hfilt : Finset.univ.filter (fun y : Fin 1 → Fin 2 ↦ msgHistogram y = h₁.1) =
          {fun _ ↦ 1} := by
        ext y
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
        constructor
        · intro hy
          funext i
          have hi0 : i = 0 := Subsingleton.elim i 0
          subst hi0
          have h1 := congrFun hy 1
          rw [msgHistogram_apply] at h1
          change #(Finset.univ.filter (fun u : Fin 1 ↦ y u = 1)) = 1 at h1
          by_contra hne
          have hempty : Finset.univ.filter (fun u : Fin 1 ↦ y u = 1) = ∅ := by
            ext u
            rw [Subsingleton.elim u 0]
            simp [hne]
          rw [hempty] at h1
          simp at h1
        · rintro rfl
          ext b
          fin_cases b <;> decide
      rw [hfilt, Finset.sum_singleton, Fin.prod_univ_one]
      dsimp only [D']
      have hb1 : ((1 : Fin 2) == (1 : Fin 2)) = true := by decide
      rw [rr2Kernel_def, hb1, bernoulliRandomizedResponse_eq_ite]
      simp only [decide_true, ↓reduceIte]
      dsimp [p, ε₀]
      field_simp [(by positivity : Real.exp 1 + 1 ≠ 0)]
      ring
    rw [Finset.sum_congr rfl hconst, Finset.sum_const, Finset.card_attach, Finset.card_powersetCard,
      Finset.card_univ, Fintype.card_fin]
    norm_num
  have hmu0 : binomialMass 1 p 1 = p := by
    rw [binomialMass_def]; simp
  have hmu1 : lowerBoundMu1 1 p 1 = 1 - p := by
    rw [lowerBoundMu1_def, binomialMass_def, binomialMass_def]; simp
  have hexp_ne1 : Real.exp 1 ≠ 1 := by
    have := Real.add_one_le_exp (1 : ℝ)
    linarith
  refine ⟨?_, ?_⟩
  · rw [htrue_val, hmu0, hmu1]; dsimp [γ]; ring
  · rw [htrue_val, hmu0, hmu1]
    dsimp [γ, p, ε₀]
    intro heq
    have hexp_pos : 0 < Real.exp 1 + 1 := by positivity
    field_simp [hexp_pos.ne'] at heq
    exact hexp_ne1 (by linarith)

/-- Because Conditions (i)–(iv) allow any finite variance bound $G_p^2(L)$, scaling binary
randomized response on $\{-20, +20\} \subset \mathbb{R}^1$ ($d = 1, p = g = 2, L = 1, n = 2,
k = 1, \varepsilon_0 = 1$) yields an exact unbiased $1$-LDP randomizer whose decoded gradient
second moment equals $400$, strictly exceeding the hardcoded expression
$1 + 14 (\frac{e + 1}{e - 1})^2 < 70$. -/
theorem counterexample_lemma8_hardcoded_bound :
    ∃ (R : WithLp 2 (Fin 1 → ℝ) → Fin 2 → ℝ)
      (decode : Fin 2 → EuclideanSpace ℝ (Fin 1))
      (GpSq : ℝ → ℝ)
      (g : Fin 2 → WithLp 2 (Fin 1 → ℝ)),
      IsUnbiasedBoundedVarLdp 2 1 1 R decode GpSq ∧
      (∀ i : Fin 2, g i ∈ lpBall 1 2 1) ∧
      ¬ (∑ h : histogramSet 2 1,
            subsampledShuffleMech 2 1 R g h * ‖decodeHistogramAvg decode h‖ ^ 2 ≤
          lpToL2Factor 1 2 * (1 : ℝ) ^ 2 *
            (1 + (14 * (1 : ℝ)) / (((1 : ℝ) / (2 : ℝ)) * (2 : ℝ)) *
              ((Real.exp 1 + 1) / (Real.exp 1 - 1)) ^ 2)) := by
  -- Define unbiased binary RR on `{-20, +20}` for `|x_0| ≤ 1`: `p_+(x) = (1 + u / 20) / 2`.
  -- Ratio max/min on `u ∈ [-1, 1]` is `(21/40) / (19/40) = 21/19 ≤ 2 ≤ e^1`.
  let R : WithLp 2 (Fin 1 → ℝ) → Fin 2 → ℝ := fun x b ↦
    let u := clampUnit (x.ofLp 0)
    if b = 0 then (1 - u / 20) / 2 else (1 + u / 20) / 2
  let decode : Fin 2 → EuclideanSpace ℝ (Fin 1) := fun b ↦
    WithLp.toLp 2 (fun _ : Fin 1 ↦ if b = 0 then (-20 : ℝ) else 20)
  let GpSq : ℝ → ℝ := fun _ ↦ 400
  let g : Fin 2 → WithLp 2 (Fin 1 → ℝ) := fun _ ↦ 0
  have hK : IsDiscreteMarkovKernel R := by
    rw [isDiscreteMarkovKernel_iff_nonneg_and_sum_eq_one]
    refine ⟨fun x b ↦ ?_, fun x ↦ ?_⟩
    · obtain ⟨hlo, hhi⟩ := clampUnit_mem_Icc (x.ofLp 0)
      fin_cases b <;> dsimp [R] <;> linarith
    · rw [Fin.sum_univ_two]; dsimp [R]; ring
  have hLDP : isLocalDP R 1 := by
    have hexp_ge2 : (2 : ℝ) ≤ Real.exp 1 := by
      have := Real.add_one_le_exp (1 : ℝ); linarith
    rw [isLocalDP_iff_pointwise]
    intro x₁ x₂ b
    obtain ⟨hlo₁, hhi₁⟩ := clampUnit_mem_Icc (x₁.ofLp 0)
    obtain ⟨hlo₂, hhi₂⟩ := clampUnit_mem_Icc (x₂.ofLp 0)
    fin_cases b <;> dsimp [R]
    · have hmax : (1 - clampUnit (x₁.ofLp 0) / 20) / 2 ≤ 21 / 40 := by linarith
      have hmin : 19 / 40 ≤ (1 - clampUnit (x₂.ofLp 0) / 20) / 2 := by linarith
      calc
        (1 - clampUnit (x₁.ofLp 0) / 20) / 2 ≤ 21 / 40 := hmax
        _ ≤ 2 * (19 / 40) := by norm_num
        _ ≤ Real.exp 1 * ((1 - clampUnit (x₂.ofLp 0) / 20) / 2) :=
            mul_le_mul hexp_ge2 hmin (by norm_num) (Real.exp_pos 1).le
    · have hmax : (1 + clampUnit (x₁.ofLp 0) / 20) / 2 ≤ 21 / 40 := by linarith
      have hmin : 19 / 40 ≤ (1 + clampUnit (x₂.ofLp 0) / 20) / 2 := by linarith
      calc
        (1 + clampUnit (x₁.ofLp 0) / 20) / 2 ≤ 21 / 40 := hmax
        _ ≤ 2 * (19 / 40) := by norm_num
        _ ≤ Real.exp 1 * ((1 + clampUnit (x₂.ofLp 0) / 20) / 2) :=
            mul_le_mul hexp_ge2 hmin (by norm_num) (Real.exp_pos 1).le
  have hUnbVar : IsUnbiasedBoundedVarLdp 2 1 1 R decode GpSq := by
    refine ⟨hK, hLDP, ?_, ?_⟩
    · intro x hx j
      fin_cases j
      have hx_abs : |x.ofLp 0| ≤ 1 := by
        have h1 : ‖x‖ ≤ 1 := mem_lpBall_iff.mp hx
        rwa [PiLp.norm_eq_of_L2, Fin.sum_univ_one, Real.norm_eq_abs, sq_abs,
          Real.sqrt_sq_eq_abs] at h1
      rw [Fin.sum_univ_two]
      dsimp [R, decode]
      rw [clampUnit_eq_self hx_abs]
      norm_num
      ring
    · intro x hx
      have hx_abs : |x.ofLp 0| ≤ 1 := by
        have h1 : ‖x‖ ≤ 1 := mem_lpBall_iff.mp hx
        rwa [PiLp.norm_eq_of_L2, Fin.sum_univ_one, Real.norm_eq_abs, sq_abs,
          Real.sqrt_sq_eq_abs] at h1
      have hnorm_sub : ∀ b : Fin 2,
          ‖decode b - (WithLp.toLp 2 x.ofLp : EuclideanSpace ℝ (Fin 1))‖ ^ 2 =
            ((decode b).ofLp 0 - x.ofLp 0) ^ 2 := fun b ↦ by
        rw [PiLp.norm_eq_of_L2, Real.sq_sqrt (Finset.sum_nonneg fun i _ ↦ sq_nonneg _),
          Fin.sum_univ_one, WithLp.ofLp_sub, Pi.sub_apply, Real.norm_eq_abs, sq_abs]
      simp_rw [hnorm_sub]
      rw [Fin.sum_univ_two]
      dsimp [R, decode, GpSq]
      rw [clampUnit_eq_self hx_abs]
      nlinarith [sq_nonneg (x.ofLp 0)]
  refine ⟨R, decode, GpSq, g, hUnbVar, fun _ ↦ by simp [g], ?_⟩
  rw [not_le, sum_subsampledShuffleMech_decodeHistogramAvg R decode g (fun v ↦ ‖v‖ ^ 2)]
  -- Every single-message vector `decodeMsgAvg decode y` has norm `20`, so `‖...‖^2 = 400`.
  have hnorm_400 : ∀ y : Fin 1 → Fin 2, ‖decodeMsgAvg decode y‖ ^ 2 = 400 := fun y ↦ by
    rw [decodeMsgAvg_def, Fin.sum_univ_one]
    simp only [Nat.cast_one, inv_one, one_smul]
    rw [PiLp.norm_eq_of_L2, Real.sq_sqrt (Finset.sum_nonneg fun i _ ↦ sq_nonneg _),
      Fin.sum_univ_one]
    dsimp [decode]
    rcases Fin.eq_zero_or_eq_succ (y 0) with hy0 | ⟨z, hz⟩
    · rw [hy0]; norm_num
    · have hz0 : z = 0 := Subsingleton.elim z 0
      rw [hz, hz0]; norm_num
  simp_rw [hnorm_400, ← Finset.sum_mul]
  have hprod_sum : ∀ S ∈ ((Finset.univ : Finset (Fin 2)).powersetCard 1).attach,
      ∑ y : Fin 1 → Fin 2,
        ∏ u : Fin 1, R (g (S.1.orderEmbOfFin (Finset.mem_powersetCard.mp S.2).2 u)) (y u) = 1 := by
    intro S _
    rw [← Fintype.prod_sum]
    exact Finset.prod_eq_one fun u _ ↦ hK.sum_eq_one _
  have hlhs_eq :
      ((Nat.choose 2 1 : ℝ)⁻¹) *
        ((∑ S ∈ ((Finset.univ : Finset (Fin 2)).powersetCard 1).attach,
          ∑ y : Fin 1 → Fin 2,
            ∏ u : Fin 1, R (g (S.1.orderEmbOfFin (Finset.mem_powersetCard.mp S.2).2 u)) (y u)) *
            400) = 400 := by
    rw [Finset.sum_congr rfl hprod_sum, Finset.sum_const, Finset.card_attach,
      Finset.card_powersetCard, Finset.card_univ, Fintype.card_fin]
    norm_num
  rw [hlhs_eq]
  have hfac1 : lpToL2Factor 1 2 = 1 := by
    rw [lpToL2Factor_def]
    simp
  rw [hfac1]
  -- Bound `(exp 1 + 1) / (exp 1 - 1) ≤ 3` since `exp 1 ≥ 2`.
  have hexp_ge2 : (2 : ℝ) ≤ Real.exp 1 := by
    have := Real.add_one_le_exp (1 : ℝ); linarith
  have hexp_sub_pos : 0 < Real.exp 1 - 1 := by linarith
  have hfrac_le3 : (Real.exp 1 + 1) / (Real.exp 1 - 1) ≤ 3 := by
    rw [div_le_iff₀ hexp_sub_pos]
    linarith
  have hsq_le9 : ((Real.exp 1 + 1) / (Real.exp 1 - 1)) ^ 2 ≤ 9 := by
    nlinarith [div_nonneg (by linarith : (0 : ℝ) ≤ Real.exp 1 + 1) hexp_sub_pos.le]
  nlinarith

/-- Using the genuine $1$-LDP unbiased randomizer `threePointLdpKernel` on $\mathcal{B}_2^1(1)$
— whose **exact** supremum variance $\sup_{x \in \mathcal{B}_2^1(1)} \mathbb{E}\|\mathcal{R}(x) -
x\|_2^2$ equals $G_2^2(1) = 8$ — with $n = 2$, $k = 1$, and client gradients $g_0 = +1, g_1 = -1
\in \mathcal{B}_2^1(1)$ ($\nabla F = 0$), the total variance of $\overline{\mathbf{g}}_t$ equals
$9 > 8 = G_2^2(1) / 1$, refuting the intermediate bound $G_p^2(L)/k$ while matching the overall
second-moment bound $1 \cdot 1^2 + 8 / 1 = 9$ with equality. -/
theorem counterexample_lemma8_step_b_variance :
    let g : Fin 2 → WithLp 2 (Fin 1 → ℝ) :=
      fun i ↦ WithLp.toLp 2 (fun _ : Fin 1 ↦ if i = 0 then (1 : ℝ) else -1)
    let meanG : EuclideanSpace ℝ (Fin 1) :=
      ((2 : ℝ)⁻¹) • ∑ i : Fin 2, (WithLp.toLp 2 (g i).ofLp : EuclideanSpace ℝ (Fin 1))
    IsUnbiasedBoundedVarLdp 2 1 1 threePointLdpKernel threePointDecode (fun _ ↦ 8) ∧
    (∀ x ∈ lpBall 1 2 1,
      ∑ b : Fin 3, threePointLdpKernel x b *
        ‖threePointDecode b - (WithLp.toLp 2 x.ofLp : EuclideanSpace ℝ (Fin 1))‖ ^ 2 = 8) ∧
    (∀ i : Fin 2, g i ∈ lpBall 1 2 1) ∧
    (∑ h : histogramSet 3 1,
        subsampledShuffleMech 2 1 threePointLdpKernel g h *
          ‖decodeHistogramAvg threePointDecode h - meanG‖ ^ 2 = 9) ∧
    ¬ (∑ h : histogramSet 3 1,
        subsampledShuffleMech 2 1 threePointLdpKernel g h *
          ‖decodeHistogramAvg threePointDecode h - meanG‖ ^ 2 ≤ (8 : ℝ) / (1 : ℝ)) := by
  intro g meanG
  have hg_mem : ∀ i : Fin 2, g i ∈ lpBall 1 2 1 := fun i ↦ by
    rw [mem_lpBall_iff, PiLp.norm_eq_of_L2, Fin.sum_univ_one]
    fin_cases i <;> simp [g]
  have hmean0 : meanG = 0 := by
    dsimp only [meanG]
    rw [Fin.sum_univ_two]
    ext j
    fin_cases j
    simp [g]
  have hvar9 :
      ∑ h : histogramSet 3 1,
        subsampledShuffleMech 2 1 threePointLdpKernel g h *
          ‖decodeHistogramAvg threePointDecode h - meanG‖ ^ 2 = 9 := by
    simp only [hmean0, sub_zero]
    rw [sum_subsampledShuffleMech_decodeHistogramAvg threePointLdpKernel threePointDecode g
        (fun v ↦ ‖v‖ ^ 2)]
    -- For each singleton subset `S` of `Fin 2`, `x = g i₀` has `|x_0| = 1`, so
    -- `∑ y, R x (y 0) * ‖decode (y 0)‖^2 = 8 + 1 = 9`.
    have hS9 : ∀ S ∈ ((Finset.univ : Finset (Fin 2)).powersetCard 1).attach,
        ∑ y : Fin 1 → Fin 3,
          (∏ u : Fin 1,
            threePointLdpKernel
              (g (S.1.orderEmbOfFin (Finset.mem_powersetCard.mp S.2).2 u)) (y u)) *
            ‖decodeMsgAvg threePointDecode y‖ ^ 2 = 9 := by
      intro S _
      set x := g (S.1.orderEmbOfFin (Finset.mem_powersetCard.mp S.2).2 0)
      have hx_sq : (x.ofLp 0) ^ 2 = 1 := by
        dsimp [x, g]
        by_cases h0 : S.1.orderEmbOfFin (Finset.mem_powersetCard.mp S.2).2 0 = 0 <;>
          simp [h0]
      have hx_abs : |x.ofLp 0| ≤ 1 := by
        have hsq : |x.ofLp 0| ^ 2 = 1 ^ 2 := by rw [sq_abs, hx_sq]; norm_num
        nlinarith [abs_nonneg (x.ofLp 0)]
      let e1 : (Fin 1 → Fin 3) ≃ Fin 3 :=
        { toFun := fun y ↦ y 0
          invFun := fun b _ ↦ b
          left_inv := fun y ↦ by ext u; fin_cases u; rfl
          right_inv := fun _ ↦ rfl }
      have heq := Fintype.sum_equiv e1
        (fun y : Fin 1 → Fin 3 ↦
          (∏ u : Fin 1,
            threePointLdpKernel
              (g (S.1.orderEmbOfFin (Finset.mem_powersetCard.mp S.2).2 u)) (y u)) *
            ‖decodeMsgAvg threePointDecode y‖ ^ 2)
        (fun b : Fin 3 ↦ threePointLdpKernel x b * ‖threePointDecode b‖ ^ 2)
        (fun y ↦ by
          rw [Fin.prod_univ_one, decodeMsgAvg_def, Fin.sum_univ_one]
          simp [x, e1])
      rw [heq]
      have hnorm_b : ∀ b : Fin 3, ‖threePointDecode b‖ ^ 2 = ((threePointDecode b).ofLp 0) ^ 2 :=
        fun b ↦ by
          rw [PiLp.norm_eq_of_L2, Real.sq_sqrt (Finset.sum_nonneg fun i _ ↦ sq_nonneg _),
            Fin.sum_univ_one, Real.norm_eq_abs, sq_abs]
      simp_rw [hnorm_b]
      rw [Fin.sum_univ_three]
      dsimp [threePointLdpKernel, threePointDecode]
      rw [clampUnit_eq_self hx_abs]
      nlinarith [hx_sq]
    rw [Finset.sum_congr rfl hS9, Finset.sum_const, Finset.card_attach, Finset.card_powersetCard,
      Finset.card_univ, Fintype.card_fin]
    norm_num
  refine ⟨isUnbiasedBoundedVarLdp_threePointLdp,
    fun _ hx ↦ threePointLdpKernel_variance_eq_eight hx, hg_mem, hvar9, ?_⟩
  rw [hvar9]
  norm_num

/-- On `rr2Kernel 1` ($\varepsilon_0 = 1$, $\alpha = 2$):
1. Swapping the second argument of the numerator on the left-hand side of the $E_m$-monotonicity
   inequality to `specialDataset 1 false false` (with $m = 1$, $d_k = d'_k = \mathrm{true}$,
   $d''_k = \mathrm{false}$) makes the left-hand side strictly positive whereas the right-hand side
   compares identical distributions and equals `0`.
2. At $m = 0$ with $d = d' = \mathrm{false}$, the base divergence equals `0` rather than
   $(e^1 - e^{-1})^2$. -/
theorem counterexample_lem_Em_decreasing_typo_and_E0_eq :
    let R := rr2Kernel 1
    -- (3a) Disproof of literal `eq:E_m-decreasing` (`D''` instead of `D'` in numerator):
    (¬ (ternaryChiDiv 2
          (shuffleMech R (specialDataset 1 false true))
          (shuffleMech R (specialDataset 1 false false))
          (shuffleMech R (specialDataset 1 false false)) ≤
        ternaryChiDiv 2
          (shuffleMech R (specialDataset 0 false true))
          (shuffleMech R (specialDataset 0 false true))
          (shuffleMech R (specialDataset 0 false false)))) ∧
    -- (3b) Disproof of literal equality `E_0 = (e^{ε₀} - e^{-ε₀})^α` at `α = 2`:
    (ternaryChiDiv 2
        (shuffleMech R (specialDataset 0 false false))
        (shuffleMech R (specialDataset 0 false false))
        (shuffleMech R (specialDataset 0 false false)) ≠
      ENNReal.ofReal ((Real.exp 1 - Real.exp (-1)) ^ (2 : ℝ))) := by
  intro R
  have hrhs_zero :
      ∀ (m : ℕ) (x y : Bool),
        ternaryChiDiv 2
          (shuffleMech R (specialDataset m x y))
          (shuffleMech R (specialDataset m x y))
          (shuffleMech R (specialDataset m x x)) = 0 := by
    intro m x y
    rw [ternaryChiDiv_eq_ofReal_sum
      (fun h ↦ (isDiscreteMarkovKernel_shuffleMech (isDiscreteMarkovKernel_rr2Kernel 1)).nonneg _ h)
      (fun _ _ ↦ rfl)]
    simp [Real.zero_rpow (by norm_num : (2 : ℝ) ≠ 0)]
  refine ⟨?_, ?_⟩
  · rw [hrhs_zero 0 false true, not_le]
    -- Show the printed LHS is strictly positive at the all-zeros histogram `h₀ = (2, 0)`.
    let h₀ : histogramSet 2 2 :=
      ⟨fun b ↦ if b = 0 then 2 else 0, by rw [mem_histogramSet_iff, Fin.sum_univ_two]; simp⟩
    have hfilt0 :
        Finset.univ.filter (fun y : Fin 2 → Fin 2 ↦ msgHistogram y = h₀.1) = {fun _ ↦ 0} := by
      ext y
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
      constructor
      · intro hy
        funext i
        have h1 := congrFun hy 1
        rw [msgHistogram_apply] at h1
        change #(Finset.univ.filter (fun u : Fin 2 ↦ y u = 1)) = 0 at h1
        rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff] at h1
        have hne1 := h1 (Finset.mem_univ i)
        rcases Fin.eq_zero_or_eq_succ (y i) with hy0 | ⟨z, hz⟩
        · exact hy0
        · have hz0 : z = 0 := Subsingleton.elim z 0
          rw [hz, hz0] at hne1
          exact absurd rfl hne1
      · rintro rfl
        ext b
        fin_cases b <;> decide
    have hval_tf :
        shuffleMech R (specialDataset 1 false true) h₀ =
          R false 0 * R true 0 := by
      rw [shuffleMech_eq_prodShuffleDist, prodShuffleDist_def, hfilt0, Finset.sum_singleton,
        Fin.prod_univ_two]
      rfl
    have hval_ff :
        shuffleMech R (specialDataset 1 false false) h₀ =
          R false 0 * R false 0 := by
      rw [shuffleMech_eq_prodShuffleDist, prodShuffleDist_def, hfilt0, Finset.sum_singleton,
        Fin.prod_univ_two]
      rfl
    have hb0 : ((0 : Fin 2) == (1 : Fin 2)) = false := by decide
    have hR_f0_pos : 0 < R false 0 := by
      dsimp only [R]
      rw [rr2Kernel_def, hb0, bernoulliRandomizedResponse_eq_ite]
      positivity
    have hR_ne : R true 0 ≠ R false 0 := by
      dsimp only [R]
      rw [rr2Kernel_def, rr2Kernel_def, hb0, bernoulliRandomizedResponse_eq_ite,
        bernoulliRandomizedResponse_eq_ite]
      simp only [decide_true, Bool.false_eq_true, decide_false, ↓reduceIte]
      intro heq
      have hexp1 : 1 + Real.exp 1 ≠ 0 := by positivity
      field_simp [hexp1] at heq
      have := Real.add_one_le_exp (1 : ℝ)
      linarith
    have hh0_pos : 0 < shuffleMech R (specialDataset 1 false false) h₀ := by
      rw [hval_ff]
      exact mul_pos hR_f0_pos hR_f0_pos
    have hh0_ne0 : shuffleMech R (specialDataset 1 false false) h₀ ≠ 0 := hh0_pos.ne'
    have hdiff_ne : shuffleMech R (specialDataset 1 false true) h₀ -
        shuffleMech R (specialDataset 1 false false) h₀ ≠ 0 := by
      rw [hval_tf, hval_ff, ← mul_sub]
      exact mul_ne_zero hR_f0_pos.ne' (sub_ne_zero.mpr hR_ne)
    rw [ternaryChiDiv_def]
    let g_term : histogramSet 2 2 → ℝ≥0∞ := fun y ↦
      @ite ℝ≥0∞ (shuffleMech R (specialDataset 1 false false) y = 0)
        (Classical.propDecidable _)
        (@ite ℝ≥0∞ (shuffleMech R (specialDataset 1 false true) y =
            shuffleMech R (specialDataset 1 false false) y)
          (Classical.propDecidable _) 0 ⊤)
        (ENNReal.ofReal
          (|shuffleMech R (specialDataset 1 false true) y -
              shuffleMech R (specialDataset 1 false false) y| ^ (2 : ℝ) /
            shuffleMech R (specialDataset 1 false false) y ^ ((2 : ℝ) - 1)))
    have hterm_pos : 0 < g_term h₀ := by
      dsimp only [g_term]
      rw [ite_eq_right hh0_ne0, ENNReal.ofReal_pos]
      have habs_pos : 0 < |shuffleMech R (specialDataset 1 false true) h₀ -
          shuffleMech R (specialDataset 1 false false) h₀| := abs_pos.mpr hdiff_ne
      positivity
    exact lt_of_lt_of_le hterm_pos
      (Finset.single_le_sum (f := g_term) (fun _ _ ↦ zero_le) (Finset.mem_univ h₀))
  · rw [hrhs_zero 0 false false]
    intro h0
    have hgt : 0 < (Real.exp 1 - Real.exp (-1)) ^ (2 : ℝ) := by
      have hexp1 : 1 < Real.exp 1 := by have := Real.add_one_le_exp (1 : ℝ); linarith
      have hexpm1 : Real.exp (-1) < 1 := Real.exp_lt_one_iff.mpr (by norm_num)
      exact Real.rpow_pos_of_pos (by linarith) _
    have : 0 < ENNReal.ofReal ((Real.exp 1 - Real.exp (-1)) ^ (2 : ℝ)) :=
      ENNReal.ofReal_pos.mpr hgt
    rw [← h0] at this
    exact lt_irrefl 0 this

end SourceErrataCounterexamples

end Papers.arxiv_2107_08763
