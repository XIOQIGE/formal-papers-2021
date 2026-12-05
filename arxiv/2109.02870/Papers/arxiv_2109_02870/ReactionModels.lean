module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Vo Anh Khoa, "Convergence of a spectral
   regularization of a time-reversed reaction-diffusion problem with high-order Sobolev-Gevrey
   smoothness", arXiv:2109.02870, https://arxiv.org/abs/2109.02870, DOI:
   https://doi.org/10.1016/j.jmaa.2022.126666. Original paper copyright (c) 2023 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2109_02870.ForwardProblem

import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv

/-!
# Reaction Nonlinearities and Joint Forward Witness (`arXiv:2109.02870`)

Formalization of Remark 1 and the reaction-rate Lipschitz bounds from Section 1.1–1.2 of Vo Anh
Khoa, *Convergence of a spectral
regularization of a time-reversed reaction-diffusion problem with high-order Sobolev-Gevrey
smoothness* (`arXiv:2109.02870`, `prob4.tex`), together with a
concrete nontrivial intended-domain witness for `thm_forward_repaired`.

## Main declarations

* `Papers.arxiv_2109_02870.vonBertalanffyLaw`,
  `Papers.arxiv_2109_02870.gompertzLaw`,
  `Papers.arxiv_2109_02870.dePillisRadunskayaLaw`,
  `Papers.arxiv_2109_02870.arrheniusLaw`,
  `Papers.arxiv_2109_02870.rem_one_models`.
* `Papers.arxiv_2109_02870.isEntireRealSeries_quad`,
  `Papers.arxiv_2109_02870.forward_joint_witness`.

## Source correspondence & errata

* `prob4.tex` Sections 1.1–1.2.
* **Domain bounds (`rem:1` / `eq:1.5-1`)**: $L(M)$ holds on
  $[\exp(-(M - 1)), \exp(M - 1)]$ ($M \ge 1$) for Gompertz, $[0, M]$ ($b > 0, N \ge 1$) for
  de Pillis–Radunskaya, $[0, M]$ for Arrhenius ($a < 0$), and $[-M, M]$ for von Bertalanffy and
  Arrhenius ($a \ge 0$).
-/

@[expose] public section

noncomputable section

open Filter MeasureTheory Set Topology
open scoped ENNReal InnerProductSpace NNReal

namespace Papers.arxiv_2109_02870

/-! ### 1. Reaction Nonlinearities and Lipschitz Bounds (`rem:1`, `eq:1.5-1`) -/

section ReactionModels

/-- **von Bertalanffy law** $f(w) = a w - b w^{N + 1}$. -/
def vonBertalanffyLaw (a b : ℝ) (N : ℕ) (w : ℝ) : ℝ := a * w - b * w ^ (N + 1)

/-- **Gompertz law** $F(w) = a w - b w \log w$ (for $w > 0$). -/
def gompertzLaw (a b w : ℝ) : ℝ := a * w - b * w * Real.log w

/-- **de Pillis–Radunskaya law** $F(w) = a w^N / (b + w^N)$. -/
def dePillisRadunskayaLaw (a b : ℝ) (N : ℕ) (w : ℝ) : ℝ := a * w ^ N / (b + w ^ N)

/-- **Arrhenius law** $F(w) = \exp(a w)$. -/
def arrheniusLaw (a w : ℝ) : ℝ := Real.exp (a * w)

theorem vonBertalanffyLaw_def (a b : ℝ) (N : ℕ) (w : ℝ) :
    vonBertalanffyLaw a b N w = a * w - b * w ^ (N + 1) := by rfl
theorem gompertzLaw_def (a b w : ℝ) :
    gompertzLaw a b w = a * w - b * w * Real.log w := by rfl
theorem dePillisRadunskayaLaw_def (a b : ℝ) (N : ℕ) (w : ℝ) :
    dePillisRadunskayaLaw a b N w = a * w ^ N / (b + w ^ N) := by rfl
theorem arrheniusLaw_def (a w : ℝ) : arrheniusLaw a w = Real.exp (a * w) := by rfl

private lemma hasDerivAt_vonBertalanffyLaw (a b : ℝ) (N : ℕ) (w : ℝ) :
    HasDerivAt (vonBertalanffyLaw a b N) (a - b * ((N : ℝ) + 1) * w ^ N) w := by
  have hp := (hasDerivAt_pow (N + 1) w).const_mul b; push_cast at hp
  exact ((hasDerivAt_id w).const_mul a |>.congr_deriv (by simp)).sub
    (hp.congr_deriv (by ring))

private lemma hasDerivAt_gompertzLaw (a b : ℝ) {w : ℝ} (hw : 0 < w) :
    HasDerivAt (gompertzLaw a b) (a - b * (Real.log w + 1)) w := by
  have hlog : HasDerivAt (fun x : ℝ ↦ x * Real.log x) (Real.log w + 1) w := by
    have hmul : HasDerivAt (fun x : ℝ ↦ x * Real.log x) (1 * Real.log w + w * w⁻¹) w :=
      (hasDerivAt_id w).mul (Real.hasDerivAt_log hw.ne')
    simpa [mul_inv_cancel₀ hw.ne', add_comm] using hmul
  have h2 : HasDerivAt (fun x : ℝ ↦ b * x * Real.log x) (b * (Real.log w + 1)) w := by
    simpa [mul_assoc] using hlog.const_mul b
  exact ((hasDerivAt_id w).const_mul a |>.congr_deriv (by simp)).sub h2

private lemma hasDerivAt_dePillisRadunskayaLaw (a : ℝ) {b : ℝ} (hb : 0 < b) (N : ℕ)
    {w : ℝ} (hw : 0 ≤ w) :
    HasDerivAt (dePillisRadunskayaLaw a b N)
      (a * b * (N : ℝ) * w ^ (N - 1) / (b + w ^ N) ^ 2) w := by
  have hpow : HasDerivAt (fun x : ℝ ↦ x ^ N) ((N : ℝ) * w ^ (N - 1)) w := hasDerivAt_pow N w
  have hden_ne : b + w ^ N ≠ 0 := (add_pos_of_pos_of_nonneg hb (pow_nonneg hw N)).ne'
  refine ((hpow.const_mul a).div (by simpa using hpow.const_add b) hden_ne).congr_deriv ?_
  field_simp [hden_ne]; ring

private lemma hasDerivAt_arrheniusLaw (a w : ℝ) :
    HasDerivAt (arrheniusLaw a) (a * Real.exp (a * w)) w := by
  change HasDerivAt (fun x : ℝ ↦ Real.exp (a * x)) (a * Real.exp (a * w)) w
  simpa [mul_comm] using ((hasDerivAt_id w).const_mul a).exp

private lemma abs_sub_le_of_hasDerivAt_on_Icc {f f' : ℝ → ℝ} {lo hi L : ℝ}
    (hderiv : ∀ w ∈ Set.Icc lo hi, HasDerivAt f (f' w) w)
    (hbd : ∀ w ∈ Set.Icc lo hi, |f' w| ≤ L)
    {w₁ w₂ : ℝ} (hw₁ : w₁ ∈ Set.Icc lo hi) (hw₂ : w₂ ∈ Set.Icc lo hi) :
    |f w₁ - f w₂| ≤ L * |w₁ - w₂| := by
  simpa only [Real.norm_eq_abs] using (convex_Icc lo hi).norm_image_sub_le_of_norm_deriv_le
    (fun w hw ↦ (hderiv w hw).differentiableAt)
    (fun w hw ↦ by rw [(hderiv w hw).deriv, Real.norm_eq_abs]; exact hbd w hw) hw₂ hw₁

/-- **Reaction-rate derivative and Lipschitz bounds (`rem:1`, `eq:1.5-1`)**:
for $a, b, M \in \mathbb{R}$ and $N \in \mathbb{N}$, each of the four reaction laws satisfies the
exact derivative bound $|\partial_w F(w)| \le L(M)$ and Lipschitz bound
$|F(w_1) - F(w_2)| \le L(M)|w_1 - w_2|$ on its non-singular domain. -/
theorem rem_one_models (a b M : ℝ) (N : ℕ) :
    ((∀ w, |w| ≤ M →
        |a - b * ((N : ℝ) + 1) * w ^ N| ≤ |a| + |b| * ((N : ℝ) + 1) * M ^ N) ∧
      (∀ w₁ w₂, |w₁| ≤ M → |w₂| ≤ M →
        |vonBertalanffyLaw a b N w₁ - vonBertalanffyLaw a b N w₂| ≤
          (|a| + |b| * ((N : ℝ) + 1) * M ^ N) * |w₁ - w₂|)) ∧
    (1 ≤ M →
      (∀ w ∈ Set.Icc (Real.exp (-(M - 1))) (Real.exp (M - 1)),
        0 < w ∧ |a - b * (Real.log w + 1)| ≤ |a| + |b| * M) ∧
      (∀ w₁ ∈ Set.Icc (Real.exp (-(M - 1))) (Real.exp (M - 1)),
        ∀ w₂ ∈ Set.Icc (Real.exp (-(M - 1))) (Real.exp (M - 1)),
        |gompertzLaw a b w₁ - gompertzLaw a b w₂| ≤ (|a| + |b| * M) * |w₁ - w₂|)) ∧
    (0 < b → 1 ≤ N →
      (∀ w ∈ Set.Icc 0 M,
        |a * b * (N : ℝ) * w ^ (N - 1) / (b + w ^ N) ^ 2| ≤ |a / b| * (N : ℝ) * M ^ (N - 1)) ∧
      (∀ w₁ ∈ Set.Icc 0 M, ∀ w₂ ∈ Set.Icc 0 M,
        |dePillisRadunskayaLaw a b N w₁ - dePillisRadunskayaLaw a b N w₂| ≤
          (|a / b| * (N : ℝ) * M ^ (N - 1)) * |w₁ - w₂|)) ∧
    ((0 ≤ a →
      (∀ w, |w| ≤ M → |a * Real.exp (a * w)| ≤ a * Real.exp (a * M)) ∧
      (∀ w₁ w₂, |w₁| ≤ M → |w₂| ≤ M →
        |arrheniusLaw a w₁ - arrheniusLaw a w₂| ≤ (a * Real.exp (a * M)) * |w₁ - w₂|)) ∧
    (a < 0 →
      (∀ w ∈ Set.Icc 0 M, |a * Real.exp (a * w)| ≤ |a|) ∧
      (∀ w₁ ∈ Set.Icc 0 M, ∀ w₂ ∈ Set.Icc 0 M,
        |arrheniusLaw a w₁ - arrheniusLaw a w₂| ≤ |a| * |w₁ - w₂|))) := by
  have hvb_der : ∀ w, |w| ≤ M →
      |a - b * ((N : ℝ) + 1) * w ^ N| ≤ |a| + |b| * ((N : ℝ) + 1) * M ^ N := fun w hw ↦ by
    refine (abs_sub a _).trans (add_le_add le_rfl ?_)
    rw [abs_mul, abs_mul, abs_pow, abs_of_nonneg (by positivity : (0 : ℝ) ≤ (N : ℝ) + 1)]
    exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (abs_nonneg w) hw N) (by positivity)
  refine ⟨⟨hvb_der, fun w₁ w₂ h₁ h₂ ↦ abs_sub_le_of_hasDerivAt_on_Icc
    (fun w _ ↦ hasDerivAt_vonBertalanffyLaw a b N w)
    (fun w hw ↦ hvb_der w (abs_le.2 hw)) (abs_le.1 h₁) (abs_le.1 h₂)⟩, ?_, ?_, ?_⟩
  · intro _
    have hgomp_der : ∀ w ∈ Set.Icc (Real.exp (-(M - 1))) (Real.exp (M - 1)),
        0 < w ∧ |a - b * (Real.log w + 1)| ≤ |a| + |b| * M := fun w hw ↦ by
      have hw_pos : 0 < w := lt_of_lt_of_le (Real.exp_pos _) hw.1
      refine ⟨hw_pos, (abs_sub a _).trans (add_le_add le_rfl ?_)⟩; rw [abs_mul]
      have h1 : -(M - 1) ≤ Real.log w := by simpa using Real.log_le_log (Real.exp_pos _) hw.1
      have h2 : Real.log w ≤ M - 1 := by simpa using Real.log_le_log hw_pos hw.2
      exact mul_le_mul_of_nonneg_left (abs_le.2 ⟨by linarith, by linarith⟩) (abs_nonneg b)
    exact ⟨hgomp_der, fun w₁ hw₁ w₂ hw₂ ↦ abs_sub_le_of_hasDerivAt_on_Icc
      (fun w hw ↦ hasDerivAt_gompertzLaw a b (hgomp_der w hw).1)
      (fun w hw ↦ (hgomp_der w hw).2) hw₁ hw₂⟩
  · intro hb _
    have hdpr_der : ∀ w ∈ Set.Icc 0 M,
        |a * b * (N : ℝ) * w ^ (N - 1) / (b + w ^ N) ^ 2| ≤
          |a / b| * (N : ℝ) * M ^ (N - 1) := fun w hw ↦ by
      have hden_sq : b ^ 2 ≤ (b + w ^ N) ^ 2 :=
        sq_le_sq' (by linarith [pow_nonneg hw.1 N]) (le_add_of_nonneg_right (pow_nonneg hw.1 N))
      have hN_abs : |(N : ℝ)| = (N : ℝ) := abs_of_nonneg (Nat.cast_nonneg N)
      have hnum : |a * b * (N : ℝ) * w ^ (N - 1)| ≤ |a| * b * (N : ℝ) * M ^ (N - 1) := by
        rw [abs_mul, abs_mul, abs_mul, abs_of_pos hb, hN_abs, abs_pow, abs_of_nonneg hw.1]
        exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hw.1 hw.2 _) (by positivity)
      rw [abs_div, abs_sq]
      have hM : 0 ≤ M := hw.1.trans hw.2
      calc |a * b * (N : ℝ) * w ^ (N - 1)| / (b + w ^ N) ^ 2 ≤
            (|a| * b * (N : ℝ) * M ^ (N - 1)) / b ^ 2 :=
          div_le_div₀ (by positivity) hnum (sq_pos_of_pos hb) hden_sq
        _ = |a / b| * (N : ℝ) * M ^ (N - 1) := by rw [abs_div, abs_of_pos hb]; field_simp [hb.ne']
    exact ⟨hdpr_der, fun w₁ hw₁ w₂ hw₂ ↦ abs_sub_le_of_hasDerivAt_on_Icc
      (fun w hw ↦ hasDerivAt_dePillisRadunskayaLaw a hb N hw.1) hdpr_der hw₁ hw₂⟩
  · refine ⟨fun ha ↦ ?_, fun ha ↦ ?_⟩
    · have hder : ∀ w, |w| ≤ M → |a * Real.exp (a * w)| ≤ a * Real.exp (a * M) := fun w hw ↦ by
        rw [abs_mul, abs_of_nonneg ha, abs_of_pos (Real.exp_pos _)]
        exact mul_le_mul_of_nonneg_left
          (Real.exp_le_exp.2 (mul_le_mul_of_nonneg_left (abs_le.1 hw).2 ha)) ha
      exact ⟨hder, fun w₁ w₂ h₁ h₂ ↦ abs_sub_le_of_hasDerivAt_on_Icc
        (fun w _ ↦ hasDerivAt_arrheniusLaw a w) (fun w hw ↦ hder w (abs_le.2 hw))
        (abs_le.1 h₁) (abs_le.1 h₂)⟩
    · have hder : ∀ w ∈ Set.Icc 0 M, |a * Real.exp (a * w)| ≤ |a| := fun w hw ↦ by
        rw [abs_mul, abs_of_pos (Real.exp_pos _)]
        exact mul_le_of_le_one_right (abs_nonneg a)
          (Real.exp_le_one_iff.2 (mul_nonpos_of_nonpos_of_nonneg ha.le hw.1))
      exact ⟨hder, fun w₁ hw₁ w₂ hw₂ ↦ abs_sub_le_of_hasDerivAt_on_Icc
        (fun w _ ↦ hasDerivAt_arrheniusLaw a w) hder hw₁ hw₂⟩

end ReactionModels

/-! ### 2. Concrete Joint Non-Vacuity Witness -/

section Witness

/-- The quadratic reaction series `c 0 = 0, c 1 = 1, c 2 = 1 / 2, c (n + 3) = 0` is entire. -/
theorem isEntireRealSeries_quad :
    PeriodicBox.IsEntireRealSeries (fun n : ℕ ↦ match n with | 1 => 1 | 2 => 1 / 2 | _ => 0) := by
  rw [PeriodicBox.isEntireRealSeries_iff]; intro r _
  refine summable_of_ne_finset_zero (s := {1, 2}) fun n hn ↦ ?_
  simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hn
  rcases n with _ | _ | _ | n <;> [simp; exact absurd rfl hn.1; exact absurd rfl hn.2; simp]

/-- **Concrete nontrivial witness for `thm_forward_repaired`**: on $(0, 2\pi)$ ($d = 1, p = 1$)
with nonzero cosine initial data $g_0 = e_1 + e_{-1}$ and nonlinear entire reaction
$F(w) = w + \frac{1}{2} w^2$, `thm_forward_repaired` produces a nonzero solution $u$ on $[0, T^*]$
satisfying all mild, weak PDE, half-Gevrey, and uniqueness conclusions. -/
theorem forward_joint_witness :
    let L : Fin 1 → ℝ := fun j ↦ cubeB 1 (2 * Real.pi) j - cubeA 1 j
    let hℓ : 0 < 2 * Real.pi := by positivity
    let hp : ((1 : ℕ) : ℝ) / 2 < ((1 : ℕ) : ℝ) := by norm_num
    let c : ℕ → ℝ := fun n ↦ match n with | 1 => 1 | 2 => 1 / 2 | _ => 0
    ∃ g₀ : PeriodicBox.realSubmodule L ((1 : ℕ) : ℝ), g₀ ≠ 0 ∧
      PeriodicBox.IsEntireRealSeries c ∧
      PeriodicBox.entireEval c 1 + PeriodicBox.entireEval c (-1) ≠
        2 * PeriodicBox.entireEval c 0 ∧
      ∃ T_star > 0, ∃ u : ℝ → PeriodicBox.realSubmodule L ((1 : ℕ) : ℝ),
        u 0 = g₀ ∧ u 0 ≠ 0 ∧
        PeriodicBox.IsForwardHeatMild (cubeA 1) (cubeB 1 (2 * Real.pi)) (cubeHab hℓ) hp
          (PeriodicBox.entireEval c) (PeriodicBox.continuous_entireEval c isEntireRealSeries_quad)
          0 T_star u ∧
        IsForwardHeatWeak 1 (2 * Real.pi) hℓ hp (PeriodicBox.entireEval c)
          (PeriodicBox.continuous_entireEval c isEntireRealSeries_quad) T_star u ∧
        (∀ t ∈ Set.Ico 0 T_star, PeriodicBox.MemGevrey L ((1 : ℕ) : ℝ) t (1 / 2) (u t).1) ∧
        (∀ v : ℝ → PeriodicBox.realSubmodule L ((1 : ℕ) : ℝ),
          PeriodicBox.IsForwardHeatMild (cubeA 1) (cubeB 1 (2 * Real.pi)) (cubeHab hℓ) hp
            (PeriodicBox.entireEval c)
            (PeriodicBox.continuous_entireEval c isEntireRealSeries_quad) 0 T_star v →
          v 0 = g₀ → ∀ t ∈ Set.Icc 0 T_star, v t = u t) := by
  let L : Fin 1 → ℝ := fun j ↦ cubeB 1 (2 * Real.pi) j - cubeA 1 j
  have hℓ : 0 < 2 * Real.pi := by positivity
  have hp : ((1 : ℕ) : ℝ) / 2 < ((1 : ℕ) : ℝ) := by norm_num
  have hL : L = ![2 * Real.pi] := by ext j; fin_cases j; simp [L]
  let g₀ : PeriodicBox.realSubmodule L ((1 : ℕ) : ℝ) :=
    ⟨⟨(PeriodicBox.realCosineMode 1).coeff, by
        simpa only [Nat.cast_one, hL] using (PeriodicBox.realCosineMode 1).memℓp⟩,
      by rw [PeriodicBox.mem_realSubmodule]; ext k; rw [PeriodicBox.conj_coeff]
         have hc := congrArg (fun z : PeriodicBox.PeriodicBoxSobolev ![2 * Real.pi] 1 ↦ z.coeff k)
           (PeriodicBox.mem_realSubmodule.1 (PeriodicBox.realCosineMode_mem_realSubmodule 1))
         rwa [PeriodicBox.conj_coeff] at hc⟩
  have hg₀_ne : g₀ ≠ 0 := fun h ↦ PeriodicBox.realCosineMode_ne_zero 1 <| by
    ext k; exact congrArg (fun z : PeriodicBox.realSubmodule L ((1 : ℕ) : ℝ) ↦ z.1.coeff k) h
  let c : ℕ → ℝ := fun n ↦ match n with | 1 => 1 | 2 => 1 / 2 | _ => 0
  have hev (x : ℝ) : PeriodicBox.entireEval c x = x + (1 / 2 : ℝ) * x ^ 2 := by
    rw [PeriodicBox.entireEval_def, tsum_eq_sum (s := {1, 2}) fun n hn ↦ ?_]
    · rw [Finset.sum_pair (by decide : (1 : ℕ) ≠ 2)]; simp [c]
    · simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hn
      rcases n with _ | _ | _ | n <;> [simp [c]; exact absurd rfl hn.1;
        exact absurd rfl hn.2; simp [c]]
  have hnonlin : PeriodicBox.entireEval c 1 + PeriodicBox.entireEval c (-1) ≠
      2 * PeriodicBox.entireEval c 0 := by rw [hev 1, hev (-1), hev 0]; norm_num
  obtain ⟨T_star, hT_pos, u, hu0, hu_mild, hu_weak, hu_gev, hu_uniq⟩ :=
    thm_forward_repaired 1 le_rfl (2 * Real.pi) hℓ 1 hp c isEntireRealSeries_quad g₀
  exact ⟨g₀, hg₀_ne, isEntireRealSeries_quad, hnonlin, T_star, hT_pos, u, hu0,
    hu0.symm ▸ hg₀_ne, hu_mild, hu_weak, hu_gev, hu_uniq⟩

end Witness

end Papers.arxiv_2109_02870
