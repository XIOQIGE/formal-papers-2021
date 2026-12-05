module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yakir Aharonov, Jussi Behrndt, Fabrizio
   Colombo, Peter Schlosser, "A unified approach to Schr\"odinger evolution of superoscillations
   and supershifts", arXiv:2102.11795, https://arxiv.org/abs/2102.11795. Original paper
   copyright (c) 2021 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2102_11795.GreensConvergence
public import Papers.arxiv_2102_11795.GreensEvolution
public import Papers.arxiv_2102_11795.SuperoscillationExponentials
import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.Analysis.Complex.Liouville

/-!
# Supershift Evolution and Parameter Analyticity of Schrödinger Wave Functions

This module formalizes the main theorems of Section 4 (`CONTSUPS`) of Aharonov, Behrndt, Colombo,
and Schlosser (`arXiv:2102.11795`):

* `waveFunction_supershift_property`: Theorem 4.5 (`satz_Supershift_property`), proving finite
  linear splitting $\Psi(t, x; F_n) = \sum_{l=0}^n C_l(n) \Psi(t, x; \varphi_{\kappa_l(n)})$ and
  uniform convergence on compact subsets of $[0, T) \times \mathbb{R}$ when $F_n \to \varphi_\kappa$
  in exponentially weighted supremum norm.
* `waveFunction_admitsSupershift`: Remark 4.6 (`bem_Supershift`), concluding that both the
  initial sequence $(F_n)_n$ on $\Omega$ and the evolved wave-function sequence
  $(\Psi(\cdot, \cdot; F_n))_n$ on $[0, T) \times \mathbb{R}$ admit a supershift in the sense of
  Definition 4.1 (`AdmitsSupershift`).
* `differentiableOn_waveFunction_param`: Theorem 4.7 (`satz_Analyticity`), proving that
  holomorphy of $\kappa \mapsto \varphi_\kappa(z)$ on an open set $\mathcal{O} \subseteq \mathbb{C}$
  is preserved by the Schrödinger time evolution $\kappa \mapsto \Psi(t, x; \varphi_\kappa)$ for
  every fixed $t \in (0, T)$ and $x \in \mathbb{R}$.
* `waveFunction_exponential_supershift_and_entire`: Corollary 4.8 (`cor_Exponentials`), combining
  Theorem 4.5 and Theorem 4.7 for the canonical superoscillating exponential family
  $\varphi_\kappa(z) = e^{i \kappa z}$.

## Source correspondence

* `satz_Supershift_property` (`main.tex:792-818`): `waveFunction_supershift_property`.
* `bem_Supershift` (`main.tex:820-823`): `waveFunction_admitsSupershift`.
* `satz_Analyticity` (`main.tex:828-864`): `differentiableOn_waveFunction_param`.
* `cor_Exponentials` (`main.tex:868-899`): `waveFunction_exponential_supershift_and_entire`.

## Formalization notes

None.
-/

public section

namespace Papers.arxiv_2102_11795

open Complex Filter MeasureTheory Set Topology

private lemma integrable_exp_neg_quad_add_lin_abs {p : ℝ} (hp : 0 < p) (q : ℝ) :
    Integrable (fun y : ℝ => Real.exp (-p * y ^ 2 + q * |y|)) := by
  have hint := integrable_exp_neg_mul_sq hp
  have hshift_pos := (hint.comp_sub_right (q / (2 * p))).const_mul (Real.exp (q ^ 2 / (4 * p)))
  have hshift_neg := (hint.comp_sub_right (-q / (2 * p))).const_mul (Real.exp (q ^ 2 / (4 * p)))
  rw [← integrableOn_univ, ← Iic_union_Ioi (a := (0 : ℝ))]
  refine IntegrableOn.union ?_ ?_
  · refine hshift_neg.integrableOn.congr_fun (fun y hy => ?_) measurableSet_Iic
    dsimp only [Function.comp_def]
    rw [abs_of_nonpos hy, ← Real.exp_add]
    congr 1; field_simp [hp.ne']; ring
  · refine hshift_pos.integrableOn.congr_fun (fun y hy => ?_) measurableSet_Ioi
    dsimp only [Function.comp_def]
    rw [abs_of_nonneg hy.le, ← Real.exp_add]
    congr 1; field_simp [hp.ne']; ring

private lemma re_I_mul_ray_sub_real_sq (a x α y : ℝ) :
    (Complex.I * (a : ℂ) * ((y : ℂ) * Complex.exp (Complex.I * (α : ℂ)) - (x : ℂ)) ^ 2).re =
      -a * Real.sin (2 * α) * y ^ 2 + 2 * a * x * Real.sin α * y := by
  rw [mul_comm Complex.I (α : ℂ), Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin]
  simp only [sq, mul_re, sub_re, add_re, ofReal_re, ofReal_im, I_re, I_im,
    mul_im, sub_im, add_im, zero_mul, one_mul, mul_zero, sub_zero, add_zero, zero_add]
  rw [Real.sin_two_mul]
  ring

/-- **Theorem 4.5** (`satz_Supershift_property`, `main.tex:792-818`):
Under `GreensFunctionAssumptions`, let $\mathcal{U} \subsetneqq \mathcal{O} \subseteq \mathbb{C}$
and let $(\varphi_\kappa)_{\kappa \in \mathcal{O}}$ be a family of holomorphic functions on
$\Omega$ satisfying $|\varphi_\kappa(z)| \le A(\kappa) e^{B(\kappa)|z|}$ for
$A, B : \mathcal{O} \to [0, \infty)$ (note that continuity of $A, B$ in $\kappa$, assumed in
`main.tex:798` for Theorem 4.7, is not needed here). If
$F_n(z) = \sum_{l=0}^n C_l(n) \varphi_{\kappa_l(n)}(z)$ with $\kappa_l(n) \in \mathcal{U}$ satisfies
$|F_n(z) - \varphi_\kappa(z)| \le L_n e^{C_0 |z|}$ on $\Omega$ with $L_n \to 0$ for some
$\kappa \in \mathcal{O} \setminus \mathcal{U}$, then:
1. For all $(t, x) \in [0, T) \times \mathbb{R}$,
   $\Psi(t, x; F_n) = \sum_{l=0}^n C_l(n) \Psi(t, x; \varphi_{\kappa_l(n)})$;
2. $\Psi(t, x; F_n) \to \Psi(t, x; \varphi_\kappa)$ uniformly on every compact subset
   $K \subseteq [0, T) \times \mathbb{R}$. -/
theorem waveFunction_supershift_property {T : EReal} {V : ℝ → ℝ → ℂ} {G : ℝ → ℝ → ℂ → ℂ}
    (hG : GreensFunctionAssumptions T V G) {O U : Set ℂ} (hUO : U ⊂ O)
    {φ : ℂ → ℂ → ℂ} (hφ_holo : ∀ κ ∈ O, DifferentiableOn ℂ (φ κ) hG.Ω)
    {A B : ℂ → ℝ} (hA_nn : ∀ κ ∈ O, 0 ≤ A κ) (hB_nn : ∀ κ ∈ O, 0 ≤ B κ)
    (hφ_bound : ∀ κ ∈ O, ∀ z ∈ hG.Ω, ‖φ κ z‖ ≤ A κ * Real.exp (B κ * ‖z‖))
    {C : ℕ → ℕ → ℂ} {κ_seq : ℕ → ℕ → ℂ}
    (hκ_seq : ∀ n l, l ≤ n → κ_seq n l ∈ U)
    {κ : ℂ} (hκ : κ ∈ O \ U)
    {C₀ : ℝ} (hC₀ : 0 ≤ C₀) {L : ℕ → ℝ} (hL_nn : ∀ n, 0 ≤ L n)
    (hL_bound : ∀ n z, z ∈ hG.Ω → ‖supershiftApprox φ C κ_seq n z - φ κ z‖ ≤
      L n * Real.exp (C₀ * ‖z‖))
    (hL_lim : Tendsto L atTop (𝓝 0)) :
    (∀ (n : ℕ) {t : ℝ}, t ∈ timeInterval T → ∀ x : ℝ,
      waveFunction G (fun y : ℝ => supershiftApprox φ C κ_seq n y) t x =
        supershiftApprox (fun ω (p : ℝ × ℝ) => waveFunction G (fun y : ℝ => φ ω y) p.1 p.2)
          C κ_seq n (t, x)) ∧
    (∀ (n : ℕ) {t : ℝ}, t ∈ timeIntervalZero T → ∀ x : ℝ,
      waveFunctionExt G (fun y : ℝ => supershiftApprox φ C κ_seq n y) t x =
        supershiftApprox (fun ω (p : ℝ × ℝ) => waveFunctionExt G (fun y : ℝ => φ ω y) p.1 p.2)
          C κ_seq n (t, x)) ∧
    (∀ {K : Set (ℝ × ℝ)}, IsCompact K → K ⊆ timeIntervalZero T ×ˢ univ →
      TendstoUniformlyOn
        (supershiftApprox (fun ω (p : ℝ × ℝ) => waveFunctionExt G (fun y : ℝ => φ ω y) p.1 p.2)
          C κ_seq)
        (fun p : ℝ × ℝ => waveFunctionExt G (fun y : ℝ => φ κ y) p.1 p.2)
        atTop K) := by
  have hκO : κ ∈ O := hκ.1
  have hκ_seq_O : ∀ n l, l ≤ n → κ_seq n l ∈ O := fun n l hl => hUO.1 (hκ_seq n l hl)
  have hlin_open : ∀ (n : ℕ) {t : ℝ}, t ∈ timeInterval T → ∀ x : ℝ,
      waveFunction G (fun y : ℝ => supershiftApprox φ C κ_seq n y) t x =
        supershiftApprox (fun ω (p : ℝ × ℝ) => waveFunction G (fun y : ℝ => φ ω y) p.1 p.2)
          C κ_seq n (t, x) := by
    intro n t ht x
    rw [supershiftApprox_apply]
    exact waveFunction_sum hG (Finset.range (n + 1)) (fun l => C n l)
      (fun l => φ (κ_seq n l)) (fun l => A (κ_seq n l)) (fun l => B (κ_seq n l))
      (fun l hl => hφ_holo _ (hκ_seq_O n l (Nat.lt_succ_iff.mp (Finset.mem_range.mp hl))))
      (fun l hl => hA_nn _ (hκ_seq_O n l (Nat.lt_succ_iff.mp (Finset.mem_range.mp hl))))
      (fun l hl => hB_nn _ (hκ_seq_O n l (Nat.lt_succ_iff.mp (Finset.mem_range.mp hl))))
      (fun l hl z hz =>
        hφ_bound _ (hκ_seq_O n l (Nat.lt_succ_iff.mp (Finset.mem_range.mp hl))) z hz)
      ht x
  have hlin_ext : ∀ (n : ℕ) {t : ℝ}, t ∈ timeIntervalZero T → ∀ x : ℝ,
      waveFunctionExt G (fun y : ℝ => supershiftApprox φ C κ_seq n y) t x =
        supershiftApprox (fun ω (p : ℝ × ℝ) => waveFunctionExt G (fun y : ℝ => φ ω y) p.1 p.2)
          C κ_seq n (t, x) := by
    intro n t ht x
    by_cases ht0 : t = 0
    · subst ht0
      simp only [waveFunctionExt_zero, supershiftApprox_apply]
    · have ht_T : t ∈ timeInterval T :=
        ⟨EReal.coe_pos.mpr (lt_of_le_of_ne (EReal.coe_nonneg.mp ht.1) (Ne.symm ht0)), ht.2⟩
      simp only [waveFunctionExt_of_ne_zero G _ ht0, supershiftApprox_apply]
      exact hlin_open n ht_T x
  refine ⟨hlin_open, hlin_ext, ?_⟩
  intro K hK_comp hK_sub
  let Fn : ℕ → ℂ → ℂ := fun n z => supershiftApprox φ C κ_seq n z
  let An : ℕ → ℝ := fun n => ∑ l ∈ Finset.range (n + 1), ‖C n l‖ * A (κ_seq n l)
  let Bn : ℕ → ℝ := fun n => ∑ l ∈ Finset.range (n + 1), B (κ_seq n l)
  have hfn_holo : ∀ n : ℕ, DifferentiableOn ℂ (Fn n) hG.Ω := by
    intro n z hz
    dsimp only [Fn]
    rw [supershiftApprox_def]
    exact DifferentiableWithinAt.fun_sum fun l hl =>
      ((hφ_holo _ (hκ_seq_O n l (Nat.lt_succ_iff.mp (Finset.mem_range.mp hl)))).const_mul
        (C n l)) z hz
  have hAn_nn : ∀ n : ℕ, 0 ≤ An n := fun n => Finset.sum_nonneg fun l hl =>
    mul_nonneg (norm_nonneg _)
      (hA_nn _ (hκ_seq_O n l (Nat.lt_succ_iff.mp (Finset.mem_range.mp hl))))
  have hBn_nn : ∀ n : ℕ, 0 ≤ Bn n := fun n => Finset.sum_nonneg fun l hl =>
    hB_nn _ (hκ_seq_O n l (Nat.lt_succ_iff.mp (Finset.mem_range.mp hl)))
  have hfn_bound : ∀ n : ℕ, ∀ z ∈ hG.Ω, ‖Fn n z‖ ≤ An n * Real.exp (Bn n * ‖z‖) := by
    intro n z hz
    dsimp only [Fn, An, Bn]
    rw [supershiftApprox_apply]
    calc
      ‖∑ l ∈ Finset.range (n + 1), C n l * φ (κ_seq n l) z‖
        ≤ ∑ l ∈ Finset.range (n + 1), ‖C n l * φ (κ_seq n l) z‖ := norm_sum_le _ _
      _ ≤ ∑ l ∈ Finset.range (n + 1),
            (‖C n l‖ * A (κ_seq n l)) *
              Real.exp ((∑ m ∈ Finset.range (n + 1), B (κ_seq n m)) * ‖z‖) := by
          refine Finset.sum_le_sum fun l hl => ?_
          have hln : l ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hl)
          rw [norm_mul, mul_assoc]
          refine mul_le_mul_of_nonneg_left ((hφ_bound _ (hκ_seq_O n l hln) z hz).trans ?_)
            (norm_nonneg _)
          exact mul_le_mul_of_nonneg_left
            (Real.exp_le_exp.mpr
              (mul_le_mul_of_nonneg_right
                (Finset.single_le_sum (fun m hm =>
                  hB_nn _ (hκ_seq_O n m (Nat.lt_succ_iff.mp (Finset.mem_range.mp hm)))) hl)
                (norm_nonneg z)))
            (hA_nn _ (hκ_seq_O n l hln))
      _ = (∑ l ∈ Finset.range (n + 1), ‖C n l‖ * A (κ_seq n l)) *
            Real.exp ((∑ m ∈ Finset.range (n + 1), B (κ_seq n m)) * ‖z‖) := by
          rw [← Finset.sum_mul]
  have hdiff_bound : ∀ n : ℕ, ∀ z ∈ hG.Ω, ‖φ κ z - Fn n z‖ ≤ L n * Real.exp (C₀ * ‖z‖) := by
    intro n z hz
    rw [norm_sub_rev]
    exact hL_bound n z hz
  have hconv := waveFunction_tendsto_uniformlyOn_compact hG (hφ_holo κ hκO)
    (hA_nn κ hκO) (hB_nn κ hκO) (hφ_bound κ hκO)
    hfn_holo hAn_nn hBn_nn hfn_bound hC₀ hL_nn hdiff_bound hL_lim hK_comp hK_sub
  rw [Metric.tendstoUniformlyOn_iff] at hconv ⊢
  intro ε hε
  filter_upwards [hconv ε hε] with n hn p hpK
  rw [← hlin_ext n (hK_sub hpK).1 p.2]
  exact hn p hpK

/-- **Remark 4.6** (`bem_Supershift`, `main.tex:820-823`):
Under the assumptions of Theorem 4.5 (`waveFunction_supershift_property`):
1. The initial sequence $(F_n)_n$ admits a supershift on $\Omega$ (`hG.Ω`);
2. The evolved wave-function sequence $(\Psi(\cdot, \cdot; F_n))_n$ admits a supershift on
   $[0, T) \times \mathbb{R}$ (`timeIntervalZero T ×ˢ univ`). -/
theorem waveFunction_admitsSupershift {T : EReal} {V : ℝ → ℝ → ℂ} {G : ℝ → ℝ → ℂ → ℂ}
    (hG : GreensFunctionAssumptions T V G) {O U : Set ℂ} (hUO : U ⊂ O)
    {φ : ℂ → ℂ → ℂ} (hφ_holo : ∀ κ ∈ O, DifferentiableOn ℂ (φ κ) hG.Ω)
    {A B : ℂ → ℝ} (hA_nn : ∀ κ ∈ O, 0 ≤ A κ) (hB_nn : ∀ κ ∈ O, 0 ≤ B κ)
    (hφ_bound : ∀ κ ∈ O, ∀ z ∈ hG.Ω, ‖φ κ z‖ ≤ A κ * Real.exp (B κ * ‖z‖))
    {C : ℕ → ℕ → ℂ} {κ_seq : ℕ → ℕ → ℂ}
    (hκ_seq : ∀ n l, l ≤ n → κ_seq n l ∈ U)
    {κ : ℂ} (hκ : κ ∈ O \ U)
    {C₀ : ℝ} (hC₀ : 0 ≤ C₀) {L : ℕ → ℝ} (hL_nn : ∀ n, 0 ≤ L n)
    (hL_bound : ∀ n z, z ∈ hG.Ω → ‖supershiftApprox φ C κ_seq n z - φ κ z‖ ≤
      L n * Real.exp (C₀ * ‖z‖))
    (hL_lim : Tendsto L atTop (𝓝 0)) :
    AdmitsSupershift hG.Ω O U (fun ω (z : hG.Ω) => φ ω (z : ℂ)) C κ_seq ∧
    AdmitsSupershift (timeIntervalZero T ×ˢ univ) O U
      (fun ω (p : timeIntervalZero T ×ˢ univ) =>
        waveFunctionExt G (fun y : ℝ => φ ω y) p.1.1 p.1.2) C κ_seq := by
  obtain ⟨_, _, hunif⟩ := waveFunction_supershift_property hG hUO hφ_holo hA_nn hB_nn
    hφ_bound hκ_seq hκ hC₀ hL_nn hL_bound hL_lim
  rw [admitsSupershift_iff, admitsSupershift_iff]
  refine ⟨⟨hUO, hκ_seq, κ, hκ, fun K hK => ?_⟩, ⟨hUO, hκ_seq, κ, hκ, fun K hK => ?_⟩⟩
  · let K' : Set ℂ := Subtype.val '' K
    have hK'_comp : IsCompact K' := hK.image continuous_subtype_val
    obtain ⟨R, hR⟩ := hK'_comp.isBounded.exists_norm_le
    let R₀ : ℝ := max R 0
    have hR₀ : 0 ≤ R₀ := le_max_right _ _
    rw [Metric.tendstoUniformlyOn_iff]
    intro ε hε
    have hexp_pos : 0 < Real.exp (C₀ * R₀) := Real.exp_pos _
    have hlim' : Tendsto (fun n : ℕ => L n * Real.exp (C₀ * R₀)) atTop (𝓝 0) := by
      simpa using hL_lim.mul_const (Real.exp (C₀ * R₀))
    filter_upwards [hlim' (Iio_mem_nhds hε)] with n hn z hz
    have hzR₀ : ‖(z : ℂ)‖ ≤ R₀ := (hR (z : ℂ) ⟨z, hz, rfl⟩).trans (le_max_left _ _)
    rw [dist_comm, dist_eq_norm]
    calc
      ‖supershiftApprox (fun ω (w : hG.Ω) => φ ω (w : ℂ)) C κ_seq n z - φ κ (z : ℂ)‖
        = ‖supershiftApprox φ C κ_seq n (z : ℂ) - φ κ (z : ℂ)‖ := rfl
      _ ≤ L n * Real.exp (C₀ * ‖(z : ℂ)‖) := hL_bound n (z : ℂ) z.2
      _ ≤ L n * Real.exp (C₀ * R₀) :=
          mul_le_mul_of_nonneg_left
            (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left hzR₀ hC₀)) (hL_nn n)
      _ < ε := hn
  · let K' : Set (ℝ × ℝ) := Subtype.val '' K
    have hK'_comp : IsCompact K' := hK.image continuous_subtype_val
    have hK'_sub : K' ⊆ timeIntervalZero T ×ˢ univ := by
      rintro _ ⟨p, _, rfl⟩
      exact p.2
    have hsub_conv := hunif hK'_comp hK'_sub
    rw [Metric.tendstoUniformlyOn_iff] at hsub_conv ⊢
    intro ε hε
    filter_upwards [hsub_conv ε hε] with n hn p hp
    exact hn p.1 ⟨p, hp, rfl⟩

/-- **Theorem 4.7** (`satz_Analyticity`, `main.tex:828-864`):
Let $\mathcal{O} \subseteq \mathbb{C}$ be an open set, let
$(\varphi_\kappa)_{\kappa \in \mathcal{O}}$ be a family of holomorphic functions on $\Omega$
satisfying $|\varphi_\kappa(z)| \le A(\kappa) e^{B(\kappa)|z|}$ for continuous
$A, B : \mathcal{O} \to [0, \infty)$, and suppose $\mathcal{O} \ni \kappa \mapsto \varphi_\kappa(z)$
is holomorphic for every $z \in \Omega$. Then for every fixed $t \in (0, T)$ and
$x \in \mathbb{R}$, the mapping $\mathcal{O} \ni \kappa \mapsto \Psi(t, x; \varphi_\kappa)$ is
holomorphic. -/
theorem differentiableOn_waveFunction_param {T : EReal} {V : ℝ → ℝ → ℂ} {G : ℝ → ℝ → ℂ → ℂ}
    (hG : GreensFunctionAssumptions T V G) {O : Set ℂ} (hO : IsOpen O)
    {φ : ℂ → ℂ → ℂ} (hφ_holo : ∀ κ ∈ O, DifferentiableOn ℂ (φ κ) hG.Ω)
    {A B : ℂ → ℝ} (hA_nn : ∀ κ ∈ O, 0 ≤ A κ) (hB_nn : ∀ κ ∈ O, 0 ≤ B κ)
    (hA_cont : ContinuousOn A O) (hB_cont : ContinuousOn B O)
    (hφ_bound : ∀ κ ∈ O, ∀ z ∈ hG.Ω, ‖φ κ z‖ ≤ A κ * Real.exp (B κ * ‖z‖))
    (hφ_param : ∀ z ∈ hG.Ω, DifferentiableOn ℂ (fun κ => φ κ z) O)
    {t : ℝ} (ht : t ∈ timeInterval T) (x : ℝ) :
    DifferentiableOn ℂ (fun κ => waveFunction G (fun y : ℝ => φ κ y) t x) O := by
  intro κ₀ hκ₀
  obtain ⟨R, hR_pos, hR_sub⟩ := Metric.isOpen_iff.mp hO κ₀ hκ₀
  let r : ℝ := R / 3
  have hr_pos : 0 < r := by positivity
  have hcb_sub : Metric.closedBall κ₀ (2 * r) ⊆ O := by
    intro ω hω
    apply hR_sub
    rw [Metric.mem_ball]
    rw [Metric.mem_closedBall] at hω
    dsimp only [r] at hω
    linarith
  have hcb_comp : IsCompact (Metric.closedBall κ₀ (2 * r)) := isCompact_closedBall κ₀ (2 * r)
  have hcb_ne : (Metric.closedBall κ₀ (2 * r)).Nonempty :=
    Metric.nonempty_closedBall.mpr (by positivity)
  obtain ⟨ω_A, _, hω_A⟩ := hcb_comp.exists_isMaxOn hcb_ne (hA_cont.mono hcb_sub)
  obtain ⟨ω_B, _, hω_B⟩ := hcb_comp.exists_isMaxOn hcb_ne (hB_cont.mono hcb_sub)
  let M_A : ℝ := max 0 (A ω_A)
  let M_B : ℝ := max 0 (B ω_B)
  have hM_A_nn : 0 ≤ M_A := le_max_left _ _
  have hM_B_nn : 0 ≤ M_B := le_max_left _ _
  have hA_le : ∀ ω ∈ Metric.closedBall κ₀ (2 * r), A ω ≤ M_A :=
    fun ω hω => (hω_A hω).trans (le_max_right _ _)
  have hB_le : ∀ ω ∈ Metric.closedBall κ₀ (2 * r), B ω ≤ M_B :=
    fun ω hω => (hω_B hω).trans (le_max_right _ _)
  have hball_sub : Metric.ball κ₀ r ⊆ O := fun ω hω =>
    hcb_sub (Metric.mem_closedBall.mpr (by linarith [Metric.mem_ball.mp hω]))
  have hcauchy : ∀ κ ∈ Metric.ball κ₀ r, ∀ z ∈ hG.Ω,
      ‖deriv (fun ω => φ ω z) κ‖ ≤ (M_A / r) * Real.exp (M_B * ‖z‖) := by
    intro κ hκ z hz
    have hκ_dist : dist κ κ₀ < r := Metric.mem_ball.mp hκ
    have hdisk_sub : Metric.closedBall κ r ⊆ Metric.closedBall κ₀ (2 * r) := by
      intro ω hω
      rw [Metric.mem_closedBall] at hω ⊢
      linarith [dist_triangle ω κ κ₀]
    have hdisk_holo : DifferentiableOn ℂ (fun ω => φ ω z) (Metric.closedBall κ r) :=
      (hφ_param z hz).mono (hdisk_sub.trans hcb_sub)
    have hsphere_bound : ∀ ω ∈ Metric.sphere κ r, ‖φ ω z‖ ≤ M_A * Real.exp (M_B * ‖z‖) := by
      intro ω hω
      have hω_cb : ω ∈ Metric.closedBall κ₀ (2 * r) :=
        hdisk_sub (Metric.sphere_subset_closedBall hω)
      calc
        ‖φ ω z‖ ≤ A ω * Real.exp (B ω * ‖z‖) := hφ_bound ω (hcb_sub hω_cb) z hz
        _ ≤ M_A * Real.exp (M_B * ‖z‖) := by
            have hAω : 0 ≤ A ω := hA_nn ω (hcb_sub hω_cb)
            have hBω : B ω ≤ M_B := hB_le ω hω_cb
            have hAω' : A ω ≤ M_A := hA_le ω hω_cb
            gcongr
    have hder := Complex.norm_deriv_le_of_forall_mem_sphere_norm_le hr_pos
      (hdisk_holo.mono Metric.closure_ball_subset_closedBall).diffContOnCl hsphere_bound
    exact hder.trans_eq (by ring)
  let γ : ℝ → ℂ := fun y => (y : ℂ) * Complex.exp (Complex.I * (hG.α : ℂ))
  have hγ_mem : ∀ y : ℝ, γ y ∈ hG.Ω := fun y =>
    hG.hS (mul_cexp_mem_doubleSector hG.hα₀.le (by linarith [hG.hαπ, Real.pi_pos]) y)
  have hγ_norm : ∀ y : ℝ, ‖γ y‖ = |y| := by
    intro y
    dsimp only [γ]
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs,
      mul_comm Complex.I (hG.α : ℂ), Complex.norm_exp_ofReal_mul_I, mul_one]
  let F : ℂ → ℝ → ℂ := fun κ y => G t x (γ y) * φ κ (γ y)
  let F' : ℂ → ℝ → ℂ := fun κ y => G t x (γ y) * deriv (fun ω => φ ω (γ y)) κ
  let p_decay : ℝ := hG.a t * Real.sin (2 * hG.α)
  let q_growth : ℝ := hG.B₀ t x + M_B + 2 * |x| * hG.a t * Real.sin hG.α
  let bound : ℝ → ℝ := fun y =>
    (hG.A₀ t x * (M_A / r)) * Real.exp (-p_decay * y ^ 2 + q_growth * |y|)
  have hp_pos : 0 < p_decay := mul_pos (hG.ha_pos t ht)
    (Real.sin_pos_of_pos_of_lt_pi (by linarith [hG.hα₀]) (by linarith [hG.hαπ]))
  have hsinα_nn : 0 ≤ Real.sin hG.α :=
    Real.sin_nonneg_of_nonneg_of_le_pi hG.hα₀.le (by linarith [hG.hαπ, Real.pi_pos])
  have hG_bound : ∀ y : ℝ,
      ‖G t x (γ y)‖ ≤ hG.A₀ t x *
        Real.exp (-p_decay * y ^ 2 +
          (hG.B₀ t x + 2 * |x| * hG.a t * Real.sin hG.α) * |y|) := by
    intro y
    rw [hG.hdecomp t ht x (γ y) (hγ_mem y), norm_mul, Complex.norm_exp,
      re_I_mul_ray_sub_real_sq (hG.a t) x hG.α y]
    have hlin_le : 2 * hG.a t * x * Real.sin hG.α * y ≤
        2 * |x| * hG.a t * Real.sin hG.α * |y| := by
      have hxy : x * y ≤ |x| * |y| := by
        rw [← abs_mul]
        exact le_abs_self (x * y)
      have hcoeff : 0 ≤ 2 * hG.a t * Real.sin hG.α :=
        mul_nonneg (mul_nonneg zero_le_two (hG.ha_pos t ht).le) hsinα_nn
      calc
        2 * hG.a t * x * Real.sin hG.α * y
          = (2 * hG.a t * Real.sin hG.α) * (x * y) := by ring
        _ ≤ (2 * hG.a t * Real.sin hG.α) * (|x| * |y|) :=
            mul_le_mul_of_nonneg_left hxy hcoeff
        _ = 2 * |x| * hG.a t * Real.sin hG.α * |y| := by ring
    calc
      Real.exp (-hG.a t * Real.sin (2 * hG.α) * y ^ 2 + 2 * hG.a t * x * Real.sin hG.α * y) *
          ‖hG.Gtilde t x (γ y)‖
        ≤ Real.exp (-p_decay * y ^ 2 + 2 * |x| * hG.a t * Real.sin hG.α * |y|) *
            (hG.A₀ t x * Real.exp (hG.B₀ t x * ‖γ y‖)) := by
          dsimp only [p_decay]
          exact mul_le_mul (Real.exp_le_exp.mpr (by linarith))
            (hG.hbound₀ t ht x (γ y) (hγ_mem y)) (norm_nonneg _) (Real.exp_nonneg _)
      _ = hG.A₀ t x *
            (Real.exp (-p_decay * y ^ 2 + 2 * |x| * hG.a t * Real.sin hG.α * |y|) *
              Real.exp (hG.B₀ t x * |y|)) := by
          rw [hγ_norm y]; ring
      _ = hG.A₀ t x *
            Real.exp (-p_decay * y ^ 2 +
              (hG.B₀ t x + 2 * |x| * hG.a t * Real.sin hG.α) * |y|) := by
          rw [← Real.exp_add]; congr 2; ring
  have hF_meas : ∀ᶠ κ in 𝓝 κ₀, AEStronglyMeasurable (F κ) volume := by
    filter_upwards [Metric.ball_mem_nhds κ₀ hr_pos] with κ hκ
    have hκO : κ ∈ O := hball_sub hκ
    exact (waveFunction_tendsto_rotatedIntegral hG (hφ_holo κ hκO)
      (hA_nn κ hκO) (hB_nn κ hκO) (hφ_bound κ hκO) ht x).2.1.aestronglyMeasurable
  have hF_int : Integrable (F κ₀) volume :=
    (waveFunction_tendsto_rotatedIntegral hG (hφ_holo κ₀ hκ₀)
      (hA_nn κ₀ hκ₀) (hB_nn κ₀ hκ₀) (hφ_bound κ₀ hκ₀) ht x).2.1
  have hγ_cont : Continuous γ :=
    Complex.continuous_ofReal.mul continuous_const
  have hG_cont : Continuous (fun y : ℝ => G t x (γ y)) :=
    (hG.hholo t ht x).continuousOn.comp_continuous hγ_cont hγ_mem
  have hF'_meas : AEStronglyMeasurable (F' κ₀) volume := by
    obtain ⟨N₀, hN₀⟩ := exists_nat_gt (1 / r)
    let δ_re : ℕ → ℝ := fun m => (1 : ℝ) / ((m + N₀ + 1 : ℕ) : ℝ)
    let δ : ℕ → ℂ := fun m => (δ_re m : ℂ)
    have hδ_pos : ∀ m : ℕ, 0 < δ_re m := fun m => by dsimp only [δ_re]; positivity
    have hδ_lt_r : ∀ m : ℕ, δ_re m < r := by
      intro m
      dsimp only [δ_re]
      rw [div_lt_iff₀ (by positivity)]
      have h1 : 1 < (N₀ : ℝ) * r := (div_lt_iff₀ hr_pos).mp hN₀
      have h2 : (N₀ : ℝ) ≤ ((m + N₀ + 1 : ℕ) : ℝ) := by
        exact_mod_cast (by omega : N₀ ≤ m + N₀ + 1)
      nlinarith
    have hδ_ball : ∀ m : ℕ, κ₀ + δ m ∈ Metric.ball κ₀ r := by
      intro m
      rw [Metric.mem_ball, dist_self_add_left]
      dsimp only [δ]
      rw [Complex.norm_real, Real.norm_of_nonneg (hδ_pos m).le]
      exact hδ_lt_r m
    have hδ_tendsto : Tendsto δ atTop (𝓝 0) := by
      have hreal : Tendsto δ_re atTop (𝓝 0) := by
        have hnat : Tendsto (fun m : ℕ => ((m + N₀ + 1 : ℕ) : ℝ)) atTop atTop :=
          tendsto_natCast_atTop_atTop.comp (tendsto_add_atTop_nat (N₀ + 1))
        exact tendsto_const_nhds.div_atTop hnat
      simpa only [δ, Function.comp_def, Complex.ofReal_zero] using
        (Complex.continuous_ofReal.continuousAt (x := 0)).tendsto.comp hreal
    have hδ_ne : ∀ᶠ m in atTop, δ m ≠ 0 := Filter.Eventually.of_forall fun m => by
      dsimp only [δ]
      exact Complex.ofReal_ne_zero.mpr (hδ_pos m).ne'
    let dq : ℕ → ℝ → ℂ := fun m y => (δ m)⁻¹ * (φ (κ₀ + δ m) (γ y) - φ κ₀ (γ y))
    have hdq_meas : ∀ m : ℕ, AEStronglyMeasurable (dq m) volume := by
      intro m
      have hc1 : Continuous (fun y : ℝ => φ (κ₀ + δ m) (γ y)) :=
        (hφ_holo _ (hball_sub (hδ_ball m))).continuousOn.comp_continuous hγ_cont hγ_mem
      have hc0 : Continuous (fun y : ℝ => φ κ₀ (γ y)) :=
        (hφ_holo _ hκ₀).continuousOn.comp_continuous hγ_cont hγ_mem
      exact (continuous_const.mul (hc1.sub hc0)).aestronglyMeasurable
    have hdq_lim : ∀ᵐ y ∂volume, Tendsto (fun m => dq m y) atTop
        (𝓝 (deriv (fun ω => φ ω (γ y)) κ₀)) := by
      refine Filter.Eventually.of_forall fun y => ?_
      have hdiff : DifferentiableAt ℂ (fun ω => φ ω (γ y)) κ₀ :=
        (hφ_param (γ y) (hγ_mem y)).differentiableAt (hO.mem_nhds hκ₀)
      have hsl := hasDerivAt_iff_tendsto_slope_zero.mp hdiff.hasDerivAt
      have htend_nhds : Tendsto δ atTop (𝓝[≠] 0) :=
        tendsto_nhdsWithin_iff.mpr ⟨hδ_tendsto, hδ_ne⟩
      exact (hsl.comp htend_nhds).congr fun m => by dsimp only [Function.comp_def, dq, smul_eq_mul]
    have hder_meas : AEStronglyMeasurable (fun y : ℝ => deriv (fun ω => φ ω (γ y)) κ₀) volume :=
      aestronglyMeasurable_of_tendsto_ae atTop hdq_meas hdq_lim
    exact hG_cont.aestronglyMeasurable.mul hder_meas
  have hbound_le : ∀ᵐ y ∂volume, ∀ κ ∈ Metric.ball κ₀ r, ‖F' κ y‖ ≤ bound y := by
    refine Filter.Eventually.of_forall fun y κ hκ => ?_
    dsimp only [F', bound]
    rw [norm_mul]
    calc
      ‖G t x (γ y)‖ * ‖deriv (fun ω => φ ω (γ y)) κ‖
        ≤ (hG.A₀ t x *
            Real.exp (-p_decay * y ^ 2 +
              (hG.B₀ t x + 2 * |x| * hG.a t * Real.sin hG.α) * |y|)) *
          ((M_A / r) * Real.exp (M_B * ‖γ y‖)) :=
          mul_le_mul (hG_bound y) (hcauchy κ hκ (γ y) (hγ_mem y)) (norm_nonneg _)
            (mul_nonneg (hG.hA₀_nn t ht x) (Real.exp_nonneg _))
      _ = (hG.A₀ t x * (M_A / r)) *
            (Real.exp (-p_decay * y ^ 2 +
                (hG.B₀ t x + 2 * |x| * hG.a t * Real.sin hG.α) * |y|) *
              Real.exp (M_B * |y|)) := by
          rw [hγ_norm y]; ring
      _ = (hG.A₀ t x * (M_A / r)) * Real.exp (-p_decay * y ^ 2 + q_growth * |y|) := by
          rw [← Real.exp_add]
          dsimp only [q_growth]
          congr 2
          ring
  have hbound_int : Integrable bound volume :=
    (integrable_exp_neg_quad_add_lin_abs hp_pos q_growth).const_mul _
  have hderiv_ae : ∀ᵐ y ∂volume, ∀ κ ∈ Metric.ball κ₀ r,
      HasDerivAt (fun ω => F ω y) (F' κ y) κ := by
    refine Filter.Eventually.of_forall fun y κ hκ => ?_
    have hdiff : DifferentiableAt ℂ (fun ω => φ ω (γ y)) κ :=
      (hφ_param (γ y) (hγ_mem y)).differentiableAt (hO.mem_nhds (hball_sub hκ))
    exact hdiff.hasDerivAt.const_mul (G t x (γ y))
  obtain ⟨_, hint_deriv⟩ := hasDerivAt_integral_of_dominated_loc_of_deriv_le
    (Metric.ball_mem_nhds κ₀ hr_pos) hF_meas hF_int hF'_meas hbound_le hbound_int hderiv_ae
  have hrot_deriv : HasDerivAt
      (fun κ => Complex.exp (Complex.I * (hG.α : ℂ)) * ∫ y : ℝ, F κ y)
      (Complex.exp (Complex.I * (hG.α : ℂ)) * ∫ y : ℝ, F' κ₀ y) κ₀ :=
    hint_deriv.const_mul _
  have hev_eq : (fun κ => Complex.exp (Complex.I * (hG.α : ℂ)) * ∫ y : ℝ, F κ y) =ᶠ[𝓝 κ₀]
      (fun κ => waveFunction G (fun y : ℝ => φ κ y) t x) := by
    filter_upwards [Metric.ball_mem_nhds κ₀ hr_pos] with κ hκ
    have hκO : κ ∈ O := hball_sub hκ
    exact (waveFunction_eq_rotatedIntegral hG (hφ_holo κ hκO)
      (hA_nn κ hκO) (hB_nn κ hκO) (hφ_bound κ hκO) ht x).symm
  exact (hrot_deriv.congr_of_eventuallyEq hev_eq.symm).differentiableAt.differentiableWithinAt

/-- **Corollary 4.8** (`cor_Exponentials`, `main.tex:868-899`):
For the exponential initial conditions $\varphi_\kappa(z) = e^{i \kappa z}$ ($\kappa, z \in
\mathbb{C}$) with canonical superoscillatory coefficients $C_l(n)$ and frequencies
$\kappa_l(n) = 1 - \frac{2l}{n} \in [-1, 1]$:
1. For every $\kappa \in \mathbb{C} \setminus [-1, 1]$, the sequence of wave functions
   $\Psi(t, x; F_n) = \sum_{l=0}^n C_l(n) \Psi(t, x; e^{i \kappa_l(n)\,\cdot\,})$ converges
   uniformly to $\Psi(t, x; e^{i \kappa\,\cdot\,})$ on compact subsets of
   $[0, T) \times \mathbb{R}$, i.e., it admits a supershift on $[0, T) \times \mathbb{R}$;
2. For every fixed $t \in (0, T)$ and $x \in \mathbb{R}$, the mapping
   $\mathbb{C} \ni \kappa \mapsto \Psi(t, x; e^{i \kappa\,\cdot\,})$ is entire. -/
theorem waveFunction_exponential_supershift_and_entire {T : EReal} {V : ℝ → ℝ → ℂ}
    {G : ℝ → ℝ → ℂ → ℂ} (hG : GreensFunctionAssumptions T V G) :
    (∀ {κ : ℂ}, κ ∉ (fun r : ℝ => (r : ℂ)) '' Icc (-1 : ℝ) 1 →
      (∀ (n : ℕ) {t : ℝ}, t ∈ timeInterval T → ∀ x : ℝ,
        waveFunction G (fun y : ℝ =>
          supershiftApprox (fun ω w => Complex.exp (Complex.I * ω * w))
            (superoscCoeff κ) (fun m l => (superoscFreq m l : ℂ)) n (y : ℂ)) t x =
        supershiftApprox (fun ω (p : ℝ × ℝ) =>
          waveFunction G (fun y : ℝ => Complex.exp (Complex.I * ω * (y : ℂ))) p.1 p.2)
          (superoscCoeff κ) (fun m l => (superoscFreq m l : ℂ)) n (t, x)) ∧
      AdmitsSupershift (timeIntervalZero T ×ˢ univ) univ
        ((fun r : ℝ => (r : ℂ)) '' Icc (-1 : ℝ) 1)
        (fun ω (p : timeIntervalZero T ×ˢ univ) =>
          waveFunctionExt G (fun y : ℝ => Complex.exp (Complex.I * ω * (y : ℂ))) p.1.1 p.1.2)
        (superoscCoeff κ) (fun m l => (superoscFreq m l : ℂ))) ∧
    (∀ {t : ℝ}, t ∈ timeInterval T → ∀ x : ℝ,
      Differentiable ℂ (fun κ : ℂ =>
        waveFunction G (fun y : ℝ => Complex.exp (Complex.I * κ * (y : ℂ))) t x)) := by
  let φ : ℂ → ℂ → ℂ := fun ω z => Complex.exp (Complex.I * ω * z)
  let A : ℂ → ℝ := fun _ => 1
  let B : ℂ → ℝ := fun ω => ‖ω‖
  have hφ_holo : ∀ ω ∈ (univ : Set ℂ), DifferentiableOn ℂ (φ ω) hG.Ω := fun ω _ =>
    (Complex.differentiable_exp.comp
      ((differentiable_const (Complex.I * ω)).mul differentiable_id)).differentiableOn
  have hA_nn : ∀ ω ∈ (univ : Set ℂ), 0 ≤ A ω := fun _ _ => zero_le_one
  have hB_nn : ∀ ω ∈ (univ : Set ℂ), 0 ≤ B ω := fun ω _ => norm_nonneg ω
  have hA_cont : ContinuousOn A univ := continuousOn_const
  have hB_cont : ContinuousOn B univ := continuous_norm.continuousOn
  have hφ_bound : ∀ ω ∈ (univ : Set ℂ), ∀ z ∈ hG.Ω, ‖φ ω z‖ ≤ A ω * Real.exp (B ω * ‖z‖) := by
    intro ω _ z _
    dsimp only [φ, A, B]
    rw [one_mul, Complex.norm_exp]
    apply Real.exp_le_exp.mpr
    calc
      (Complex.I * ω * z).re ≤ ‖Complex.I * ω * z‖ := Complex.re_le_norm _
      _ = ‖ω‖ * ‖z‖ := by rw [norm_mul, norm_mul, Complex.norm_I, one_mul]
  refine ⟨?_, ?_⟩
  · intro κ hκ
    let U : Set ℂ := (fun r : ℝ => (r : ℂ)) '' Icc (-1 : ℝ) 1
    have hUO : U ⊂ univ := ⟨subset_univ _, fun hsub => hκ (hsub (mem_univ κ))⟩
    have hκ_seq : ∀ n l, l ≤ n → (superoscFreq n l : ℂ) ∈ U := fun n l hl =>
      ⟨superoscFreq n l, superoscFreq_mem_Icc hl, rfl⟩
    obtain ⟨C₀, hC₀, hweighted⟩ := superoscExponential_tendsto_weightedSup κ
    let C₁ : ℝ := max C₀ (max 1 ‖κ‖)
    have hC₁_nn : 0 ≤ C₁ := le_trans zero_le_one (le_trans (le_max_left _ _) (le_max_right _ _))
    have hC₀_le : C₀ ≤ C₁ := le_max_left _ _
    have h1_le : 1 ≤ C₁ := le_trans (le_max_left _ _) (le_max_right _ _)
    have hκ_le : ‖κ‖ ≤ C₁ := le_trans (le_max_right _ _) (le_max_right _ _)
    have hweighted₁ : ∀ ε : ℝ, 0 < ε → ∃ N : ℕ, ∀ n : ℕ, N ≤ n → ∀ z : ℂ,
        ‖supershiftApprox φ (superoscCoeff κ) (fun m l => (superoscFreq m l : ℂ)) n z -
          φ κ z‖ * Real.exp (-C₁ * ‖z‖) < ε := by
      intro ε hε
      obtain ⟨N, hN⟩ := hweighted ε hε
      refine ⟨N, fun n hn z => ?_⟩
      have hexp_le : Real.exp (-C₁ * ‖z‖) ≤ Real.exp (-C₀ * ‖z‖) := by
        apply Real.exp_le_exp.mpr
        nlinarith [norm_nonneg z]
      exact (mul_le_mul_of_nonneg_left hexp_le (norm_nonneg _)).trans_lt (hN n hn z)
    obtain ⟨N₁, hN₁⟩ := hweighted₁ 1 zero_lt_one
    let L : ℕ → ℝ := fun n =>
      if n < N₁ then
        (∑ l ∈ Finset.range (n + 1), ‖superoscCoeff κ n l‖) + 1
      else
        sSup ((fun z : ℂ => ‖supershiftApprox φ (superoscCoeff κ)
          (fun m l => (superoscFreq m l : ℂ)) n z - φ κ z‖ * Real.exp (-C₁ * ‖z‖)) '' univ)
    have hL_nn : ∀ n : ℕ, 0 ≤ L n := by
      intro n
      dsimp only [L]
      split_ifs with hlt
      · positivity
      · have hne : N₁ ≤ n := Nat.le_of_not_lt hlt
        have hbdd : BddAbove ((fun z : ℂ => ‖supershiftApprox φ (superoscCoeff κ)
            (fun m l => (superoscFreq m l : ℂ)) n z - φ κ z‖ *
              Real.exp (-C₁ * ‖z‖)) '' univ) := by
          refine ⟨1, ?_⟩
          rintro _ ⟨z, _, rfl⟩
          exact (hN₁ n hne z).le
        exact le_trans (mul_nonneg (norm_nonneg _) (Real.exp_nonneg _))
          (le_csSup hbdd ⟨0, mem_univ _, rfl⟩)
    have hL_bound : ∀ n z, z ∈ hG.Ω →
        ‖supershiftApprox φ (superoscCoeff κ) (fun m l => (superoscFreq m l : ℂ)) n z - φ κ z‖ ≤
          L n * Real.exp (C₁ * ‖z‖) := by
      intro n z hz
      dsimp only [L]
      split_ifs with hlt
      · have hsum_le : ‖supershiftApprox φ (superoscCoeff κ)
            (fun m l => (superoscFreq m l : ℂ)) n z‖ ≤
            (∑ l ∈ Finset.range (n + 1), ‖superoscCoeff κ n l‖) * Real.exp (C₁ * ‖z‖) := by
          rw [supershiftApprox_apply]
          calc
            ‖∑ l ∈ Finset.range (n + 1), superoscCoeff κ n l *
                φ (superoscFreq n l : ℂ) z‖
              ≤ ∑ l ∈ Finset.range (n + 1),
                  ‖superoscCoeff κ n l * φ (superoscFreq n l : ℂ) z‖ := norm_sum_le _ _
            _ ≤ ∑ l ∈ Finset.range (n + 1), ‖superoscCoeff κ n l‖ * Real.exp (C₁ * ‖z‖) := by
                refine Finset.sum_le_sum fun l hl => ?_
                rw [norm_mul]
                have hfl := superoscFreq_mem_Icc (Nat.lt_succ_iff.mp (Finset.mem_range.mp hl))
                have hfl_norm : ‖(superoscFreq n l : ℂ)‖ ≤ 1 := by
                  rw [Complex.norm_real, Real.norm_eq_abs, abs_le]
                  exact hfl
                have hterm := hφ_bound (superoscFreq n l : ℂ) (mem_univ _) z hz
                dsimp only [A, B] at hterm
                rw [one_mul] at hterm
                calc
                  ‖superoscCoeff κ n l‖ * ‖φ (superoscFreq n l : ℂ) z‖
                    ≤ ‖superoscCoeff κ n l‖ * Real.exp (‖(superoscFreq n l : ℂ)‖ * ‖z‖) :=
                      mul_le_mul_of_nonneg_left hterm (norm_nonneg _)
                  _ ≤ ‖superoscCoeff κ n l‖ * Real.exp (C₁ * ‖z‖) := by
                      gcongr
                      exact hfl_norm.trans h1_le
            _ = (∑ l ∈ Finset.range (n + 1), ‖superoscCoeff κ n l‖) * Real.exp (C₁ * ‖z‖) := by
                rw [← Finset.sum_mul]
        have hφ_le : ‖φ κ z‖ ≤ Real.exp (C₁ * ‖z‖) := by
          have h0 := hφ_bound κ (mem_univ _) z hz
          dsimp only [A, B] at h0
          rw [one_mul] at h0
          exact h0.trans (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right hκ_le (norm_nonneg z)))
        calc
          ‖supershiftApprox φ (superoscCoeff κ) (fun m l => (superoscFreq m l : ℂ)) n z -
              φ κ z‖
            ≤ ‖supershiftApprox φ (superoscCoeff κ)
                (fun m l => (superoscFreq m l : ℂ)) n z‖ + ‖φ κ z‖ := norm_sub_le _ _
          _ ≤ (∑ l ∈ Finset.range (n + 1), ‖superoscCoeff κ n l‖) * Real.exp (C₁ * ‖z‖) +
                1 * Real.exp (C₁ * ‖z‖) := by
              rw [one_mul]; exact add_le_add hsum_le hφ_le
          _ = ((∑ l ∈ Finset.range (n + 1), ‖superoscCoeff κ n l‖) + 1) * Real.exp (C₁ * ‖z‖) := by
              ring
      · have hne : N₁ ≤ n := Nat.le_of_not_lt hlt
        have hbdd : BddAbove ((fun z : ℂ => ‖supershiftApprox φ (superoscCoeff κ)
            (fun m l => (superoscFreq m l : ℂ)) n z - φ κ z‖ *
              Real.exp (-C₁ * ‖z‖)) '' univ) := by
          refine ⟨1, ?_⟩
          rintro _ ⟨w, _, rfl⟩
          exact (hN₁ n hne w).le
        have hcsup := le_csSup hbdd ⟨z, mem_univ _, rfl⟩
        calc
          ‖supershiftApprox φ (superoscCoeff κ) (fun m l => (superoscFreq m l : ℂ)) n z -
              φ κ z‖
            = (‖supershiftApprox φ (superoscCoeff κ) (fun m l => (superoscFreq m l : ℂ)) n z -
                φ κ z‖ * Real.exp (-C₁ * ‖z‖)) * Real.exp (C₁ * ‖z‖) := by
                rw [mul_assoc, ← Real.exp_add]
                simp
          _ ≤ sSup ((fun z : ℂ => ‖supershiftApprox φ (superoscCoeff κ)
                (fun m l => (superoscFreq m l : ℂ)) n z - φ κ z‖ *
                  Real.exp (-C₁ * ‖z‖)) '' univ) * Real.exp (C₁ * ‖z‖) :=
                mul_le_mul_of_nonneg_right hcsup (Real.exp_nonneg _)
    have hL_lim : Tendsto L atTop (𝓝 0) := by
      rw [Metric.tendsto_atTop]
      intro ε hε
      obtain ⟨N₂, hN₂⟩ := hweighted₁ (ε / 2) (half_pos hε)
      refine ⟨max N₁ N₂, fun n hn => ?_⟩
      have hne : N₁ ≤ n := (le_max_left _ _).trans hn
      have hn₂ : N₂ ≤ n := (le_max_right _ _).trans hn
      have hnot : ¬n < N₁ := not_lt.mpr hne
      have hLn_eq : L n = sSup ((fun z : ℂ => ‖supershiftApprox φ (superoscCoeff κ)
          (fun m l => (superoscFreq m l : ℂ)) n z - φ κ z‖ * Real.exp (-C₁ * ‖z‖)) '' univ) := by
        dsimp only [L]
        exact ite_eq_right_iff.mpr fun h => (hnot h).elim
      have hLn_nn : 0 ≤ L n := hL_nn n
      have hLn_le : L n ≤ ε / 2 := by
        rw [hLn_eq]
        refine csSup_le ⟨_, ⟨0, mem_univ _, rfl⟩⟩ ?_
        rintro _ ⟨z, _, rfl⟩
        exact (hN₂ n hn₂ z).le
      rw [Real.dist_eq, sub_zero, abs_of_nonneg hLn_nn]
      linarith
    have hsup := waveFunction_supershift_property hG hUO hφ_holo hA_nn hB_nn
      hφ_bound hκ_seq ⟨mem_univ κ, hκ⟩ hC₁_nn hL_nn hL_bound hL_lim
    have hadm := waveFunction_admitsSupershift hG hUO hφ_holo hA_nn hB_nn
      hφ_bound hκ_seq ⟨mem_univ κ, hκ⟩ hC₁_nn hL_nn hL_bound hL_lim
    exact ⟨hsup.1, hadm.2⟩
  · intro t ht x
    rw [← differentiableOn_univ]
    refine differentiableOn_waveFunction_param hG isOpen_univ hφ_holo hA_nn hB_nn
      hA_cont hB_cont hφ_bound (fun z _ => ?_) ht x
    exact (Complex.differentiable_exp.comp
      ((differentiable_const Complex.I |>.mul differentiable_id).mul_const z)).differentiableOn

end Papers.arxiv_2102_11795
