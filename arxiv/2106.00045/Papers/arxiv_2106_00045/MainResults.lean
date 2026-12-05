module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Faouzi Haddouchi, "Existence results for a
   generalized fractional boundary value problem in $b$-metric space", arXiv:2106.00045 (v1),
   https://arxiv.org/abs/2106.00045. Original paper copyright (c) 2021 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2106_00045.Operators

import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Tactic

/-!
# Main Existence and Uniqueness Results

Formalizes Section 3 of Faouzi Haddouchi, *Existence results for a generalized fractional boundary
value problem in $b$-metric space* (`arXiv:2106.00045v1`), building on the integral operators and
kernel bounds in `Papers.arxiv_2106_00045.Operators`:

- **Banach existence and uniqueness (``)**: `Papers.arxiv_2106_00045.thmm1` proves
  existence and uniqueness of a solution on $[0, 1]$ under `(H1)`–`(H2)` and `\eqref{eq3.2}`.
- **$\gamma$-$\psi$-Geraghty existence (``)**: `Papers.arxiv_2106_00045.thmm2`
  proves existence of a nonnegative solution $u \ge 0$ on $[0, 1]$ under `(H3)` and `(i)`–`(iv)`.
  A compiling counterexample (`Papers.arxiv_2106_00045.thmm2_strict_pos_counterexample`) shows
  that the hypotheses of `` do not rule out the trivial identically zero solution, so
  `"positive solution"` holds in the nonnegative sense $u \ge 0$ (and fails if interpreted as
  strict positivity $u > 0$ or $u \not\equiv 0$), while
  `Papers.arxiv_2106_00045.thmm2_nontrivial_witness` exhibits an unconditional strictly positive
  solution on $(0, 1)$ when $f \equiv 1$.

## Main declarations

- `Papers.arxiv_2106_00045.thmm1`.
- `Papers.arxiv_2106_00045.thmm2`,
  `Papers.arxiv_2106_00045.thmm2_strict_pos_counterexample`,
  `Papers.arxiv_2106_00045.thmm2_nontrivial_witness`.

## Source correspondence

- `main.tex`, Section 3 (`arXiv:2106.00045v1`):
  - ``, `\eqref{eq3.2}`: `Papers.arxiv_2106_00045.thmm1`.
  - ``: `Papers.arxiv_2106_00045.thmm2`,
    `Papers.arxiv_2106_00045.thmm2_strict_pos_counterexample`,
    `Papers.arxiv_2106_00045.thmm2_nontrivial_witness`.

## Formalization notes

- Theorem ``: the statement asserts at least one `"positive solution"`, while `(H3)`
  assumes $f \in C([0, 1] \times [0, \infty), [0, \infty))$ without a nonzero lower bound at
  $u = 0$ (indeed Example 4.1 defines $f(t, u) = c u$ with $f(t, 0) = 0$). Under these hypotheses
  the identically zero function $u \equiv 0$ can be the unique solution
  (`thmm2_strict_pos_counterexample`), so existence holds for nonnegative solutions $u \ge 0$
  (`thmm2`), whereas strict positivity ($u > 0$ on $(0, 1)$ or $u \not\equiv 0$) fails in general.
  When $f$ is strictly positive (for example $f \equiv 1$ in `thmm2_nontrivial_witness`), the
  solution obtained from `thmm2` is strictly positive on $(0, 1)$.
-/

public section

namespace Papers.arxiv_2106_00045

open Filter MeasureTheory PaperLib.MeasureTheory Set
open scoped ContDiff Interval Topology

section MainResults

private lemma isGeraghtyPsi_le_self {ψ : ℝ → ℝ} (hψ : BMetric.IsGeraghtyPsi ψ) {x : ℝ}
    (hx : 0 ≤ x) : ψ x ≤ x := by
  have h := (hψ.2.2.2 2 (by norm_num) (x / 2) (by linarith)).2
  simpa only [show (2 : ℝ) * (x / 2) = x by ring] using h

/-- Existence and uniqueness via Banach contraction in the squared-$b$-metric on
$C([0, 1], \mathbb{R})$: for $2 < \alpha \le 3$, $\eta \in (0, 1]$, `IsPsiScale φ 0 1` with
$\varphi \in C^{\lfloor \alpha \rfloor + 1}([0, 1])$ and $\varphi([0, 1]) \subseteq [0, 1]$,
$\beta \ge 0$, continuous $f : [0, 1] \times \mathbb{R} \to \mathbb{R}$ satisfying
$|f(t, u) - f(t, v)| \le g(t)|u - v|$ for a continuous nonzero $g \ge 0$ bounded strictly below
$\mu \Gamma(\alpha) / (\sqrt{2}[\Phi(1)]^{\alpha - 1}\varphi'(1))$ on $[0, 1]$, the nonlinear
$\varphi$-Riemann–Liouville boundary value problem admits a unique solution on $[0, 1]$. Note that
$0 < \mu$ and $\beta < (\alpha - 1)\varphi'(1) [\Phi(1)]^{\alpha - 2} / [\Phi(\eta)]^{\alpha - 1}$
follow from `(H2)` and `\eqref{eq3.2}`. -/
theorem thmm1 {φ : ℝ → ℝ} {α β η : ℝ} {f : ℝ → ℝ → ℝ} {g : ℝ → ℝ}
    (hφ : IsPsiScale φ 0 1) (hφcd : ContDiffOn ℝ (Nat.floor α + 1) φ (Icc 0 1))
    (hφ_ran : ∀ x ∈ Icc 0 1, φ x ∈ Icc 0 1)
    (hα_lo : 2 < α) (hα_hi : α ≤ 3) (hη : η ∈ Ioc 0 1) (hβ0 : 0 ≤ β)
    (hf : ContinuousOn (fun p : ℝ × ℝ ↦ f p.1 p.2) (Icc 0 1 ×ˢ univ))
    (hg_cont : ContinuousOn g (Icc 0 1)) (hg_nn : ∀ t ∈ Icc (0 : ℝ) 1, 0 ≤ g t)
    (hg_ne : ∃ t ∈ Icc (0 : ℝ) 1, g t ≠ 0)
    (hH2 : ∀ t ∈ Icc (0 : ℝ) 1, ∀ u v : ℝ, |f t u - f t v| ≤ g t * |u - v|)
    (hbound : ∀ t ∈ Icc (0 : ℝ) 1,
      g t < muConst φ α β η * Real.Gamma α /
        (Real.sqrt 2 * (phiShift φ 1) ^ (α - 1) * deriv φ 1)) :
    ∃ u : C(Icc (0 : ℝ) 1, ℝ),
      IsBvpSolution φ α β η (fun t ↦ f t (Function.extend Subtype.val u (fun _ ↦ 0) t))
        (Function.extend Subtype.val u (fun _ ↦ 0)) ∧
      ∀ v : ℝ → ℝ, IsBvpSolution φ α β η (fun t ↦ f t (v t)) v →
        ∀ t : Icc (0 : ℝ) 1, v t.1 = u t := by
  let K := Icc (0 : ℝ) 1
  let d : C(K, ℝ) → C(K, ℝ) → ℝ := BMetric.continuousMapSqDist
  let A : C(K, ℝ) → C(K, ℝ) := bvpOperator β hφ hα_lo hη hf
  have h0_cc : (0 : ℝ) ∈ Icc (0 : ℝ) 1 := ⟨le_rfl, zero_le_one⟩
  have h1_cc : (1 : ℝ) ∈ Icc (0 : ℝ) 1 := ⟨zero_le_one, le_rfl⟩
  have hd : BMetric.IsBMetric 2 d := BMetric.isBMetric_two_continuousMapSqDist
  have hc : BMetric.IsComplete d := BMetric.isComplete_continuousMapSqDist
  have hg_c : Continuous (fun t : K ↦ g t.1) := by
    rw [continuousOn_iff_continuous_domRestrict] at hg_cont
    exact hg_cont
  have : Nonempty K := ⟨⟨0, h0_cc⟩⟩
  obtain ⟨t₀, _, ht₀_max⟩ := isCompact_univ.exists_isMaxOn Set.univ_nonempty hg_c.continuousOn
  let gNorm : ℝ := g t₀.1
  have hgNorm_ge : ∀ s ∈ Icc (0 : ℝ) 1, g s ≤ gNorm := fun s hs ↦
    ht₀_max (mem_univ ⟨s, hs⟩)
  have hgNorm_pos : 0 < gNorm := by
    rcases hg_ne with ⟨s, hs, hne⟩
    have hs_pos : 0 < g s := lt_of_le_of_ne (hg_nn s hs) (Ne.symm hne)
    exact hs_pos.trans_le (hgNorm_ge s hs)
  have hGam_pos : 0 < Real.Gamma α := Real.Gamma_pos_of_pos (by linarith)
  have hΦ1_pos : 0 < phiShift φ 1 := by
    rw [phiShift_def]
    exact sub_pos.mpr (hφ.strictMonoOn h0_cc h1_cc zero_lt_one)
  have hd1_pos : 0 < deriv φ 1 := hφ.deriv_pos 1 h1_cc
  have hΦη_pos : 0 < phiShift φ η := by
    rw [phiShift_def]
    exact sub_pos.mpr (hφ.strictMonoOn h0_cc (Ioc_subset_Icc_self hη) hη.1)
  have hμ_pos : 0 < muConst φ α β η := by
    have hden_right_pos : 0 < Real.sqrt 2 * (phiShift φ 1) ^ (α - 1) * deriv φ 1 :=
      mul_pos (mul_pos (Real.sqrt_pos.mpr zero_lt_two) (Real.rpow_pos_of_pos hΦ1_pos _)) hd1_pos
    have hlt := (lt_div_iff₀ hden_right_pos).mp (hgNorm_pos.trans (hbound t₀.1 t₀.2))
    rw [zero_mul] at hlt
    exact (mul_pos_iff_of_pos_right hGam_pos).mp hlt
  have hβ_lt :
      β < (α - 1) * deriv φ 1 * (phiShift φ 1) ^ (α - 2) / (phiShift φ η) ^ (α - 1) := by
    have hμ_sub : 0 < (α - 1) * deriv φ 1 * (phiShift φ 1) ^ (α - 2) -
        β * (phiShift φ η) ^ (α - 1) := by
      simpa only [muConst_def] using hμ_pos
    exact (lt_div_iff₀ (Real.rpow_pos_of_pos hΦη_pos _)).mpr (sub_pos.mp hμ_sub)
  have hden_pos : 0 < muConst φ α β η * Real.Gamma α := mul_pos hμ_pos hGam_pos
  let q : ℝ := gNorm * deriv φ 1 * (phiShift φ 1) ^ (α - 1) / (muConst φ α β η * Real.Gamma α)
  let lam : ℝ := q ^ 2
  have hq_pos : 0 < q :=
    div_pos (mul_pos (mul_pos hgNorm_pos hd1_pos) (Real.rpow_pos_of_pos hΦ1_pos _)) hden_pos
  have hlam_pos : 0 < lam := sq_pos_of_pos hq_pos
  have hq_lt : q < 1 / Real.sqrt 2 := by
    have hlt := hbound t₀.1 t₀.2
    have h1 : 0 < Real.sqrt 2 * (phiShift φ 1) ^ (α - 1) * deriv φ 1 :=
      mul_pos (mul_pos (Real.sqrt_pos.mpr zero_lt_two) (Real.rpow_pos_of_pos hΦ1_pos _)) hd1_pos
    have h2 : gNorm * (Real.sqrt 2 * (phiShift φ 1) ^ (α - 1) * deriv φ 1) <
        muConst φ α β η * Real.Gamma α := (lt_div_iff₀ h1).mp hlt
    have hq_eq : q =
        (gNorm * (Real.sqrt 2 * (phiShift φ 1) ^ (α - 1) * deriv φ 1)) /
          (Real.sqrt 2 * (muConst φ α β η * Real.Gamma α)) := by
      have hs2 : Real.sqrt 2 ≠ 0 := (Real.sqrt_pos.mpr zero_lt_two).ne'
      dsimp only [q]
      field_simp [hs2, hden_pos.ne']
    rw [hq_eq, div_lt_div_iff₀ (mul_pos (Real.sqrt_pos.mpr zero_lt_two) hden_pos)
      (Real.sqrt_pos.mpr zero_lt_two)]
    nlinarith [Real.sqrt_pos.mpr zero_lt_two]
  have hlam_lt : lam < 1 / 2 := by
    have hsq : q ^ 2 < (1 / Real.sqrt 2) ^ 2 :=
      pow_lt_pow_left₀ hq_lt hq_pos.le (by norm_num)
    have hrhs : (1 / Real.sqrt 2) ^ 2 = 1 / 2 := by
      rw [div_pow, one_pow, Real.sq_sqrt zero_le_two]
    exact hsq.trans_eq hrhs
  have hcontr : ∀ u v : C(K, ℝ), d (A u) (A v) ≤ lam * d u v := by
    intro u v
    have hM_nn : 0 ≤ lam * d u v := mul_nonneg hlam_pos.le (hd.nonneg u v)
    rw [BMetric.continuousMapSqDist_le_iff hM_nn]
    intro t
    let clamp : ℝ → K := fun s ↦
      ⟨max 0 (min 1 s), ⟨le_max_left _ _, max_le zero_le_one (min_le_left _ _)⟩⟩
    have hclamp_cont : Continuous clamp :=
      Continuous.subtype_mk (continuous_const.max (continuous_const.min continuous_id)) _
    let F : ℝ → ℝ := fun s ↦ f s (u (clamp s)) - f s (v (clamp s))
    have hF_cont : ContinuousOn F (Icc 0 1) := by
      have hf_u : ContinuousOn (fun s ↦ f s (u (clamp s))) (Icc 0 1) :=
        hf.comp (continuousOn_id.prodMk (u.continuous.comp hclamp_cont).continuousOn)
          fun s hs ↦ ⟨hs, mem_univ _⟩
      have hf_v : ContinuousOn (fun s ↦ f s (v (clamp s))) (Icc 0 1) :=
        hf.comp (continuousOn_id.prodMk (v.continuous.comp hclamp_cont).continuousOn)
          fun s hs ↦ ⟨hs, mem_univ _⟩
      exact hf_u.sub hf_v
    have hF_bd : ∀ s ∈ Icc (0 : ℝ) 1, |F s| ≤ gNorm * Real.sqrt (d u v) := by
      intro s hs
      have hsub := hH2 s hs (u (clamp s)) (v (clamp s))
      have hu_diff : |u (clamp s) - v (clamp s)| ≤ Real.sqrt (d u v) := by
        rw [← Real.sqrt_sq (abs_nonneg _), sq_abs]
        exact Real.sqrt_le_sqrt (BMetric.sq_sub_le_continuousMapSqDist u v (clamp s))
      calc
        |F s| ≤ g s * |u (clamp s) - v (clamp s)| := hsub
        _ ≤ gNorm * Real.sqrt (d u v) :=
          mul_le_mul (hgNorm_ge s hs) hu_diff (abs_nonneg _) hgNorm_pos.le
    have hpt_bd : |A u t - A v t| ≤ q * Real.sqrt (d u v) := by
      have hint_u : IntervalIntegrable
          (fun s ↦ greensFun φ α β η t.1 s * deriv φ s * f s (u (clamp s))) volume 0 1 := by
        have hG_cont : ContinuousOn (fun s ↦ greensFun φ α β η t.1 s) (Icc 0 1) :=
          (lem1_4_continuousOn hφ hα_lo hη (β := β)).comp
            (continuousOn_const.prodMk continuousOn_id) fun s hs ↦ ⟨t.2, hs⟩
        have hf_u : ContinuousOn (fun s ↦ f s (u (clamp s))) (Icc 0 1) :=
          hf.comp (continuousOn_id.prodMk (u.continuous.comp hclamp_cont).continuousOn)
            fun s hs ↦ ⟨hs, mem_univ _⟩
        exact ((hG_cont.mul hφ.continuousOn_deriv).mul hf_u).intervalIntegrable_of_Icc zero_le_one
      have hint_v : IntervalIntegrable
          (fun s ↦ greensFun φ α β η t.1 s * deriv φ s * f s (v (clamp s))) volume 0 1 := by
        have hG_cont : ContinuousOn (fun s ↦ greensFun φ α β η t.1 s) (Icc 0 1) :=
          (lem1_4_continuousOn hφ hα_lo hη (β := β)).comp
            (continuousOn_const.prodMk continuousOn_id) fun s hs ↦ ⟨t.2, hs⟩
        have hf_v : ContinuousOn (fun s ↦ f s (v (clamp s))) (Icc 0 1) :=
          hf.comp (continuousOn_id.prodMk (v.continuous.comp hclamp_cont).continuousOn)
            fun s hs ↦ ⟨hs, mem_univ _⟩
        exact ((hG_cont.mul hφ.continuousOn_deriv).mul hf_v).intervalIntegrable_of_Icc zero_le_one
      have hdiff_int : A u t - A v t =
          ∫ s in (0 : ℝ)..1, greensFun φ α β η t.1 s * deriv φ s * F s := by
        dsimp only [A]
        rw [bvpOperator_apply, bvpOperator_apply, ← intervalIntegral.integral_sub hint_u hint_v]
        refine intervalIntegral.integral_congr fun s _ ↦ ?_
        dsimp only [F, clamp]
        ring
      rw [hdiff_int]
      have hbd := bvp_kernel_sup_integral_bound hφ hφ_ran hα_lo hη hβ0 hβ_lt hF_cont hF_bd t
      refine hbd.trans_eq ?_
      dsimp only [q]
      ring
    have hsq : (A u t - A v t) ^ 2 ≤ (q * Real.sqrt (d u v)) ^ 2 := by
      rw [← sq_abs]
      exact pow_le_pow_left₀ (abs_nonneg _) hpt_bd 2
    refine hsq.trans_eq ?_
    rw [mul_pow, Real.sq_sqrt (hd.nonneg u v)]
  obtain ⟨u, hu_fix, hu_uniq, _⟩ := thmp1_banach hd hc hlam_pos hlam_lt hcontr
  let uExt : ℝ → ℝ := Function.extend Subtype.val u (fun _ ↦ 0)
  have hh_cont : ContinuousOn (fun t ↦ f t (uExt t)) (Icc 0 1) := by
    have hu_cont : ContinuousOn uExt (Icc 0 1) := by
      rw [continuousOn_iff_continuous_domRestrict]
      refine u.continuous.congr fun t ↦ ?_
      exact (Subtype.val_injective.extend_apply u (fun _ ↦ 0) t).symm
    exact hf.comp (continuousOn_id.prodMk hu_cont) fun t ht ↦ ⟨ht, mem_univ _⟩
  have hu_int : ∀ t ∈ Icc (0 : ℝ) 1,
      uExt t = ∫ s in (0 : ℝ)..1, greensFun φ α β η t s * deriv φ s * f s (uExt s) := by
    intro t ht
    have hxt : uExt t = u ⟨t, ht⟩ := Subtype.val_injective.extend_apply u (fun _ ↦ 0) ⟨t, ht⟩
    have hfix_t := congrArg (fun g : C(K, ℝ) ↦ g ⟨t, ht⟩) hu_fix.eq.symm
    rw [hxt, hfix_t, bvpOperator_apply_eq_restrict]
  refine ⟨u, (lem1_3_iff hφ hφcd hα_lo hα_hi hη hμ_pos.ne' hh_cont).mpr hu_int, ?_⟩
  intro v hv t
  have hv_cont : ContinuousOn (fun s ↦ f s (v s)) (Icc 0 1) :=
    hf.comp (continuousOn_id.prodMk hv.continuousOn) fun s hs ↦ ⟨hs, mem_univ _⟩
  have hv_int := (lem1_3_iff hφ hφcd hα_lo hα_hi hη hμ_pos.ne' hv_cont).mp hv
  let vK : C(K, ℝ) := ⟨fun s ↦ v s.1, by
    have hv' := hv.continuousOn
    rw [continuousOn_iff_continuous_domRestrict] at hv'
    exact hv'⟩
  have hv_fix : Function.IsFixedPt A vK := by
    ext s
    have h1 := bvpOperator_apply_eq_restrict β hφ hα_lo hη hf vK s
    have h2 : ∫ r in (0 : ℝ)..1, greensFun φ α β η s.1 r * deriv φ r *
          f r (Function.extend Subtype.val vK (fun _ ↦ 0) r) =
        ∫ r in (0 : ℝ)..1, greensFun φ α β η s.1 r * deriv φ r * f r (v r) := by
      refine intervalIntegral.integral_congr fun r hr ↦ ?_
      rw [uIcc_of_le zero_le_one] at hr
      have hext : Function.extend Subtype.val vK (fun _ ↦ 0) r = v r :=
        Subtype.val_injective.extend_apply vK (fun _ ↦ 0) ⟨r, hr⟩
      rw [hext]
    change A vK s = vK s
    dsimp only [A]
    rw [h1, h2, ← hv_int s.1 s.2]
    rfl
  have hveq := hu_uniq vK hv_fix
  exact congrArg (fun g : C(K, ℝ) ↦ g t) hveq

/-- Existence of a nonnegative solution via $\gamma$-$\psi$-Geraghty contraction on the
nonnegative cone $C([0, 1], [0, \infty))$: for $2 < \alpha \le 3$, $\eta \in (0, 1]$,
`IsPsiScale φ 0 1` with $\varphi \in C^{\lfloor \alpha \rfloor + 1}([0, 1])$ and
$\varphi([0, 1]) \subseteq [0, 1]$,
$0 \le \beta < (\alpha - 1)\varphi'(1) [\Phi(1)]^{\alpha - 2} / [\Phi(\eta)]^{\alpha - 1}$,
continuous $f : [0, 1] \times [0, \infty) \to [0, \infty)$ satisfying the Geraghty difference
bound with $\psi \in \Psi$ and $\theta \in \Theta_2$, and $\tau$-admissibility, initial
condition, and orbital limit preservation for `bvpNonnegOperator`, the nonlinear
$\varphi$-Riemann–Liouville boundary value problem admits at least one nonnegative solution
$u \ge 0$ on $[0, 1]$. -/
theorem thmm2 {φ : ℝ → ℝ} {α β η : ℝ} {f : ℝ → ℝ → ℝ}
    {ψ θ : ℝ → ℝ} {τ : ℝ → ℝ → ℝ}
    (hφ : IsPsiScale φ 0 1) (hφcd : ContDiffOn ℝ (Nat.floor α + 1) φ (Icc 0 1))
    (hφ_ran : ∀ x ∈ Icc 0 1, φ x ∈ Icc 0 1)
    (hα_lo : 2 < α) (hα_hi : α ≤ 3) (hη : η ∈ Ioc 0 1) (hβ0 : 0 ≤ β)
    (hβ_lt : β < (α - 1) * deriv φ 1 * (phiShift φ 1) ^ (α - 2) / (phiShift φ η) ^ (α - 1))
    (hf_cont : ContinuousOn (fun p : ℝ × ℝ ↦ f p.1 p.2) (Icc 0 1 ×ˢ Ici 0))
    (hf_nn : ∀ s ∈ Icc (0 : ℝ) 1, ∀ y ≥ 0, 0 ≤ f s y)
    (hψ : BMetric.IsGeraghtyPsi ψ) (hθ : BMetric.IsGeraghtyTheta 2 θ)
    (hH_i : ∀ s : Icc (0 : ℝ) 1,
      ∀ u v : {w : C(Icc (0 : ℝ) 1, ℝ) // ∀ t, 0 ≤ w t},
        |f s.1 (u.1 s) - f s.1 (v.1 s)| ≤
          (1 / (2 * Real.sqrt 2)) *
            (muConst φ α β η * Real.Gamma α / (deriv φ 1 * (phiShift φ 1) ^ (α - 1))) *
            Real.sqrt (ψ (BMetric.continuousMapSqDist u.1 v.1) *
              θ (ψ (BMetric.continuousMapSqDist u.1 v.1))))
    (hH_ii : ∃ u₀ : {w : C(Icc (0 : ℝ) 1, ℝ) // ∀ t, 0 ≤ w t},
      ∀ t : Icc (0 : ℝ) 1, 0 ≤ τ (u₀.1 t)
        ((bvpNonnegOperator hφ hα_lo hη hβ0 hβ_lt hf_cont hf_nn u₀).1 t))
    (hH_iii : ∀ u v : {w : C(Icc (0 : ℝ) 1, ℝ) // ∀ t, 0 ≤ w t},
      (∀ t : Icc (0 : ℝ) 1, 0 ≤ τ (u.1 t) (v.1 t)) →
      ∀ t : Icc (0 : ℝ) 1,
        0 ≤ τ ((bvpNonnegOperator hφ hα_lo hη hβ0 hβ_lt hf_cont hf_nn u).1 t)
          ((bvpNonnegOperator hφ hα_lo hη hβ0 hβ_lt hf_cont hf_nn v).1 t))
    (hH_iv : ∀ (seq : ℕ → {w : C(Icc (0 : ℝ) 1, ℝ) // ∀ t, 0 ≤ w t})
        (l : {w : C(Icc (0 : ℝ) 1, ℝ) // ∀ t, 0 ≤ w t}),
      BMetric.ConvergesTo
        (fun a b : {w : C(Icc (0 : ℝ) 1, ℝ) // ∀ t, 0 ≤ w t} ↦ BMetric.continuousMapSqDist a.1 b.1)
        seq l →
      (∀ n (t : Icc (0 : ℝ) 1), 0 ≤ τ ((seq n).1 t) ((seq (n + 1)).1 t)) →
      ∀ n (t : Icc (0 : ℝ) 1), 0 ≤ τ ((seq n).1 t) (l.1 t)) :
    ∃ u : {w : C(Icc (0 : ℝ) 1, ℝ) // ∀ t, 0 ≤ w t},
      IsBvpSolution φ α β η (fun t ↦ f t (Function.extend Subtype.val u.1 (fun _ ↦ 0) t))
        (Function.extend Subtype.val u.1 (fun _ ↦ 0)) := by
  classical
  let K := Icc (0 : ℝ) 1
  let Cnn := {w : C(K, ℝ) // ∀ t, 0 ≤ w t}
  let d : Cnn → Cnn → ℝ := fun u v ↦ BMetric.continuousMapSqDist u.1 v.1
  let A : Cnn → Cnn := bvpNonnegOperator hφ hα_lo hη hβ0 hβ_lt hf_cont hf_nn
  let γ : Cnn → Cnn → ℝ := fun u v ↦ if ∀ t : K, 0 ≤ τ (u.1 t) (v.1 t) then 1 else 0
  have hd : BMetric.IsBMetric 2 d :=
    BMetric.isBMetric_two_continuousMapSqDist.subtype {w : C(K, ℝ) | ∀ t, 0 ≤ w t}
  have hc : BMetric.IsComplete d := BMetric.isComplete_nonneg_continuousMapSqDist
  have h0_cc : (0 : ℝ) ∈ Icc (0 : ℝ) 1 := ⟨le_rfl, zero_le_one⟩
  have h1_cc : (1 : ℝ) ∈ Icc (0 : ℝ) 1 := ⟨zero_le_one, le_rfl⟩
  have hμ_pos : 0 < muConst φ α β η := bvp_mu_pos hφ hη hβ_lt
  have hGam_pos : 0 < Real.Gamma α := Real.Gamma_pos_of_pos (by linarith)
  have hden_pos : 0 < muConst φ α β η * Real.Gamma α := mul_pos hμ_pos hGam_pos
  have hΦ1_pos : 0 < phiShift φ 1 := by
    rw [phiShift_def]
    exact sub_pos.mpr (hφ.strictMonoOn h0_cc h1_cc zero_lt_one)
  have hd1_pos : 0 < deriv φ 1 := hφ.deriv_pos 1 h1_cc
  have hA_contr : BMetric.IsGenGammaPsiGeraghty 2 d γ ψ θ A := by
    refine BMetric.isGenGammaPsiGeraghty_iff.mpr ⟨hψ, hθ, fun u v ↦ ?_⟩
    by_cases hτ : ∀ t : K, 0 ≤ τ (u.1 t) (v.1 t)
    · have hγ1 : γ u v = 1 := ite_eq_left_iff.mpr fun h ↦ (h hτ).elim
      rw [hγ1, one_mul]
      let P : ℝ := ψ (d u v) * θ (ψ (d u v))
      have hψ_nn : 0 ≤ ψ (d u v) := hψ.nonneg (hd.nonneg u v)
      have hθ_nn : 0 ≤ θ (ψ (d u v)) := hθ.nonneg hψ_nn
      have hP_nn : 0 ≤ P := mul_nonneg hψ_nn hθ_nn
      let Cconst : ℝ := (1 / (2 * Real.sqrt 2)) *
        (muConst φ α β η * Real.Gamma α / (deriv φ 1 * (phiShift φ 1) ^ (α - 1)))
      have hd_bd : d (A u) (A v) ≤ (1 / 8) * P := by
        dsimp only [d]
        rw [BMetric.continuousMapSqDist_le_iff (mul_nonneg (by norm_num) hP_nn)]
        intro t
        let clamp : ℝ → K := fun s ↦
          ⟨max 0 (min 1 s), ⟨le_max_left _ _, max_le zero_le_one (min_le_left _ _)⟩⟩
        have hclamp_cont : Continuous clamp :=
          Continuous.subtype_mk (continuous_const.max (continuous_const.min continuous_id)) _
        let F : ℝ → ℝ := fun s ↦ f s (u.1 (clamp s)) - f s (v.1 (clamp s))
        have hF_cont : ContinuousOn F (Icc 0 1) := by
          have hf_u : ContinuousOn (fun s ↦ f s (u.1 (clamp s))) (Icc 0 1) :=
            hf_cont.comp (continuousOn_id.prodMk (u.1.continuous.comp hclamp_cont).continuousOn)
              fun s hs ↦ ⟨hs, u.2 (clamp s)⟩
          have hf_v : ContinuousOn (fun s ↦ f s (v.1 (clamp s))) (Icc 0 1) :=
            hf_cont.comp (continuousOn_id.prodMk (v.1.continuous.comp hclamp_cont).continuousOn)
              fun s hs ↦ ⟨hs, v.2 (clamp s)⟩
          exact hf_u.sub hf_v
        have hF_bd : ∀ s ∈ Icc (0 : ℝ) 1, |F s| ≤ Cconst * Real.sqrt P := by
          intro s hs
          have hclamp_eq : clamp s = ⟨s, hs⟩ := by
            ext
            simp [clamp, min_eq_right hs.2, max_eq_right hs.1]
          have hsub := hH_i ⟨s, hs⟩ u v
          dsimp only [F]
          rw [hclamp_eq]
          exact hsub
        have hdiff_int : (A u).1 t - (A v).1 t =
            ∫ s in (0 : ℝ)..1, greensFun φ α β η t.1 s * deriv φ s * F s := by
          have hint_u : IntervalIntegrable
              (fun s ↦ greensFun φ α β η t.1 s * deriv φ s * f s (u.1 (clamp s))) volume 0 1 := by
            have hG_cont : ContinuousOn (fun s ↦ greensFun φ α β η t.1 s) (Icc 0 1) :=
              (lem1_4_continuousOn hφ hα_lo hη (β := β)).comp
                (continuousOn_const.prodMk continuousOn_id) fun s hs ↦ ⟨t.2, hs⟩
            have hf_u : ContinuousOn (fun s ↦ f s (u.1 (clamp s))) (Icc 0 1) :=
              hf_cont.comp (continuousOn_id.prodMk (u.1.continuous.comp hclamp_cont).continuousOn)
                fun s hs ↦ ⟨hs, u.2 (clamp s)⟩
            exact ((hG_cont.mul hφ.continuousOn_deriv).mul hf_u).intervalIntegrable_of_Icc
              zero_le_one
          have hint_v : IntervalIntegrable
              (fun s ↦ greensFun φ α β η t.1 s * deriv φ s * f s (v.1 (clamp s))) volume 0 1 := by
            have hG_cont : ContinuousOn (fun s ↦ greensFun φ α β η t.1 s) (Icc 0 1) :=
              (lem1_4_continuousOn hφ hα_lo hη (β := β)).comp
                (continuousOn_const.prodMk continuousOn_id) fun s hs ↦ ⟨t.2, hs⟩
            have hf_v : ContinuousOn (fun s ↦ f s (v.1 (clamp s))) (Icc 0 1) :=
              hf_cont.comp (continuousOn_id.prodMk (v.1.continuous.comp hclamp_cont).continuousOn)
                fun s hs ↦ ⟨hs, v.2 (clamp s)⟩
            exact ((hG_cont.mul hφ.continuousOn_deriv).mul hf_v).intervalIntegrable_of_Icc
              zero_le_one
          dsimp only [A]
          rw [bvpNonnegOperator_apply, bvpNonnegOperator_apply,
            ← intervalIntegral.integral_sub hint_u hint_v]
          refine intervalIntegral.integral_congr fun s _ ↦ ?_
          dsimp only [F, clamp]
          ring
        have hbd := bvp_kernel_sup_integral_bound hφ hφ_ran hα_lo hη hβ0 hβ_lt hF_cont hF_bd t
        rw [← hdiff_int] at hbd
        have hprod_eq :
            ((phiShift φ 1) ^ (α - 1) * deriv φ 1 / (muConst φ α β η * Real.Gamma α)) *
              (Cconst * Real.sqrt P) = (1 / (2 * Real.sqrt 2)) * Real.sqrt P := by
          dsimp only [Cconst]
          field_simp [hden_pos.ne', hd1_pos.ne', (Real.rpow_pos_of_pos hΦ1_pos _).ne']
        have hpt_bd : |(A u).1 t - (A v).1 t| ≤ (1 / (2 * Real.sqrt 2)) * Real.sqrt P :=
          hbd.trans_eq hprod_eq
        have hsq : ((A u).1 t - (A v).1 t) ^ 2 ≤ ((1 / (2 * Real.sqrt 2)) * Real.sqrt P) ^ 2 := by
          rw [← sq_abs]
          exact pow_le_pow_left₀ (abs_nonneg _) hpt_bd 2
        refine hsq.trans_eq ?_
        rw [mul_pow, div_pow, one_pow, mul_pow, Real.sq_sqrt zero_le_two, Real.sq_sqrt hP_nn]
        norm_num
      have h8 : (2 : ℝ) ^ 3 * d (A u) (A v) ≤ θ (ψ (d u v)) * ψ (d u v) := by
        have hmul : (2 : ℝ) ^ 3 * d (A u) (A v) ≤ (2 : ℝ) ^ 3 * ((1 / 8) * P) :=
          mul_le_mul_of_nonneg_left hd_bd (by positivity)
        refine hmul.trans_eq ?_
        dsimp only [P]
        ring
      exact (isGeraghtyPsi_le_self hψ (mul_nonneg (by positivity) (hd.nonneg _ _))).trans h8
    · have hγ0 : γ u v = 0 := ite_eq_right_iff.mpr fun h ↦ (hτ h).elim
      rw [hγ0, zero_mul]
      have hψ_nn : 0 ≤ ψ (d u v) := hψ.nonneg (hd.nonneg u v)
      exact mul_nonneg (hθ.nonneg hψ_nn) hψ_nn
  have hadm : BMetric.IsGammaAdmissible γ A := by
    intro u v huv
    have hτ : ∀ t : K, 0 ≤ τ (u.1 t) (v.1 t) := by
      by_contra hno
      have h0 : γ u v = 0 := ite_eq_right_iff.mpr fun h ↦ (hno h).elim
      linarith
    exact le_of_eq (ite_eq_left_iff.mpr fun h ↦ (h (hH_iii u v hτ)).elim).symm
  have hx₀ : ∃ u₀ : Cnn, 1 ≤ γ u₀ (A u₀) := by
    rcases hH_ii with ⟨u₀, hu₀⟩
    exact ⟨u₀, le_of_eq (ite_eq_left_iff.mpr fun h ↦ (h hu₀).elim).symm⟩
  have hlim : ∀ (seq : ℕ → Cnn) (l : Cnn), BMetric.ConvergesTo d seq l →
      (∀ n, 1 ≤ γ (seq n) (seq (n + 1))) → ∀ n, 1 ≤ γ (seq n) l := by
    intro seq l hconv hseqγ n
    have hseqτ : ∀ k (t : K), 0 ≤ τ ((seq k).1 t) ((seq (k + 1)).1 t) := by
      intro k
      by_contra hno
      have h0 : γ (seq k) (seq (k + 1)) = 0 := ite_eq_right_iff.mpr fun h ↦ (hno h).elim
      linarith [hseqγ k]
    exact le_of_eq (ite_eq_left_iff.mpr fun h ↦ (h (hH_iv seq l hconv hseqτ n)).elim).symm
  obtain ⟨u, hu_fix⟩ := thmp2_geraghty hd hc hA_contr hadm hx₀ hlim
  let uExt : ℝ → ℝ := Function.extend Subtype.val u.1 (fun _ ↦ 0)
  have hu_cont : ContinuousOn uExt (Icc 0 1) := by
    rw [continuousOn_iff_continuous_domRestrict]
    refine u.1.continuous.congr fun t ↦ ?_
    exact (Subtype.val_injective.extend_apply u.1 (fun _ ↦ 0) t).symm
  have hh_cont : ContinuousOn (fun t ↦ f t (uExt t)) (Icc 0 1) :=
    hf_cont.comp (continuousOn_id.prodMk hu_cont) fun t ht ↦ by
      refine ⟨ht, ?_⟩
      have hext : uExt t = u.1 ⟨t, ht⟩ := Subtype.val_injective.extend_apply u.1 (fun _ ↦ 0) ⟨t, ht⟩
      exact mem_Ici.mpr (by simpa only [hext] using u.2 ⟨t, ht⟩)
  have hu_int : ∀ t ∈ Icc (0 : ℝ) 1,
      uExt t = ∫ s in (0 : ℝ)..1, greensFun φ α β η t s * deriv φ s * f s (uExt s) := by
    intro t ht
    have hxt : uExt t = u.1 ⟨t, ht⟩ := Subtype.val_injective.extend_apply u.1 (fun _ ↦ 0) ⟨t, ht⟩
    have hfix_t := congrArg (fun g : Cnn ↦ g.1 ⟨t, ht⟩) hu_fix.eq.symm
    rw [hxt, hfix_t, bvpNonnegOperator_apply_eq_restrict]
  exact ⟨u, (lem1_3_iff hφ hφcd hα_lo hα_hi hη hμ_pos.ne' hh_cont).mpr hu_int⟩

/-- Counterexample to strict positivity under the nonnegative Geraghty hypotheses: taking
$\varphi = \mathrm{id}$, $\alpha = 5 / 2$, $\beta = 0$, $\eta = 1 / 2$,
$\tau(x, y) = 1$, $\psi = \mathrm{id}$, $\theta(t) = 0$, $u_0 \equiv 0$, and $f \equiv 0$, all
standing assumptions, continuity/nonnegativity of $f$, and the $\gamma$-$\psi$-Geraghty,
admissibility, initial-point, and sequential-limit conditions hold and yield a nonnegative
solution, yet every solution satisfies $u(t) = 0$ for all $t \in [0, 1]$ and cannot be strictly
positive anywhere on $[0, 1]$. -/
theorem thmm2_strict_pos_counterexample :
    let φ : ℝ → ℝ := id
    let α : ℝ := 5 / 2
    let β : ℝ := 0
    let η : ℝ := 1 / 2
    let f : ℝ → ℝ → ℝ := fun _ _ ↦ 0
    let ψ : ℝ → ℝ := id
    let θ : ℝ → ℝ := fun _ ↦ 0
    let τ : ℝ → ℝ → ℝ := fun _ _ ↦ 1
    ∃ (hφ : IsPsiScale φ 0 1)
      (hα_lo : 2 < α)
      (hη : η ∈ Ioc 0 1)
      (hβ0 : 0 ≤ β)
      (hβ_lt : β < (α - 1) * deriv φ 1 * (phiShift φ 1) ^ (α - 2) / (phiShift φ η) ^ (α - 1))
      (hf_cont : ContinuousOn (fun p : ℝ × ℝ ↦ f p.1 p.2) (Icc 0 1 ×ˢ Ici 0))
      (hf_nn : ∀ s ∈ Icc (0 : ℝ) 1, ∀ y ≥ 0, 0 ≤ f s y),
      ContDiffOn ℝ (Nat.floor α + 1) φ (Icc 0 1) ∧
        (∀ x ∈ Icc 0 1, φ x ∈ Icc 0 1) ∧
        α ≤ 3 ∧
        BMetric.IsGeraghtyPsi ψ ∧ BMetric.IsGeraghtyTheta 2 θ ∧
        (∀ s : Icc (0 : ℝ) 1, ∀ u v : {w : C(Icc (0 : ℝ) 1, ℝ) // ∀ t, 0 ≤ w t},
          |f s.1 (u.1 s) - f s.1 (v.1 s)| ≤
            (1 / (2 * Real.sqrt 2)) *
              (muConst φ α β η * Real.Gamma α / (deriv φ 1 * (phiShift φ 1) ^ (α - 1))) *
              Real.sqrt (ψ (BMetric.continuousMapSqDist u.1 v.1) *
                θ (ψ (BMetric.continuousMapSqDist u.1 v.1)))) ∧
        (∃ u₀ : {w : C(Icc (0 : ℝ) 1, ℝ) // ∀ t, 0 ≤ w t},
          ∀ t : Icc (0 : ℝ) 1, 0 ≤ τ (u₀.1 t)
            ((bvpNonnegOperator hφ hα_lo hη hβ0 hβ_lt hf_cont hf_nn u₀).1 t)) ∧
        (∀ u v : {w : C(Icc (0 : ℝ) 1, ℝ) // ∀ t, 0 ≤ w t},
          (∀ t : Icc (0 : ℝ) 1, 0 ≤ τ (u.1 t) (v.1 t)) →
          ∀ t : Icc (0 : ℝ) 1,
            0 ≤ τ ((bvpNonnegOperator hφ hα_lo hη hβ0 hβ_lt hf_cont hf_nn u).1 t)
              ((bvpNonnegOperator hφ hα_lo hη hβ0 hβ_lt hf_cont hf_nn v).1 t)) ∧
        (∀ (seq : ℕ → {w : C(Icc (0 : ℝ) 1, ℝ) // ∀ t, 0 ≤ w t})
            (l : {w : C(Icc (0 : ℝ) 1, ℝ) // ∀ t, 0 ≤ w t}),
          BMetric.ConvergesTo
            (fun a b : {w : C(Icc (0 : ℝ) 1, ℝ) // ∀ t, 0 ≤ w t} ↦
              BMetric.continuousMapSqDist a.1 b.1) seq l →
          (∀ n (t : Icc (0 : ℝ) 1), 0 ≤ τ ((seq n).1 t) ((seq (n + 1)).1 t)) →
          ∀ n (t : Icc (0 : ℝ) 1), 0 ≤ τ ((seq n).1 t) (l.1 t)) ∧
        (∃ u : {w : C(Icc (0 : ℝ) 1, ℝ) // ∀ t, 0 ≤ w t},
          IsBvpSolution φ α β η (fun t ↦ f t (Function.extend Subtype.val u.1 (fun _ ↦ 0) t))
            (Function.extend Subtype.val u.1 (fun _ ↦ 0))) ∧
        (∀ u : ℝ → ℝ, IsBvpSolution φ α β η (fun t ↦ f t (u t)) u →
          (∀ t ∈ Icc (0 : ℝ) 1, u t = 0) ∧ ¬ ∃ t ∈ Icc (0 : ℝ) 1, 0 < u t) := by
  intro φ α β η f ψ θ τ
  have hφ : IsPsiScale φ 0 1 := IsPsiScale.id zero_lt_one
  have hφcd : ContDiffOn ℝ (Nat.floor α + 1) φ (Icc 0 1) := contDiff_id.contDiffOn
  have hφ_ran : ∀ x ∈ Icc 0 1, φ x ∈ Icc 0 1 := fun _ hx ↦ hx
  have hα_lo : 2 < α := by norm_num
  have hα_hi : α ≤ 3 := by norm_num
  have hη : η ∈ Ioc (0 : ℝ) 1 := ⟨by norm_num, by norm_num⟩
  have hβ0 : 0 ≤ β := le_rfl
  have hd1 : deriv φ 1 = 1 := by simp [φ]
  have hΦ1 : phiShift φ 1 = 1 := by simp [phiShift_def, φ]
  have hΦη : phiShift φ η = 1 / 2 := by simp [phiShift_def, φ, η]
  have hβ_lt : β < (α - 1) * deriv φ 1 * (phiShift φ 1) ^ (α - 2) / (phiShift φ η) ^ (α - 1) := by
    rw [hd1, hΦ1, hΦη]
    positivity
  have hf_cont : ContinuousOn (fun p : ℝ × ℝ ↦ f p.1 p.2) (Icc 0 1 ×ˢ Ici 0) :=
    continuousOn_const
  have hf_nn : ∀ s ∈ Icc (0 : ℝ) 1, ∀ y ≥ 0, 0 ≤ f s y := fun _ _ _ _ ↦ le_rfl
  have hθ : BMetric.IsGeraghtyTheta 2 θ :=
    BMetric.isGeraghtyTheta_iff.mpr ⟨fun _ _ _ _ _ ↦ le_rfl, fun _ _ ↦ ⟨le_rfl, by norm_num⟩⟩
  have hH_i : ∀ s : Icc (0 : ℝ) 1, ∀ u v : {w : C(Icc (0 : ℝ) 1, ℝ) // ∀ t, 0 ≤ w t},
      |f s.1 (u.1 s) - f s.1 (v.1 s)| ≤
        (1 / (2 * Real.sqrt 2)) *
          (muConst φ α β η * Real.Gamma α / (deriv φ 1 * (phiShift φ 1) ^ (α - 1))) *
          Real.sqrt (ψ (BMetric.continuousMapSqDist u.1 v.1) *
            θ (ψ (BMetric.continuousMapSqDist u.1 v.1))) := fun s u v ↦ by
    simp only [f, sub_self, abs_zero, ψ, id_eq, θ, mul_zero, Real.sqrt_zero, le_refl]
  have hH_ii : ∃ u₀ : {w : C(Icc (0 : ℝ) 1, ℝ) // ∀ t, 0 ≤ w t},
      ∀ t : Icc (0 : ℝ) 1, 0 ≤ τ (u₀.1 t)
        ((bvpNonnegOperator hφ hα_lo hη hβ0 hβ_lt hf_cont hf_nn u₀).1 t) :=
    ⟨⟨0, fun _ ↦ le_rfl⟩, fun _ ↦ zero_le_one⟩
  have hH_iii : ∀ u v : {w : C(Icc (0 : ℝ) 1, ℝ) // ∀ t, 0 ≤ w t},
      (∀ t : Icc (0 : ℝ) 1, 0 ≤ τ (u.1 t) (v.1 t)) →
      ∀ t : Icc (0 : ℝ) 1,
        0 ≤ τ ((bvpNonnegOperator hφ hα_lo hη hβ0 hβ_lt hf_cont hf_nn u).1 t)
          ((bvpNonnegOperator hφ hα_lo hη hβ0 hβ_lt hf_cont hf_nn v).1 t) :=
    fun _ _ _ _ ↦ zero_le_one
  have hH_iv : ∀ (seq : ℕ → {w : C(Icc (0 : ℝ) 1, ℝ) // ∀ t, 0 ≤ w t})
      (l : {w : C(Icc (0 : ℝ) 1, ℝ) // ∀ t, 0 ≤ w t}),
      BMetric.ConvergesTo
        (fun a b : {w : C(Icc (0 : ℝ) 1, ℝ) // ∀ t, 0 ≤ w t} ↦ BMetric.continuousMapSqDist a.1 b.1)
        seq l →
      (∀ n (t : Icc (0 : ℝ) 1), 0 ≤ τ ((seq n).1 t) ((seq (n + 1)).1 t)) →
      ∀ n (t : Icc (0 : ℝ) 1), 0 ≤ τ ((seq n).1 t) (l.1 t) :=
    fun _ _ _ _ _ _ ↦ zero_le_one
  have hex : ∃ u : {w : C(Icc (0 : ℝ) 1, ℝ) // ∀ t, 0 ≤ w t},
      IsBvpSolution φ α β η (fun t ↦ f t (Function.extend Subtype.val u.1 (fun _ ↦ 0) t))
        (Function.extend Subtype.val u.1 (fun _ ↦ 0)) :=
    thmm2 hφ hφcd hφ_ran hα_lo hα_hi hη hβ0 hβ_lt hf_cont hf_nn BMetric.isGeraghtyPsi_id hθ
      hH_i hH_ii hH_iii hH_iv
  refine ⟨hφ, hα_lo, hη, hβ0, hβ_lt, hf_cont, hf_nn, hφcd, hφ_ran, hα_hi,
    BMetric.isGeraghtyPsi_id, hθ, hH_i, hH_ii, hH_iii, hH_iv, hex, fun u hu ↦ ?_⟩
  have hμ : muConst φ α β η ≠ 0 := (bvp_mu_pos hφ hη hβ_lt).ne'
  have hh : ContinuousOn (fun _ : ℝ ↦ (0 : ℝ)) (Icc 0 1) := continuousOn_const
  have hint := (lem1_3_iff hφ hφcd hα_lo hα_hi hη hμ hh).mp hu
  have hzero : ∀ t ∈ Icc (0 : ℝ) 1, u t = 0 := fun t ht ↦ by
    rw [hint t ht]
    simp
  exact ⟨hzero, fun ⟨t, ht, hpos⟩ ↦ (hzero t ht ▸ hpos).false⟩

/-- Unconditional non-degenerate witness for `thmm2`: taking $\varphi = \mathrm{id}$,
$\alpha = 5 / 2$, $\beta = 1$, $\eta = 1 / 2$, $f(t, u) = 1$, $\psi = \mathrm{id}$,
$\theta(t) = 0$, and $\tau(x, y) = 1$, all hypotheses of `thmm2` hold and the resulting
nonnegative solution $u$ is strictly positive on $(0, 1)$. -/
theorem thmm2_nontrivial_witness :
    let φ : ℝ → ℝ := id
    let α : ℝ := 5 / 2
    let β : ℝ := 1
    let η : ℝ := 1 / 2
    let f : ℝ → ℝ → ℝ := fun _ _ ↦ 1
    let ψ : ℝ → ℝ := id
    let θ : ℝ → ℝ := fun _ ↦ 0
    let τ : ℝ → ℝ → ℝ := fun _ _ ↦ 1
    ∃ (hφ : IsPsiScale φ 0 1)
      (hα_lo : 2 < α)
      (hη : η ∈ Ioc 0 1)
      (hβ0 : 0 ≤ β)
      (hβ_lt : β < (α - 1) * deriv φ 1 * (phiShift φ 1) ^ (α - 2) / (phiShift φ η) ^ (α - 1))
      (hf_cont : ContinuousOn (fun p : ℝ × ℝ ↦ f p.1 p.2) (Icc 0 1 ×ˢ Ici 0))
      (hf_nn : ∀ s ∈ Icc (0 : ℝ) 1, ∀ y ≥ 0, 0 ≤ f s y),
      ContDiffOn ℝ (Nat.floor α + 1) φ (Icc 0 1) ∧
        (∀ x ∈ Icc 0 1, φ x ∈ Icc 0 1) ∧
        α ≤ 3 ∧
        BMetric.IsGeraghtyPsi ψ ∧ BMetric.IsGeraghtyTheta 2 θ ∧
        (∀ s : Icc (0 : ℝ) 1, ∀ u v : {w : C(Icc (0 : ℝ) 1, ℝ) // ∀ t, 0 ≤ w t},
          |f s.1 (u.1 s) - f s.1 (v.1 s)| ≤
            (1 / (2 * Real.sqrt 2)) *
              (muConst φ α β η * Real.Gamma α / (deriv φ 1 * (phiShift φ 1) ^ (α - 1))) *
              Real.sqrt (ψ (BMetric.continuousMapSqDist u.1 v.1) *
                θ (ψ (BMetric.continuousMapSqDist u.1 v.1)))) ∧
        (∃ u₀ : {w : C(Icc (0 : ℝ) 1, ℝ) // ∀ t, 0 ≤ w t},
          ∀ t : Icc (0 : ℝ) 1, 0 ≤ τ (u₀.1 t)
            ((bvpNonnegOperator hφ hα_lo hη hβ0 hβ_lt hf_cont hf_nn u₀).1 t)) ∧
        (∀ u v : {w : C(Icc (0 : ℝ) 1, ℝ) // ∀ t, 0 ≤ w t},
          (∀ t : Icc (0 : ℝ) 1, 0 ≤ τ (u.1 t) (v.1 t)) →
          ∀ t : Icc (0 : ℝ) 1,
            0 ≤ τ ((bvpNonnegOperator hφ hα_lo hη hβ0 hβ_lt hf_cont hf_nn u).1 t)
              ((bvpNonnegOperator hφ hα_lo hη hβ0 hβ_lt hf_cont hf_nn v).1 t)) ∧
        (∀ (seq : ℕ → {w : C(Icc (0 : ℝ) 1, ℝ) // ∀ t, 0 ≤ w t})
            (l : {w : C(Icc (0 : ℝ) 1, ℝ) // ∀ t, 0 ≤ w t}),
          BMetric.ConvergesTo
            (fun a b : {w : C(Icc (0 : ℝ) 1, ℝ) // ∀ t, 0 ≤ w t} ↦
              BMetric.continuousMapSqDist a.1 b.1) seq l →
          (∀ n (t : Icc (0 : ℝ) 1), 0 ≤ τ ((seq n).1 t) ((seq (n + 1)).1 t)) →
          ∀ n (t : Icc (0 : ℝ) 1), 0 ≤ τ ((seq n).1 t) (l.1 t)) ∧
        (∃ u : {w : C(Icc (0 : ℝ) 1, ℝ) // ∀ t, 0 ≤ w t},
          IsBvpSolution φ α β η (fun t ↦ f t (Function.extend Subtype.val u.1 (fun _ ↦ 0) t))
            (Function.extend Subtype.val u.1 (fun _ ↦ 0)) ∧
          ∀ t (ht : t ∈ Ioo (0 : ℝ) 1), 0 < u.1 ⟨t, Ioo_subset_Icc_self ht⟩) := by
  intro φ α β η f ψ θ τ
  have hφ : IsPsiScale φ 0 1 := IsPsiScale.id zero_lt_one
  have hφcd : ContDiffOn ℝ (Nat.floor α + 1) φ (Icc 0 1) := contDiff_id.contDiffOn
  have hφ_ran : ∀ x ∈ Icc 0 1, φ x ∈ Icc 0 1 := fun _ hx ↦ hx
  have hα_lo : 2 < α := by norm_num
  have hα_hi : α ≤ 3 := by norm_num
  have hη : η ∈ Ioc (0 : ℝ) 1 := ⟨by norm_num, by norm_num⟩
  have hβ0 : 0 ≤ β := by norm_num
  have hd1 : deriv φ 1 = 1 := by simp [φ]
  have hΦ1 : phiShift φ 1 = 1 := by simp [phiShift_def, φ]
  have hΦη : phiShift φ η = 1 / 2 := by simp [phiShift_def, φ, η]
  have hβ_lt : β < (α - 1) * deriv φ 1 * (phiShift φ 1) ^ (α - 2) / (phiShift φ η) ^ (α - 1) := by
    have hpow_le : (1 / 2 : ℝ) ^ (α - 1) ≤ 1 :=
      Real.rpow_le_one (by norm_num) (by norm_num) (by linarith)
    have hβ_lt_α : β < α - 1 := by norm_num [α, β]
    rw [hd1, hΦ1, hΦη, Real.one_rpow, mul_one, mul_one,
      lt_div_iff₀ (Real.rpow_pos_of_pos (by norm_num) _)]
    linarith [mul_le_of_le_one_right hβ0 hpow_le]
  have hf_cont : ContinuousOn (fun p : ℝ × ℝ ↦ f p.1 p.2) (Icc 0 1 ×ˢ Ici 0) :=
    continuousOn_const
  have hf_nn : ∀ s ∈ Icc (0 : ℝ) 1, ∀ y ≥ 0, 0 ≤ f s y := fun _ _ _ _ ↦ zero_le_one
  have hθ : BMetric.IsGeraghtyTheta 2 θ :=
    BMetric.isGeraghtyTheta_iff.mpr ⟨fun _ _ _ _ _ ↦ le_rfl, fun _ _ ↦ ⟨le_rfl, by norm_num⟩⟩
  have hH_i : ∀ s : Icc (0 : ℝ) 1, ∀ u v : {w : C(Icc (0 : ℝ) 1, ℝ) // ∀ t, 0 ≤ w t},
      |f s.1 (u.1 s) - f s.1 (v.1 s)| ≤
        (1 / (2 * Real.sqrt 2)) *
          (muConst φ α β η * Real.Gamma α / (deriv φ 1 * (phiShift φ 1) ^ (α - 1))) *
          Real.sqrt (ψ (BMetric.continuousMapSqDist u.1 v.1) *
            θ (ψ (BMetric.continuousMapSqDist u.1 v.1))) := fun s u v ↦ by
    simp only [f, sub_self, abs_zero, ψ, id_eq, θ, mul_zero, Real.sqrt_zero, le_refl]
  have hH_ii : ∃ u₀ : {w : C(Icc (0 : ℝ) 1, ℝ) // ∀ t, 0 ≤ w t},
      ∀ t : Icc (0 : ℝ) 1, 0 ≤ τ (u₀.1 t)
        ((bvpNonnegOperator hφ hα_lo hη hβ0 hβ_lt hf_cont hf_nn u₀).1 t) :=
    ⟨⟨0, fun _ ↦ le_rfl⟩, fun _ ↦ zero_le_one⟩
  have hH_iii : ∀ u v : {w : C(Icc (0 : ℝ) 1, ℝ) // ∀ t, 0 ≤ w t},
      (∀ t : Icc (0 : ℝ) 1, 0 ≤ τ (u.1 t) (v.1 t)) →
      ∀ t : Icc (0 : ℝ) 1,
        0 ≤ τ ((bvpNonnegOperator hφ hα_lo hη hβ0 hβ_lt hf_cont hf_nn u).1 t)
          ((bvpNonnegOperator hφ hα_lo hη hβ0 hβ_lt hf_cont hf_nn v).1 t) :=
    fun _ _ _ _ ↦ zero_le_one
  have hH_iv : ∀ (seq : ℕ → {w : C(Icc (0 : ℝ) 1, ℝ) // ∀ t, 0 ≤ w t})
      (l : {w : C(Icc (0 : ℝ) 1, ℝ) // ∀ t, 0 ≤ w t}),
      BMetric.ConvergesTo
        (fun a b : {w : C(Icc (0 : ℝ) 1, ℝ) // ∀ t, 0 ≤ w t} ↦ BMetric.continuousMapSqDist a.1 b.1)
        seq l →
      (∀ n (t : Icc (0 : ℝ) 1), 0 ≤ τ ((seq n).1 t) ((seq (n + 1)).1 t)) →
      ∀ n (t : Icc (0 : ℝ) 1), 0 ≤ τ ((seq n).1 t) (l.1 t) :=
    fun _ _ _ _ _ _ ↦ zero_le_one
  obtain ⟨u, hu_sol⟩ :=
    thmm2 hφ hφcd hφ_ran hα_lo hα_hi hη hβ0 hβ_lt hf_cont hf_nn BMetric.isGeraghtyPsi_id hθ
      hH_i hH_ii hH_iii hH_iv
  refine ⟨hφ, hα_lo, hη, hβ0, hβ_lt, hf_cont, hf_nn, hφcd, hφ_ran, hα_hi,
    BMetric.isGeraghtyPsi_id, hθ, hH_i, hH_ii, hH_iii, hH_iv, ⟨u, hu_sol, fun t ht ↦ ?_⟩⟩
  have hμ : muConst φ α β η ≠ 0 := (bvp_mu_pos hφ hη hβ_lt).ne'
  have hh : ContinuousOn (fun _ : ℝ ↦ (1 : ℝ)) (Icc 0 1) := continuousOn_const
  have hint := (lem1_3_iff hφ hφcd hα_lo hα_hi hη hμ hh).mp hu_sol
  have ht_cc : t ∈ Icc (0 : ℝ) 1 := Ioo_subset_Icc_self ht
  have hext : Function.extend Subtype.val u.1 (fun _ ↦ 0) t = u.1 ⟨t, ht_cc⟩ :=
    Subtype.val_injective.extend_apply u.1 (fun _ ↦ 0) ⟨t, ht_cc⟩
  rw [← hext, hint t ht_cc]
  have hG_cont : ContinuousOn (fun s ↦ greensFun φ α β η t s * deriv φ s * 1) (Icc 0 1) :=
    (((lem1_4_continuousOn hφ hα_lo hη (β := β)).comp
      (continuousOn_const.prodMk continuousOn_id) fun s hs ↦ ⟨ht_cc, hs⟩).mul
      hφ.continuousOn_deriv).mul continuousOn_const
  refine intervalIntegral.integral_pos zero_lt_one hG_cont (fun s hs ↦ ?_) ⟨t, ht_cc, ?_⟩
  · have hs_cc : s ∈ Icc (0 : ℝ) 1 := Ioc_subset_Icc_self hs
    exact mul_nonneg
      (mul_nonneg (lem1_4_nonneg hφ hα_lo hη hβ0 hβ_lt ht_cc hs_cc) (hφ.deriv_pos s hs_cc).le)
      zero_le_one
  · exact mul_pos (mul_pos (lem1_4_pos hφ hα_lo hη hβ0 hβ_lt ht ht) (hφ.deriv_pos t ht_cc))
      zero_lt_one

end MainResults

end Papers.arxiv_2106_00045
