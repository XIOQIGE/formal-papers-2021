module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Kai Diethelm, Hoang The Tuan, "Upper and
   lower estimates for the separation of solutions to fractional differential equations",
   arXiv:2110.13147, https://arxiv.org/abs/2110.13147, DOI:
   https://doi.org/10.1007/s13540-021-00007-x. Original paper copyright (c) 2021 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import PaperLib.Analysis.SpecialFunctions.MittagLeffler
public import Papers.arxiv_2110_13147.Defs
public import Papers.arxiv_2110_13147.Fundamental

import PaperLib.Analysis.SpecialFunctions.MittagLefflerAsymptotics
import Papers.arxiv_2110_13147.LinearVariation
import Papers.arxiv_2110_13147.MittagLefflerAsymptotics

/-!
# Separation Estimates and Asymptotic Stability for Scalar Caputo FDEs

Formalizes Sections 3 and 4 of Diethelm and Tuan (`arXiv:2110.13147`):

- Classical Lipschitz separation bounds (`thm_lower`, `thm_upper`) and the constant-coefficient
  linear comparison (`isCaputoIVPSol_constCoeff`, `constCoeff_diff_eq`,
  `constCoeff_sharp_zero`, `constCoeff_pos_gap`, `constCoeff_neg_gap`) quantifying the sharpness
  and asymptotic divergence gaps of the classical bounds.
- New linear lower and upper separation bounds (`thm_convergence_rate`, `thm_divergence_rate`)
  using running coefficient extrema $a_*(t)$ and $a^*(t)$, plus linear asymptotic stability
  (`cor_stability_lin`).
- Nonlinear homogeneous bounds (`thm_nonlin0_pos`, `thm_nonlin0_neg`, `thm_nonlin0`), three-regime
  separation bounds (`cor_nonlin0_bounds`), nonlinear asymptotic stability (`cor_stability_nonlin`),
  and general nonlinear separation bounds via solution shifting (`thm_nonlin_general`).

## Main declarations

- `Papers.arxiv_2110_13147.thm_lower`, `Papers.arxiv_2110_13147.thm_upper`: classical lower
  and upper trajectory separation bounds in terms of $L^*(t)$.
- `Papers.arxiv_2110_13147.thm_convergence_rate`,
  `Papers.arxiv_2110_13147.thm_divergence_rate`,
  `Papers.arxiv_2110_13147.cor_stability_lin`: linear bounds and asymptotic stability.
- `Papers.arxiv_2110_13147.thm_nonlin0`, `Papers.arxiv_2110_13147.cor_nonlin0_bounds`,
  `Papers.arxiv_2110_13147.cor_stability_nonlin`,
  `Papers.arxiv_2110_13147.thm_nonlin_general`: nonlinear separation bounds and stability.

## Source correspondence

- `arXiv:2110.13147` (`Diethelm-Tuan-arxiv.tex`): Theorem 3.1,
  Theorem 3.2, Section 3 items 1–5 constant-coefficient comparison,
  Theorem 4.1, Theorem 4.2,
  Corollary 4.1, Theorem 4.3,
  unlabelled Corollary after Theorem 4.3 (the third item `x₁₀ < x₂₀ < 0` at
  `Diethelm-Tuan-arxiv.tex:681` carries a duplicate `\item[(ii)]` label in the source TeX),
  unlabelled stability Corollary (`Diethelm-Tuan-arxiv.tex:696`), and Theorem 4.4.

## Formalization Notes

- None in Sections 3–4 (beyond the duplicate `\item[(ii)]` item bullet numbering at
  `Diethelm-Tuan-arxiv.tex:681`, noted above).
-/

public section

namespace Papers.arxiv_2110_13147

open Filter MeasureTheory Set
open scoped Topology

/-! ### Helper Lemmas for Caputo Differences and Linear Right-Hand Sides -/

private lemma volterra_diff_linear_shift {α : ℝ} {J : Set ℝ} {f : ℝ → ℝ → ℝ}
    {x₁₀ x₂₀ : ℝ} {x₁ x₂ : ℝ → ℝ} (hα0 : 0 < α) (hα1 : α ≤ 1) (hJ : IsSolInterval J)
    (hf : ContinuousOn (Function.uncurry f) (J ×ˢ univ))
    (hx₁ : IsCaputoIVPSol α J f x₁₀ x₁) (hx₂ : IsCaputoIVPSol α J f x₂₀ x₂)
    {t : ℝ} (ht : t ∈ J) (c : ℝ) :
    let u : ℝ → ℝ := fun s ↦ x₂ s - x₁ s
    let g : ℝ → ℝ := fun s ↦ (f s (x₂ s) - f s (x₁ s)) - c * u s
    ContinuousOn u (Icc 0 t) ∧ ContinuousOn g (Icc 0 t) ∧
      ∀ s ∈ Icc 0 t, u s = (x₂₀ - x₁₀) + c * riemannLiouvilleIntegral α 0 u s +
        riemannLiouvilleIntegral α 0 g s := by
  intro u g
  have hsub : Icc 0 t ⊆ J := hJ.Icc_subset_of_mem ht
  have hu_cont : ContinuousOn u (Icc 0 t) := (hx₂.continuousOn.sub hx₁.continuousOn).mono hsub
  have hf2_cont : ContinuousOn (fun s ↦ f s (x₂ s)) (Icc 0 t) :=
    (hf.comp (continuousOn_id.prodMk hx₂.continuousOn) fun s hs ↦ ⟨hs, mem_univ _⟩).mono hsub
  have hf1_cont : ContinuousOn (fun s ↦ f s (x₁ s)) (Icc 0 t) :=
    (hf.comp (continuousOn_id.prodMk hx₁.continuousOn) fun s hs ↦ ⟨hs, mem_univ _⟩).mono hsub
  have hg_cont : ContinuousOn g (Icc 0 t) :=
    (hf2_cont.sub hf1_cont).sub (continuousOn_const.mul hu_cont)
  have hv₁ := (isCaputoIVPSol_iff_volterra hα0 hα1 hJ hf).mp hx₁
  have hv₂ := (isCaputoIVPSol_iff_volterra hα0 hα1 hJ hf).mp hx₂
  refine ⟨hu_cont, hg_cont, fun s hs ↦ ?_⟩
  have hsub_s : Icc 0 s ⊆ Icc 0 t := Icc_subset_Icc_right hs.2
  have hu_s : ContinuousOn u (Icc 0 s) := hu_cont.mono hsub_s
  have hg_s : ContinuousOn g (Icc 0 s) := hg_cont.mono hsub_s
  have hf2_s : ContinuousOn (fun r ↦ f r (x₂ r)) (Icc 0 s) := hf2_cont.mono hsub_s
  have hf1_s : ContinuousOn (fun r ↦ f r (x₁ r)) (Icc 0 s) := hf1_cont.mono hsub_s
  have hadd := riemannLiouvilleIntegral_add
    ((hu_s.const_smul c).riemannLiouvilleIntegrable hα0) (hg_s.riemannLiouvilleIntegrable hα0)
  have hsmul := riemannLiouvilleIntegral_const_smul α 0 c u s
  have hrl_sub := riemannLiouvilleIntegral_sub (hf2_s.riemannLiouvilleIntegrable hα0)
    (hf1_s.riemannLiouvilleIntegrable hα0)
  have hcongr : riemannLiouvilleIntegral α 0 (c • u + g) s =
      riemannLiouvilleIntegral α 0 (fun r ↦ f r (x₂ r) - f r (x₁ r)) s :=
    riemannLiouvilleIntegral_congr fun r _ ↦ by
      simp [g, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
  have hsum : riemannLiouvilleIntegral α 0 (fun r ↦ f r (x₂ r)) s -
      riemannLiouvilleIntegral α 0 (fun r ↦ f r (x₁ r)) s =
      c * riemannLiouvilleIntegral α 0 u s + riemannLiouvilleIntegral α 0 g s := by
    have hrl_sub' : riemannLiouvilleIntegral α 0 (fun r ↦ f r (x₂ r) - f r (x₁ r)) s =
        riemannLiouvilleIntegral α 0 (fun r ↦ f r (x₂ r)) s -
          riemannLiouvilleIntegral α 0 (fun r ↦ f r (x₁ r)) s := hrl_sub
    simp only [smul_eq_mul] at hsmul
    rw [← hrl_sub', ← hcongr, hadd, hsmul]
  dsimp only [u]
  rw [hv₂.2 s (hsub hs), hv₁.2 s (hsub hs)]
  change x₂₀ + riemannLiouvilleIntegral α 0 (fun r ↦ f r (x₂ r)) s -
      (x₁₀ + riemannLiouvilleIntegral α 0 (fun r ↦ f r (x₁ r)) s) =
    x₂₀ - x₁₀ + c * riemannLiouvilleIntegral α 0 u s + riemannLiouvilleIntegral α 0 g s
  linarith [hsum]

private lemma volterra_linear_shift_self {α : ℝ} {J : Set ℝ} {f : ℝ → ℝ → ℝ}
    {x₀ : ℝ} {x : ℝ → ℝ} (hα0 : 0 < α) (hα1 : α ≤ 1) (hJ : IsSolInterval J)
    (hf : ContinuousOn (Function.uncurry f) (J ×ˢ univ))
    (hx : IsCaputoIVPSol α J f x₀ x) {t : ℝ} (ht : t ∈ J) (c : ℝ) :
    let g : ℝ → ℝ := fun s ↦ f s (x s) - c * x s
    ContinuousOn x (Icc 0 t) ∧ ContinuousOn g (Icc 0 t) ∧
      ∀ s ∈ Icc 0 t, x s = x₀ + c * riemannLiouvilleIntegral α 0 x s +
        riemannLiouvilleIntegral α 0 g s := by
  intro g
  have hsub : Icc 0 t ⊆ J := hJ.Icc_subset_of_mem ht
  have hx_cont : ContinuousOn x (Icc 0 t) := hx.continuousOn.mono hsub
  have hf_cont : ContinuousOn (fun s ↦ f s (x s)) (Icc 0 t) :=
    (hf.comp (continuousOn_id.prodMk hx.continuousOn) fun s hs ↦ ⟨hs, mem_univ _⟩).mono hsub
  have hg_cont : ContinuousOn g (Icc 0 t) := hf_cont.sub (continuousOn_const.mul hx_cont)
  have hv := (isCaputoIVPSol_iff_volterra hα0 hα1 hJ hf).mp hx
  refine ⟨hx_cont, hg_cont, fun s hs ↦ ?_⟩
  have hsub_s : Icc 0 s ⊆ Icc 0 t := Icc_subset_Icc_right hs.2
  have hx_s : ContinuousOn x (Icc 0 s) := hx_cont.mono hsub_s
  have hg_s : ContinuousOn g (Icc 0 s) := hg_cont.mono hsub_s
  have hadd := riemannLiouvilleIntegral_add
    ((hx_s.const_smul c).riemannLiouvilleIntegrable hα0) (hg_s.riemannLiouvilleIntegrable hα0)
  have hsmul := riemannLiouvilleIntegral_const_smul α 0 c x s
  have hcongr : riemannLiouvilleIntegral α 0 (c • x + g) s =
      riemannLiouvilleIntegral α 0 (fun r ↦ f r (x r)) s :=
    riemannLiouvilleIntegral_congr fun r _ ↦ by
      simp [g, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
  rw [hv.2 s (hsub hs), ← hcongr, hadd]
  simp only [smul_eq_mul] at hsmul
  rw [hsmul]
  ring

private lemma continuousOn_linear_rhs {J : Set ℝ} {a : ℝ → ℝ} (ha : ContinuousOn a J) :
    ContinuousOn (Function.uncurry fun s y : ℝ ↦ a s * y) (J ×ˢ univ) := by
  have hfst : ContinuousOn (fun p : ℝ × ℝ ↦ a p.1) (J ×ˢ univ) :=
    ha.comp continuousOn_fst fun _ h ↦ h.1
  exact hfst.mul continuousOn_snd

private lemma lip_linear_rhs {J : Set ℝ} (a : ℝ → ℝ) :
    ∀ t ∈ J, ∀ u v : ℝ, |a t * u - a t * v| ≤ |a t| * |u - v| := fun t _ u v ↦ by
  rw [← mul_sub, abs_mul]

private lemma isCaputoIVPSol_zero_of_zero {α : ℝ} {J : Set ℝ} {f : ℝ → ℝ → ℝ}
    (hα0 : 0 < α) (hα1 : α ≤ 1) (hJ : IsSolInterval J)
    (hf : ContinuousOn (Function.uncurry f) (J ×ˢ univ))
    (hf0 : ∀ t ∈ J, f t 0 = 0) :
    IsCaputoIVPSol α J f 0 (fun _ ↦ 0) := by
  refine (isCaputoIVPSol_iff_volterra hα0 hα1 hJ hf).mpr ⟨continuousOn_const, fun t ht ↦ ?_⟩
  have hcongr : riemannLiouvilleIntegral α 0 (fun s ↦ f s 0) t =
      riemannLiouvilleIntegral α 0 0 t :=
    riemannLiouvilleIntegral_congr fun s hs ↦ hf0 s (hJ.Ioo_subset_of_mem ht hs)
  rw [hcongr, riemannLiouvilleIntegral_zero, add_zero]

/-! ### Classical Lipschitz Separation Bounds (Section 3) -/

private lemma thm_lower_of_lt {α : ℝ} {J : Set ℝ} {f : ℝ → ℝ → ℝ} {L : ℝ → ℝ}
    {x₁₀ x₂₀ : ℝ} {x₁ x₂ : ℝ → ℝ} (hα0 : 0 < α) (hα1 : α ≤ 1) (hJ : IsSolInterval J)
    (hf : ContinuousOn (Function.uncurry f) (J ×ˢ univ))
    (hL_cont : ContinuousOn L J)
    (hLip : ∀ t ∈ J, ∀ u v : ℝ, |f t u - f t v| ≤ L t * |u - v|)
    (hx₁ : IsCaputoIVPSol α J f x₁₀ x₁) (hx₂ : IsCaputoIVPSol α J f x₂₀ x₂)
    (hlt : x₁₀ < x₂₀) :
    ∀ t ∈ J, |x₁₀ - x₂₀| * Real.mittagLefflerOne α (-lStar L t * t ^ α) ≤ |x₁ t - x₂ t| := by
  intro t ht
  have hlt_t := caputoIVPSol_lt_of_lt hα0 hα1 hJ hf hL_cont hLip hx₁ hx₂ hlt
  have ht0 : 0 ≤ t := hJ.nonneg_of_mem ht
  have hsub : Icc 0 t ⊆ J := hJ.Icc_subset_of_mem ht
  obtain ⟨hu_cont, hg_cont, heq⟩ :=
    volterra_diff_linear_shift hα0 hα1 hJ hf hx₁ hx₂ ht (-lStar L t)
  have hg_nn : ∀ s ∈ Icc 0 t, 0 ≤ (f s (x₂ s) - f s (x₁ s)) - (-lStar L t) * (x₂ s - x₁ s) := by
    intro s hs
    have hpos_s : 0 < x₂ s - x₁ s := sub_pos.mpr (hlt_t s (hsub hs))
    have hLip_s : |f s (x₂ s) - f s (x₁ s)| ≤ lStar L t * (x₂ s - x₁ s) := by
      have h1 := hLip s (hsub hs) (x₂ s) (x₁ s)
      rw [abs_of_pos hpos_s] at h1
      have h2 := le_lStar ht0 (hL_cont.mono hsub) hs
      exact h1.trans (mul_le_mul_of_nonneg_right h2 hpos_s.le)
    linarith [(abs_le.mp hLip_s).1]
  have hge := volterra_linear_ge_homogeneous hα0 hα1 ht0 hu_cont hg_cont heq hg_nn t ⟨ht0, le_rfl⟩
  rw [abs_sub_comm x₁₀ x₂₀, abs_sub_comm (x₁ t) (x₂ t),
    abs_of_pos (sub_pos.mpr hlt), abs_of_pos (sub_pos.mpr (hlt_t t ht))]
  exact hge

/-- Classical Lipschitz lower separation bound: for any two solutions $x_1, x_2$ of
${}^C D_{0+}^\alpha x = f(t, x)$ on $J$ under continuity and Lipschitz bound $L$,
$$|x_1(t) - x_2(t)| \ge |x_{10} - x_{20}| E_\alpha(-L^*(t) t^\alpha)$$
for all $t \in J$. -/
theorem thm_lower {α : ℝ} {J : Set ℝ} {f : ℝ → ℝ → ℝ} {L : ℝ → ℝ} {x₁₀ x₂₀ : ℝ}
    {x₁ x₂ : ℝ → ℝ} (hα0 : 0 < α) (hα1 : α ≤ 1) (hJ : IsSolInterval J)
    (hf : ContinuousOn (Function.uncurry f) (J ×ˢ univ))
    (hL_cont : ContinuousOn L J)
    (hLip : ∀ t ∈ J, ∀ u v : ℝ, |f t u - f t v| ≤ L t * |u - v|)
    (hx₁ : IsCaputoIVPSol α J f x₁₀ x₁) (hx₂ : IsCaputoIVPSol α J f x₂₀ x₂) :
    ∀ t ∈ J, |x₁₀ - x₂₀| * Real.mittagLefflerOne α (-lStar L t * t ^ α) ≤ |x₁ t - x₂ t| := by
  rcases lt_trichotomy x₁₀ x₂₀ with hlt | rfl | hgt
  · exact thm_lower_of_lt hα0 hα1 hJ hf hL_cont hLip hx₁ hx₂ hlt
  · intro t ht
    have heq := caputoIVPSol_unique hα0 hα1 hJ hf hL_cont hLip hx₁ hx₂ ht
    simp [heq]
  · intro t ht
    rw [abs_sub_comm x₁₀ x₂₀, abs_sub_comm (x₁ t) (x₂ t)]
    exact thm_lower_of_lt hα0 hα1 hJ hf hL_cont hLip hx₂ hx₁ hgt t ht

private lemma thm_upper_of_lt {α : ℝ} {J : Set ℝ} {f : ℝ → ℝ → ℝ} {L : ℝ → ℝ}
    {x₁₀ x₂₀ : ℝ} {x₁ x₂ : ℝ → ℝ} (hα0 : 0 < α) (hα1 : α ≤ 1) (hJ : IsSolInterval J)
    (hf : ContinuousOn (Function.uncurry f) (J ×ˢ univ))
    (hL_cont : ContinuousOn L J)
    (hLip : ∀ t ∈ J, ∀ u v : ℝ, |f t u - f t v| ≤ L t * |u - v|)
    (hx₁ : IsCaputoIVPSol α J f x₁₀ x₁) (hx₂ : IsCaputoIVPSol α J f x₂₀ x₂)
    (hlt : x₁₀ < x₂₀) :
    ∀ t ∈ J, |x₁ t - x₂ t| ≤ |x₁₀ - x₂₀| * Real.mittagLefflerOne α (lStar L t * t ^ α) := by
  intro t ht
  have hlt_t := caputoIVPSol_lt_of_lt hα0 hα1 hJ hf hL_cont hLip hx₁ hx₂ hlt
  have ht0 : 0 ≤ t := hJ.nonneg_of_mem ht
  have hsub : Icc 0 t ⊆ J := hJ.Icc_subset_of_mem ht
  obtain ⟨hu_cont, hg_cont, heq⟩ :=
    volterra_diff_linear_shift hα0 hα1 hJ hf hx₁ hx₂ ht (lStar L t)
  have hg_np : ∀ s ∈ Icc 0 t, (f s (x₂ s) - f s (x₁ s)) - lStar L t * (x₂ s - x₁ s) ≤ 0 := by
    intro s hs
    have hpos_s : 0 < x₂ s - x₁ s := sub_pos.mpr (hlt_t s (hsub hs))
    have hLip_s : |f s (x₂ s) - f s (x₁ s)| ≤ lStar L t * (x₂ s - x₁ s) := by
      have h1 := hLip s (hsub hs) (x₂ s) (x₁ s)
      rw [abs_of_pos hpos_s] at h1
      have h2 := le_lStar ht0 (hL_cont.mono hsub) hs
      exact h1.trans (mul_le_mul_of_nonneg_right h2 hpos_s.le)
    linarith [(abs_le.mp hLip_s).2]
  have hle := volterra_linear_le_homogeneous hα0 hα1 ht0 hu_cont hg_cont heq hg_np t ⟨ht0, le_rfl⟩
  rw [abs_sub_comm x₁₀ x₂₀, abs_sub_comm (x₁ t) (x₂ t),
    abs_of_pos (sub_pos.mpr hlt), abs_of_pos (sub_pos.mpr (hlt_t t ht))]
  exact hle

/-- Classical Lipschitz upper separation bound: for any two solutions $x_1, x_2$ of
${}^C D_{0+}^\alpha x = f(t, x)$ on $J$ under continuity and Lipschitz bound $L$,
$$|x_1(t) - x_2(t)| \le |x_{10} - x_{20}| E_\alpha(L^*(t) t^\alpha)$$
for all $t \in J$. -/
theorem thm_upper {α : ℝ} {J : Set ℝ} {f : ℝ → ℝ → ℝ} {L : ℝ → ℝ} {x₁₀ x₂₀ : ℝ}
    {x₁ x₂ : ℝ → ℝ} (hα0 : 0 < α) (hα1 : α ≤ 1) (hJ : IsSolInterval J)
    (hf : ContinuousOn (Function.uncurry f) (J ×ˢ univ))
    (hL_cont : ContinuousOn L J)
    (hLip : ∀ t ∈ J, ∀ u v : ℝ, |f t u - f t v| ≤ L t * |u - v|)
    (hx₁ : IsCaputoIVPSol α J f x₁₀ x₁) (hx₂ : IsCaputoIVPSol α J f x₂₀ x₂) :
    ∀ t ∈ J, |x₁ t - x₂ t| ≤ |x₁₀ - x₂₀| * Real.mittagLefflerOne α (lStar L t * t ^ α) := by
  rcases lt_trichotomy x₁₀ x₂₀ with hlt | rfl | hgt
  · exact thm_upper_of_lt hα0 hα1 hJ hf hL_cont hLip hx₁ hx₂ hlt
  · intro t ht
    have heq := caputoIVPSol_unique hα0 hα1 hJ hf hL_cont hLip hx₁ hx₂ ht
    simp [heq]
  · intro t ht
    rw [abs_sub_comm x₁₀ x₂₀, abs_sub_comm (x₁ t) (x₂ t)]
    exact thm_upper_of_lt hα0 hα1 hJ hf hL_cont hLip hx₂ hx₁ hgt t ht

/-! ### Constant-Coefficient Linear Comparison (Section 3) -/

/-- Exact solution formula for the constant-coefficient linear Caputo IVP
${}^C D_{0+}^\alpha x(t) = \lambda x(t)$, $x(0) = x_0$ on $[0, \infty)$:
$x(t) = x_0 E_\alpha(\lambda t^\alpha)$. -/
theorem isCaputoIVPSol_constCoeff {α : ℝ} (hα0 : 0 < α) (hα1 : α ≤ 1) (lam x₀ : ℝ) :
    IsCaputoIVPSol α (Ici 0) (fun _ y ↦ lam * y) x₀
      (fun t ↦ x₀ * Real.mittagLefflerOne α (lam * t ^ α)) := by
  have hf : ContinuousOn (Function.uncurry fun _ y : ℝ ↦ lam * y) (Ici 0 ×ˢ univ) :=
    continuousOn_linear_rhs continuousOn_const
  refine (isCaputoIVPSol_iff_volterra hα0 hα1 isSolInterval_Ici hf).mpr ⟨?_, fun t ht ↦ ?_⟩
  · exact (continuous_const.mul ((Real.contDiff_mittagLefflerOne hα0).continuous.comp
      (continuous_const.mul (Real.continuous_rpow_const hα0.le)))).continuousOn
  · rcases (mem_Ici.mp ht).eq_or_lt with rfl | ht_pos
    · rw [Real.zero_rpow hα0.ne', mul_zero, Real.mittagLefflerOne_zero, mul_one,
        riemannLiouvilleIntegral_same, add_zero]
    · have hpull : riemannLiouvilleIntegral α 0
          (fun s ↦ lam * (x₀ * Real.mittagLefflerOne α (lam * s ^ α))) t =
          (lam * x₀) * riemannLiouvilleIntegral α 0
            (fun s ↦ Real.mittagLefflerOne α (lam * s ^ α)) t := by
        have h1 : (fun s : ℝ ↦ lam * (x₀ * Real.mittagLefflerOne α (lam * s ^ α))) =
            (lam * x₀) • fun s : ℝ ↦ Real.mittagLefflerOne α (lam * s ^ α) := by
          ext s; simp [Pi.smul_apply, smul_eq_mul, mul_assoc]
        rw [h1, riemannLiouvilleIntegral_const_smul, smul_eq_mul]
      have hcongr : riemannLiouvilleIntegral α 0
          (fun s ↦ Real.mittagLefflerOne α (lam * s ^ α)) t =
          riemannLiouvilleIntegral α 0
            (fun s ↦ s ^ ((1 : ℝ) - 1) * Real.mittagLeffler α 1 (lam * s ^ α)) t :=
        riemannLiouvilleIntegral_congr fun s _ ↦ by
          simp [Real.mittagLefflerOne_def, sub_self, Real.rpow_zero]
      have heval := riemannLiouvilleIntegral_rpow_mul_mittagLeffler hα0 hα0 one_pos lam ht_pos
      have hrec := Real.mul_mittagLeffler_add_left hα0 1 (lam * t ^ α)
      simp only [Real.Gamma_one, inv_one] at hrec
      rw [hpull, hcongr, heval, show α + 1 - 1 = α by ring, Real.mittagLefflerOne_def]
      calc x₀ * Real.mittagLeffler α 1 (lam * t ^ α)
          = x₀ + x₀ * (Real.mittagLeffler α 1 (lam * t ^ α) - 1) := by ring
        _ = x₀ + (lam * x₀) * (t ^ α * Real.mittagLeffler α (α + 1) (lam * t ^ α)) := by
            rw [← hrec]; ring

/-- For constant Lipschitz bound $L(t) = |\lambda|$, the running maximum satisfies
$L^*(t) = |\lambda|$ for all $t \ge 0$. -/
theorem lStar_abs_const (lam : ℝ) {t : ℝ} (ht : 0 ≤ t) :
    lStar (fun _ ↦ |lam|) t = |lam| :=
  le_antisymm (lStar_le ht fun _ _ ↦ le_rfl)
    (le_lStar ht continuousOn_const ⟨le_rfl, ht⟩)

/-- Exact separation identity for the constant-coefficient equation
${}^C D_{0+}^\alpha x(t) = \lambda x(t)$ on $[0, \infty)$. -/
theorem constCoeff_diff_eq {α : ℝ} (hα0 : 0 < α) (hα1 : α ≤ 1) (lam x₁₀ x₂₀ : ℝ)
    {x₁ x₂ : ℝ → ℝ}
    (hx₁ : IsCaputoIVPSol α (Ici 0) (fun _ y ↦ lam * y) x₁₀ x₁)
    (hx₂ : IsCaputoIVPSol α (Ici 0) (fun _ y ↦ lam * y) x₂₀ x₂) :
    ∀ t ∈ Ici 0, |x₁ t - x₂ t| = |x₁₀ - x₂₀| * Real.mittagLefflerOne α (lam * t ^ α) := by
  intro t ht
  have hf : ContinuousOn (Function.uncurry fun _ y : ℝ ↦ lam * y) (Ici 0 ×ˢ univ) :=
    continuousOn_linear_rhs continuousOn_const
  have heq₁ := caputoIVPSol_unique hα0 hα1 isSolInterval_Ici hf continuousOn_const
    (lip_linear_rhs (fun _ ↦ lam)) hx₁ (isCaputoIVPSol_constCoeff hα0 hα1 lam x₁₀) ht
  have heq₂ := caputoIVPSol_unique hα0 hα1 isSolInterval_Ici hf continuousOn_const
    (lip_linear_rhs (fun _ ↦ lam)) hx₂ (isCaputoIVPSol_constCoeff hα0 hα1 lam x₂₀) ht
  rw [heq₁, heq₂, ← sub_mul, abs_mul,
    abs_of_pos (mittagLefflerOne_pos_of_le_one hα0 hα1 _)]

/-- When $\lambda = 0$, the exact separation and both classical bounds equal $|x_{10} - x_{20}|$. -/
theorem constCoeff_sharp_zero {α : ℝ} (hα0 : 0 < α) (hα1 : α ≤ 1) (x₁₀ x₂₀ : ℝ)
    {x₁ x₂ : ℝ → ℝ}
    (hx₁ : IsCaputoIVPSol α (Ici 0) (fun _ y ↦ (0 : ℝ) * y) x₁₀ x₁)
    (hx₂ : IsCaputoIVPSol α (Ici 0) (fun _ y ↦ (0 : ℝ) * y) x₂₀ x₂) :
    ∀ t ∈ Ici 0,
      |x₁ t - x₂ t| = |x₁₀ - x₂₀| ∧
      |x₁₀ - x₂₀| * Real.mittagLefflerOne α (-lStar (fun _ ↦ |(0 : ℝ)|) t * t ^ α) =
        |x₁₀ - x₂₀| ∧
      |x₁₀ - x₂₀| * Real.mittagLefflerOne α (lStar (fun _ ↦ |(0 : ℝ)|) t * t ^ α) =
        |x₁₀ - x₂₀| := by
  intro t ht
  have hdiff := constCoeff_diff_eq hα0 hα1 0 x₁₀ x₂₀ hx₁ hx₂ t ht
  have hl : lStar (fun _ ↦ |(0 : ℝ)|) t = 0 := by
    rw [lStar_abs_const 0 (mem_Ici.mp ht), abs_zero]
  rw [zero_mul, Real.mittagLefflerOne_zero, mul_one] at hdiff
  rw [hl, neg_zero, zero_mul, Real.mittagLefflerOne_zero, mul_one]
  exact ⟨hdiff, rfl, rfl⟩

/-- When $\lambda > 0$ and $x_{10} \neq x_{20}$, the classical upper bound matches the exact
difference, while the classical lower bound underestimates it by a gap diverging to $+\infty$. -/
theorem constCoeff_pos_gap {α : ℝ} (hα0 : 0 < α) (hα1 : α ≤ 1) {lam x₁₀ x₂₀ : ℝ}
    (hlam : 0 < lam) (hne : x₁₀ ≠ x₂₀) {x₁ x₂ : ℝ → ℝ}
    (hx₁ : IsCaputoIVPSol α (Ici 0) (fun _ y ↦ lam * y) x₁₀ x₁)
    (hx₂ : IsCaputoIVPSol α (Ici 0) (fun _ y ↦ lam * y) x₂₀ x₂) :
    (∀ t ∈ Ici 0,
      |x₁ t - x₂ t| =
        |x₁₀ - x₂₀| * Real.mittagLefflerOne α (lStar (fun _ ↦ |lam|) t * t ^ α)) ∧
    Tendsto (fun t : ℝ ↦
      |x₁ t - x₂ t| -
        |x₁₀ - x₂₀| * Real.mittagLefflerOne α (-lStar (fun _ ↦ |lam|) t * t ^ α))
      atTop atTop := by
  refine ⟨fun t ht ↦ ?_, ?_⟩
  · rw [constCoeff_diff_eq hα0 hα1 lam x₁₀ x₂₀ hx₁ hx₂ t ht,
      lStar_abs_const lam (mem_Ici.mp ht), abs_of_pos hlam]
  · have hdiff_pos : 0 < |x₁₀ - x₂₀| := abs_sub_pos.mpr hne
    have hpos : Tendsto (fun t : ℝ ↦ |x₁₀ - x₂₀| * Real.mittagLefflerOne α (lam * t ^ α))
        atTop atTop :=
      (tendsto_mittagLefflerOne_pos_atTop hα0 hα1 hlam).const_mul_atTop hdiff_pos
    have hneg : Tendsto (fun t : ℝ ↦ |x₁₀ - x₂₀| * Real.mittagLefflerOne α ((-lam) * t ^ α))
        atTop (𝓝 0) := by
      simpa [mul_zero] using
        (tendsto_mittagLefflerOne_neg_atTop_zero hα0 hα1 (neg_lt_zero.mpr hlam)).const_mul
          |x₁₀ - x₂₀|
    have hev : (fun t : ℝ ↦ |x₁₀ - x₂₀| * Real.mittagLefflerOne α (lam * t ^ α) -
        |x₁₀ - x₂₀| * Real.mittagLefflerOne α ((-lam) * t ^ α)) =ᶠ[atTop]
        fun t : ℝ ↦ |x₁ t - x₂ t| -
          |x₁₀ - x₂₀| * Real.mittagLefflerOne α (-lStar (fun _ ↦ |lam|) t * t ^ α) := by
      filter_upwards [eventually_ge_atTop (0 : ℝ)] with t ht
      rw [constCoeff_diff_eq hα0 hα1 lam x₁₀ x₂₀ hx₁ hx₂ t ht,
        lStar_abs_const lam ht, abs_of_pos hlam, neg_mul]
    exact ((hpos.atTop_add hneg.neg).congr fun t ↦ (sub_eq_add_neg _ _).symm).congr' hev

/-- When $\lambda < 0$ and $x_{10} \neq x_{20}$, the classical lower bound matches the exact
difference, while the classical upper bound overestimates it by a gap diverging to $+\infty$. -/
theorem constCoeff_neg_gap {α : ℝ} (hα0 : 0 < α) (hα1 : α ≤ 1) {lam x₁₀ x₂₀ : ℝ}
    (hlam : lam < 0) (hne : x₁₀ ≠ x₂₀) {x₁ x₂ : ℝ → ℝ}
    (hx₁ : IsCaputoIVPSol α (Ici 0) (fun _ y ↦ lam * y) x₁₀ x₁)
    (hx₂ : IsCaputoIVPSol α (Ici 0) (fun _ y ↦ lam * y) x₂₀ x₂) :
    (∀ t ∈ Ici 0,
      |x₁ t - x₂ t| =
        |x₁₀ - x₂₀| * Real.mittagLefflerOne α (-lStar (fun _ ↦ |lam|) t * t ^ α)) ∧
    Tendsto (fun t : ℝ ↦
      |x₁₀ - x₂₀| * Real.mittagLefflerOne α (lStar (fun _ ↦ |lam|) t * t ^ α) -
        |x₁ t - x₂ t|)
      atTop atTop := by
  refine ⟨fun t ht ↦ ?_, ?_⟩
  · rw [constCoeff_diff_eq hα0 hα1 lam x₁₀ x₂₀ hx₁ hx₂ t ht,
      lStar_abs_const lam (mem_Ici.mp ht), abs_of_neg hlam, neg_neg]
  · have hdiff_pos : 0 < |x₁₀ - x₂₀| := abs_sub_pos.mpr hne
    have hpos : Tendsto (fun t : ℝ ↦ |x₁₀ - x₂₀| * Real.mittagLefflerOne α ((-lam) * t ^ α))
        atTop atTop :=
      (tendsto_mittagLefflerOne_pos_atTop hα0 hα1 (neg_pos.mpr hlam)).const_mul_atTop hdiff_pos
    have hneg : Tendsto (fun t : ℝ ↦ |x₁₀ - x₂₀| * Real.mittagLefflerOne α (lam * t ^ α))
        atTop (𝓝 0) := by
      simpa [mul_zero] using
        (tendsto_mittagLefflerOne_neg_atTop_zero hα0 hα1 hlam).const_mul |x₁₀ - x₂₀|
    have hev : (fun t : ℝ ↦ |x₁₀ - x₂₀| * Real.mittagLefflerOne α ((-lam) * t ^ α) -
        |x₁₀ - x₂₀| * Real.mittagLefflerOne α (lam * t ^ α)) =ᶠ[atTop]
        fun t : ℝ ↦
          |x₁₀ - x₂₀| * Real.mittagLefflerOne α (lStar (fun _ ↦ |lam|) t * t ^ α) -
            |x₁ t - x₂ t| := by
      filter_upwards [eventually_ge_atTop (0 : ℝ)] with t ht
      rw [constCoeff_diff_eq hα0 hα1 lam x₁₀ x₂₀ hx₁ hx₂ t ht,
        lStar_abs_const lam ht, abs_of_neg hlam]
    exact ((hpos.atTop_add hneg.neg).congr fun t ↦ (sub_eq_add_neg _ _).symm).congr' hev

/-! ### Linear Separation Bounds and Asymptotic Stability (Section 4.1) -/

private lemma thm_convergence_rate_of_lt {α : ℝ} {J : Set ℝ} {a : ℝ → ℝ}
    {x₁₀ x₂₀ : ℝ} {x₁ x₂ : ℝ → ℝ} (hα0 : 0 < α) (hα1 : α ≤ 1) (hJ : IsSolInterval J)
    (ha : ContinuousOn a J)
    (hx₁ : IsCaputoIVPSol α J (fun s y ↦ a s * y) x₁₀ x₁)
    (hx₂ : IsCaputoIVPSol α J (fun s y ↦ a s * y) x₂₀ x₂)
    (hlt : x₁₀ < x₂₀) :
    ∀ t ∈ J, |x₂₀ - x₁₀| * Real.mittagLefflerOne α (linAInf a t * t ^ α) ≤ |x₂ t - x₁ t| := by
  intro t ht
  have hf := continuousOn_linear_rhs ha
  have hlt_t := caputoIVPSol_lt_of_lt hα0 hα1 hJ hf ha.abs (lip_linear_rhs a) hx₁ hx₂ hlt
  have ht0 : 0 ≤ t := hJ.nonneg_of_mem ht
  have hsub : Icc 0 t ⊆ J := hJ.Icc_subset_of_mem ht
  obtain ⟨hu_cont, hg_cont, heq⟩ :=
    volterra_diff_linear_shift hα0 hα1 hJ hf hx₁ hx₂ ht (linAInf a t)
  have hg_nn : ∀ s ∈ Icc 0 t,
      0 ≤ (a s * x₂ s - a s * x₁ s) - linAInf a t * (x₂ s - x₁ s) := by
    intro s hs
    have hpos_s : 0 < x₂ s - x₁ s := sub_pos.mpr (hlt_t s (hsub hs))
    have ha_ge : 0 ≤ a s - linAInf a t := sub_nonneg.mpr (linAInf_le (ha.mono hsub) hs)
    have hfac : (a s * x₂ s - a s * x₁ s) - linAInf a t * (x₂ s - x₁ s) =
        (a s - linAInf a t) * (x₂ s - x₁ s) := by ring
    rw [hfac]
    exact mul_nonneg ha_ge hpos_s.le
  have hge := volterra_linear_ge_homogeneous hα0 hα1 ht0 hu_cont hg_cont heq hg_nn t ⟨ht0, le_rfl⟩
  rw [abs_of_pos (sub_pos.mpr hlt), abs_of_pos (sub_pos.mpr (hlt_t t ht))]
  exact hge

/-- Sharp linear lower separation bound: for solutions $x_1, x_2$ of
${}^C D_{0+}^\alpha x(t) = a(t) x(t)$ on $J$ with $a$ continuous,
$$|x_2(t) - x_1(t)| \ge |x_{20} - x_{10}| E_\alpha(a_*(t) t^\alpha)$$
for all $t \in J$, where $a_*(t) = \min_{\tau \in [0, t]} a(\tau)$. -/
theorem thm_convergence_rate {α : ℝ} {J : Set ℝ} {a : ℝ → ℝ} {x₁₀ x₂₀ : ℝ}
    {x₁ x₂ : ℝ → ℝ} (hα0 : 0 < α) (hα1 : α ≤ 1) (hJ : IsSolInterval J)
    (ha : ContinuousOn a J)
    (hx₁ : IsCaputoIVPSol α J (fun s y ↦ a s * y) x₁₀ x₁)
    (hx₂ : IsCaputoIVPSol α J (fun s y ↦ a s * y) x₂₀ x₂) :
    ∀ t ∈ J, |x₂₀ - x₁₀| * Real.mittagLefflerOne α (linAInf a t * t ^ α) ≤ |x₂ t - x₁ t| := by
  rcases lt_trichotomy x₁₀ x₂₀ with hlt | rfl | hgt
  · exact thm_convergence_rate_of_lt hα0 hα1 hJ ha hx₁ hx₂ hlt
  · intro t ht
    have heq := caputoIVPSol_unique hα0 hα1 hJ (continuousOn_linear_rhs ha) ha.abs
      (lip_linear_rhs a) hx₁ hx₂ ht
    simp [heq]
  · intro t ht
    rw [abs_sub_comm x₂₀ x₁₀, abs_sub_comm (x₂ t) (x₁ t)]
    exact thm_convergence_rate_of_lt hα0 hα1 hJ ha hx₂ hx₁ hgt t ht

private lemma thm_divergence_rate_of_lt {α : ℝ} {J : Set ℝ} {a : ℝ → ℝ}
    {x₁₀ x₂₀ : ℝ} {x₁ x₂ : ℝ → ℝ} (hα0 : 0 < α) (hα1 : α ≤ 1) (hJ : IsSolInterval J)
    (ha : ContinuousOn a J)
    (hx₁ : IsCaputoIVPSol α J (fun s y ↦ a s * y) x₁₀ x₁)
    (hx₂ : IsCaputoIVPSol α J (fun s y ↦ a s * y) x₂₀ x₂)
    (hlt : x₁₀ < x₂₀) :
    ∀ t ∈ J, |x₂ t - x₁ t| ≤ |x₂₀ - x₁₀| * Real.mittagLefflerOne α (linASup a t * t ^ α) := by
  intro t ht
  have hf := continuousOn_linear_rhs ha
  have hlt_t := caputoIVPSol_lt_of_lt hα0 hα1 hJ hf ha.abs (lip_linear_rhs a) hx₁ hx₂ hlt
  have ht0 : 0 ≤ t := hJ.nonneg_of_mem ht
  have hsub : Icc 0 t ⊆ J := hJ.Icc_subset_of_mem ht
  obtain ⟨hu_cont, hg_cont, heq⟩ :=
    volterra_diff_linear_shift hα0 hα1 hJ hf hx₁ hx₂ ht (linASup a t)
  have hg_np : ∀ s ∈ Icc 0 t,
      (a s * x₂ s - a s * x₁ s) - linASup a t * (x₂ s - x₁ s) ≤ 0 := by
    intro s hs
    have hpos_s : 0 < x₂ s - x₁ s := sub_pos.mpr (hlt_t s (hsub hs))
    have ha_le : a s - linASup a t ≤ 0 := sub_nonpos.mpr (le_linASup (ha.mono hsub) hs)
    have hfac : (a s * x₂ s - a s * x₁ s) - linASup a t * (x₂ s - x₁ s) =
        (a s - linASup a t) * (x₂ s - x₁ s) := by ring
    rw [hfac]
    exact mul_nonpos_of_nonpos_of_nonneg ha_le hpos_s.le
  have hle := volterra_linear_le_homogeneous hα0 hα1 ht0 hu_cont hg_cont heq hg_np t ⟨ht0, le_rfl⟩
  rw [abs_of_pos (sub_pos.mpr hlt), abs_of_pos (sub_pos.mpr (hlt_t t ht))]
  exact hle

/-- Sharp linear upper separation bound: for solutions $x_1, x_2$ of
${}^C D_{0+}^\alpha x(t) = a(t) x(t)$ on $J$ with $a$ continuous,
$$|x_2(t) - x_1(t)| \le |x_{20} - x_{10}| E_\alpha(a^*(t) t^\alpha)$$
for all $t \in J$, where $a^*(t) = \max_{s \in [0, t]} a(s)$. -/
theorem thm_divergence_rate {α : ℝ} {J : Set ℝ} {a : ℝ → ℝ} {x₁₀ x₂₀ : ℝ}
    {x₁ x₂ : ℝ → ℝ} (hα0 : 0 < α) (hα1 : α ≤ 1) (hJ : IsSolInterval J)
    (ha : ContinuousOn a J)
    (hx₁ : IsCaputoIVPSol α J (fun s y ↦ a s * y) x₁₀ x₁)
    (hx₂ : IsCaputoIVPSol α J (fun s y ↦ a s * y) x₂₀ x₂) :
    ∀ t ∈ J, |x₂ t - x₁ t| ≤ |x₂₀ - x₁₀| * Real.mittagLefflerOne α (linASup a t * t ^ α) := by
  rcases lt_trichotomy x₁₀ x₂₀ with hlt | rfl | hgt
  · exact thm_divergence_rate_of_lt hα0 hα1 hJ ha hx₁ hx₂ hlt
  · intro t ht
    have heq := caputoIVPSol_unique hα0 hα1 hJ (continuousOn_linear_rhs ha) ha.abs
      (lip_linear_rhs a) hx₁ hx₂ ht
    simp [heq]
  · intro t ht
    rw [abs_sub_comm x₂₀ x₁₀, abs_sub_comm (x₂ t) (x₁ t)]
    exact thm_divergence_rate_of_lt hα0 hα1 hJ ha hx₂ hx₁ hgt t ht

/-- Identity $\sup_{t \ge 0} a^*(t) = \sup_{t \ge 0} a(t)$ for any continuous coefficient $a$ on
$[0, \infty)$. -/
theorem sSup_linASup_eq_sSup {a : ℝ → ℝ} (ha : ContinuousOn a (Ici 0)) :
    sSup (linASup a '' Ici 0) = sSup (a '' Ici 0) := by
  by_cases hbdd : BddAbove (a '' Ici 0)
  · have hsup_le : ∀ t : ℝ, 0 ≤ t → linASup a t ≤ sSup (a '' Ici 0) := fun t ht ↦
      linASup_le ht fun s hs ↦ le_csSup hbdd ⟨s, hs.1, rfl⟩
    have hbdd_star : BddAbove (linASup a '' Ici 0) :=
      ⟨sSup (a '' Ici 0), by rintro y ⟨t, ht, rfl⟩; exact hsup_le t ht⟩
    refine le_antisymm ?_ ?_
    · exact csSup_le ⟨linASup a 0, 0, le_rfl, rfl⟩ (by rintro y ⟨t, ht, rfl⟩; exact hsup_le t ht)
    · refine csSup_le ⟨a 0, 0, le_rfl, rfl⟩ ?_
      rintro y ⟨t, ht, rfl⟩
      have hle_star : a t ≤ linASup a t :=
        le_linASup (ha.mono fun s hs ↦ hs.1) ⟨ht, le_rfl⟩
      exact hle_star.trans (le_csSup hbdd_star ⟨t, ht, rfl⟩)
  · have hnb : ¬ BddAbove (linASup a '' Ici 0) := by
      rintro ⟨M, hM⟩
      refine hbdd ⟨M, ?_⟩
      rintro y ⟨t, ht, rfl⟩
      have hle_star : a t ≤ linASup a t :=
        le_linASup (ha.mono fun s hs ↦ hs.1) ⟨ht, le_rfl⟩
      exact hle_star.trans (hM ⟨t, ht, rfl⟩)
    rw [Real.sSup_of_not_bddAbove hbdd, Real.sSup_of_not_bddAbove hnb]

/-- Asymptotic stability for homogeneous linear Caputo FDEs on $[0, \infty)$: if $a$ is
continuous on $[0, \infty)$ and $\sup_{t \ge 0} a(t) < 0$, then every solution satisfies
$\lim_{t \to \infty} x(t) = 0$. -/
theorem cor_stability_lin {α : ℝ} {a : ℝ → ℝ} {x₀ : ℝ} {x : ℝ → ℝ}
    (hα0 : 0 < α) (hα1 : α ≤ 1) (ha : ContinuousOn a (Ici 0))
    (hsup : sSup (a '' Ici 0) < 0)
    (hx : IsCaputoIVPSol α (Ici 0) (fun s y ↦ a s * y) x₀ x) :
    Tendsto x atTop (𝓝 0) := by
  have hbdd : BddAbove (a '' Ici 0) := by
    by_contra hnb
    rw [Real.sSup_of_not_bddAbove hnb] at hsup
    exact lt_irrefl 0 hsup
  let AStar : ℝ := sSup (a '' Ici 0)
  have hzero : IsCaputoIVPSol α (Ici 0) (fun s y ↦ a s * y) 0 (fun _ ↦ 0) :=
    isCaputoIVPSol_zero_of_zero hα0 hα1 isSolInterval_Ici (continuousOn_linear_rhs ha)
      fun _ _ ↦ mul_zero _
  have hml_lim : Tendsto (fun t : ℝ ↦ |x₀| * Real.mittagLefflerOne α (AStar * t ^ α))
      atTop (𝓝 0) := by
    simpa [mul_zero] using (tendsto_mittagLefflerOne_neg_atTop_zero hα0 hα1 hsup).const_mul |x₀|
  refine squeeze_zero_norm' ?_ hml_lim
  filter_upwards [eventually_ge_atTop (0 : ℝ)] with t ht
  have hdiv := thm_divergence_rate hα0 hα1 isSolInterval_Ici ha hzero hx t ht
  rw [sub_zero, sub_zero] at hdiv
  rw [Real.norm_eq_abs]
  have hle_A : linASup a t ≤ AStar := linASup_le ht fun s hs ↦ le_csSup hbdd ⟨s, hs.1, rfl⟩
  have harg : linASup a t * t ^ α ≤ AStar * t ^ α :=
    mul_le_mul_of_nonneg_right hle_A (Real.rpow_nonneg ht α)
  exact hdiv.trans (mul_le_mul_of_nonneg_left
    (mittagLefflerOne_monotone_of_le hα0 hα1 harg) (abs_nonneg _))

/-! ### Nonlinear Bounds and Asymptotic Stability (Section 4.2) -/

/-- Positive initial value bounds for nonlinear homogeneous Caputo IVPs ($f(t, 0) = 0$):
for $x_0 > 0$,
$$x_0 E_\alpha(a_*(t) t^\alpha) \le x(t) \le x_0 E_\alpha(a^*(t) t^\alpha) \qquad (t \in J).$$ -/
theorem thm_nonlin0_pos {α : ℝ} {J : Set ℝ} {f : ℝ → ℝ → ℝ} {L : ℝ → ℝ} {x₀ : ℝ}
    {x : ℝ → ℝ} (hα0 : 0 < α) (hα1 : α ≤ 1) (hJ : IsSolInterval J)
    (hf : ContinuousOn (Function.uncurry f) (J ×ˢ univ))
    (hL_cont : ContinuousOn L J)
    (hLip : ∀ t ∈ J, ∀ u v : ℝ, |f t u - f t v| ≤ L t * |u - v|)
    (hf0 : ∀ t ∈ J, f t 0 = 0)
    (hx₀ : 0 < x₀) (hx : IsCaputoIVPSol α J f x₀ x) :
    ∀ t ∈ J,
      x₀ * Real.mittagLefflerOne α (nonlinAInf f t * t ^ α) ≤ x t ∧
      x t ≤ x₀ * Real.mittagLefflerOne α (nonlinASup f t * t ^ α) := by
  intro t ht
  have hzero := isCaputoIVPSol_zero_of_zero hα0 hα1 hJ hf hf0
  have hpos_sol := caputoIVPSol_lt_of_lt hα0 hα1 hJ hf hL_cont hLip hzero hx hx₀
  have ht0 : 0 ≤ t := hJ.nonneg_of_mem ht
  have hsub : Icc 0 t ⊆ J := hJ.Icc_subset_of_mem ht
  refine ⟨?_, ?_⟩
  · obtain ⟨hx_cont, hg_cont, heq⟩ :=
      volterra_linear_shift_self hα0 hα1 hJ hf hx ht (nonlinAInf f t)
    have hg_nn : ∀ s ∈ Icc 0 t, 0 ≤ f s (x s) - nonlinAInf f t * x s := by
      intro s hs
      have hx_pos : 0 < x s := hpos_sol s (hsub hs)
      have hq := (nonlinAInf_le_div_and_div_le_nonlinASup hJ hL_cont hLip hf0 ht hs
        hx_pos.ne').1
      exact sub_nonneg.mpr ((le_div_iff₀ hx_pos).mp hq)
    exact volterra_linear_ge_homogeneous hα0 hα1 ht0 hx_cont hg_cont heq hg_nn t ⟨ht0, le_rfl⟩
  · obtain ⟨hx_cont, hg_cont, heq⟩ :=
      volterra_linear_shift_self hα0 hα1 hJ hf hx ht (nonlinASup f t)
    have hg_np : ∀ s ∈ Icc 0 t, f s (x s) - nonlinASup f t * x s ≤ 0 := by
      intro s hs
      have hx_pos : 0 < x s := hpos_sol s (hsub hs)
      have hq := (nonlinAInf_le_div_and_div_le_nonlinASup hJ hL_cont hLip hf0 ht hs
        hx_pos.ne').2
      exact sub_nonpos.mpr ((div_le_iff₀ hx_pos).mp hq)
    exact volterra_linear_le_homogeneous hα0 hα1 ht0 hx_cont hg_cont heq hg_np t ⟨ht0, le_rfl⟩

/-- Negative initial value bounds for nonlinear homogeneous Caputo IVPs ($f(t, 0) = 0$):
for $x_0 < 0$,
$$x_0 E_\alpha(a^*(t) t^\alpha) \le x(t) \le x_0 E_\alpha(a_*(t) t^\alpha) \qquad (t \in J).$$ -/
theorem thm_nonlin0_neg {α : ℝ} {J : Set ℝ} {f : ℝ → ℝ → ℝ} {L : ℝ → ℝ} {x₀ : ℝ}
    {x : ℝ → ℝ} (hα0 : 0 < α) (hα1 : α ≤ 1) (hJ : IsSolInterval J)
    (hf : ContinuousOn (Function.uncurry f) (J ×ˢ univ))
    (hL_cont : ContinuousOn L J)
    (hLip : ∀ t ∈ J, ∀ u v : ℝ, |f t u - f t v| ≤ L t * |u - v|)
    (hf0 : ∀ t ∈ J, f t 0 = 0)
    (hx₀ : x₀ < 0) (hx : IsCaputoIVPSol α J f x₀ x) :
    ∀ t ∈ J,
      x₀ * Real.mittagLefflerOne α (nonlinASup f t * t ^ α) ≤ x t ∧
      x t ≤ x₀ * Real.mittagLefflerOne α (nonlinAInf f t * t ^ α) := by
  intro t ht
  have hzero := isCaputoIVPSol_zero_of_zero hα0 hα1 hJ hf hf0
  have hneg_sol := caputoIVPSol_lt_of_lt hα0 hα1 hJ hf hL_cont hLip hx hzero hx₀
  have ht0 : 0 ≤ t := hJ.nonneg_of_mem ht
  have hsub : Icc 0 t ⊆ J := hJ.Icc_subset_of_mem ht
  refine ⟨?_, ?_⟩
  · obtain ⟨hx_cont, hg_cont, heq⟩ :=
      volterra_linear_shift_self hα0 hα1 hJ hf hx ht (nonlinASup f t)
    have hg_nn : ∀ s ∈ Icc 0 t, 0 ≤ f s (x s) - nonlinASup f t * x s := by
      intro s hs
      have hx_neg : x s < 0 := hneg_sol s (hsub hs)
      have hq := (nonlinAInf_le_div_and_div_le_nonlinASup hJ hL_cont hLip hf0 ht hs
        hx_neg.ne).2
      exact sub_nonneg.mpr ((div_le_iff_of_neg hx_neg).mp hq)
    exact volterra_linear_ge_homogeneous hα0 hα1 ht0 hx_cont hg_cont heq hg_nn t ⟨ht0, le_rfl⟩
  · obtain ⟨hx_cont, hg_cont, heq⟩ :=
      volterra_linear_shift_self hα0 hα1 hJ hf hx ht (nonlinAInf f t)
    have hg_np : ∀ s ∈ Icc 0 t, f s (x s) - nonlinAInf f t * x s ≤ 0 := by
      intro s hs
      have hx_neg : x s < 0 := hneg_sol s (hsub hs)
      have hq := (nonlinAInf_le_div_and_div_le_nonlinASup hJ hL_cont hLip hf0 ht hs
        hx_neg.ne).1
      exact sub_nonpos.mpr ((le_div_iff_of_neg hx_neg).mp hq)
    exact volterra_linear_le_homogeneous hα0 hα1 ht0 hx_cont hg_cont heq hg_np t ⟨ht0, le_rfl⟩

/-- Combined two-sided bounds for nonlinear homogeneous Caputo IVPs ($f(t, 0) = 0$) for both
$x_0 > 0$ and $x_0 < 0$. -/
theorem thm_nonlin0 {α : ℝ} {J : Set ℝ} {f : ℝ → ℝ → ℝ} {L : ℝ → ℝ}
    (hα0 : 0 < α) (hα1 : α ≤ 1) (hJ : IsSolInterval J)
    (hf : ContinuousOn (Function.uncurry f) (J ×ˢ univ))
    (hL_cont : ContinuousOn L J)
    (hLip : ∀ t ∈ J, ∀ u v : ℝ, |f t u - f t v| ≤ L t * |u - v|)
    (hf0 : ∀ t ∈ J, f t 0 = 0) :
    (∀ {x₀ : ℝ} {x : ℝ → ℝ}, 0 < x₀ → IsCaputoIVPSol α J f x₀ x → ∀ t ∈ J,
      x₀ * Real.mittagLefflerOne α (nonlinAInf f t * t ^ α) ≤ x t ∧
      x t ≤ x₀ * Real.mittagLefflerOne α (nonlinASup f t * t ^ α)) ∧
    (∀ {x₀ : ℝ} {x : ℝ → ℝ}, x₀ < 0 → IsCaputoIVPSol α J f x₀ x → ∀ t ∈ J,
      x₀ * Real.mittagLefflerOne α (nonlinASup f t * t ^ α) ≤ x t ∧
      x t ≤ x₀ * Real.mittagLefflerOne α (nonlinAInf f t * t ^ α)) :=
  ⟨fun hx₀ hx ↦ thm_nonlin0_pos hα0 hα1 hJ hf hL_cont hLip hf0 hx₀ hx,
   fun hx₀ hx ↦ thm_nonlin0_neg hα0 hα1 hJ hf hL_cont hLip hf0 hx₀ hx⟩

/-- Difference bounds for nonlinear homogeneous Caputo IVPs ($f(t, 0) = 0$) in the three
sign regimes $0 < x_{10} < x_{20}$, $x_{10} < 0 < x_{20}$, and $x_{10} < x_{20} < 0$. -/
theorem cor_nonlin0_bounds {α : ℝ} {J : Set ℝ} {f : ℝ → ℝ → ℝ} {L : ℝ → ℝ}
    {x₁₀ x₂₀ : ℝ} {x₁ x₂ : ℝ → ℝ} (hα0 : 0 < α) (hα1 : α ≤ 1) (hJ : IsSolInterval J)
    (hf : ContinuousOn (Function.uncurry f) (J ×ˢ univ))
    (hL_cont : ContinuousOn L J)
    (hLip : ∀ t ∈ J, ∀ u v : ℝ, |f t u - f t v| ≤ L t * |u - v|)
    (hf0 : ∀ t ∈ J, f t 0 = 0)
    (hx₁ : IsCaputoIVPSol α J f x₁₀ x₁) (hx₂ : IsCaputoIVPSol α J f x₂₀ x₂) :
    (0 < x₁₀ → x₁₀ < x₂₀ → ∀ t ∈ J,
      x₂₀ * Real.mittagLefflerOne α (nonlinAInf f t * t ^ α) -
        x₁₀ * Real.mittagLefflerOne α (nonlinASup f t * t ^ α) ≤ x₂ t - x₁ t ∧
      x₂ t - x₁ t ≤
        x₂₀ * Real.mittagLefflerOne α (nonlinASup f t * t ^ α) -
          x₁₀ * Real.mittagLefflerOne α (nonlinAInf f t * t ^ α)) ∧
    (x₁₀ < 0 → 0 < x₂₀ → ∀ t ∈ J,
      (x₂₀ - x₁₀) * Real.mittagLefflerOne α (nonlinAInf f t * t ^ α) ≤ x₂ t - x₁ t ∧
      x₂ t - x₁ t ≤ (x₂₀ - x₁₀) * Real.mittagLefflerOne α (nonlinASup f t * t ^ α)) ∧
    (x₁₀ < x₂₀ → x₂₀ < 0 → ∀ t ∈ J,
      x₂₀ * Real.mittagLefflerOne α (nonlinASup f t * t ^ α) -
        x₁₀ * Real.mittagLefflerOne α (nonlinAInf f t * t ^ α) ≤ x₂ t - x₁ t ∧
      x₂ t - x₁ t ≤
        x₂₀ * Real.mittagLefflerOne α (nonlinAInf f t * t ^ α) -
          x₁₀ * Real.mittagLefflerOne α (nonlinASup f t * t ^ α)) := by
  refine ⟨fun hx₁₀ hlt t ht ↦ ?_, fun hx₁₀ hx₂₀ t ht ↦ ?_, fun hlt hx₂₀ t ht ↦ ?_⟩
  · have h1 := thm_nonlin0_pos hα0 hα1 hJ hf hL_cont hLip hf0 hx₁₀ hx₁ t ht
    have h2 := thm_nonlin0_pos hα0 hα1 hJ hf hL_cont hLip hf0 (hx₁₀.trans hlt) hx₂ t ht
    exact ⟨by linarith [h2.1, h1.2], by linarith [h2.2, h1.1]⟩
  · have h1 := thm_nonlin0_neg hα0 hα1 hJ hf hL_cont hLip hf0 hx₁₀ hx₁ t ht
    have h2 := thm_nonlin0_pos hα0 hα1 hJ hf hL_cont hLip hf0 hx₂₀ hx₂ t ht
    exact ⟨by linarith [h2.1, h1.2], by linarith [h2.2, h1.1]⟩
  · have h1 := thm_nonlin0_neg hα0 hα1 hJ hf hL_cont hLip hf0 (hlt.trans hx₂₀) hx₁ t ht
    have h2 := thm_nonlin0_neg hα0 hα1 hJ hf hL_cont hLip hf0 hx₂₀ hx₂ t ht
    exact ⟨by linarith [h2.1, h1.2], by linarith [h2.2, h1.1]⟩

/-- Asymptotic stability for nonlinear homogeneous Caputo FDEs on $[0, \infty)$: if $f(t, 0) = 0$
for all $t \ge 0$ and $\sup_{t \ge 0} a^*(t) < 0$, then every solution satisfies
$\lim_{t \to \infty} x(t) = 0$. -/
theorem cor_stability_nonlin {α : ℝ} {f : ℝ → ℝ → ℝ} {L : ℝ → ℝ} {x₀ : ℝ} {x : ℝ → ℝ}
    (hα0 : 0 < α) (hα1 : α ≤ 1)
    (hf : ContinuousOn (Function.uncurry f) (Ici 0 ×ˢ univ))
    (hL_cont : ContinuousOn L (Ici 0))
    (hLip : ∀ t ∈ Ici 0, ∀ u v : ℝ, |f t u - f t v| ≤ L t * |u - v|)
    (hf0 : ∀ t ∈ Ici 0, f t 0 = 0)
    (hsup : sSup (nonlinASup f '' Ici 0) < 0)
    (hx : IsCaputoIVPSol α (Ici 0) f x₀ x) :
    Tendsto x atTop (𝓝 0) := by
  have hbdd : BddAbove (nonlinASup f '' Ici 0) := by
    by_contra hnb
    rw [Real.sSup_of_not_bddAbove hnb] at hsup
    exact lt_irrefl 0 hsup
  let AStar : ℝ := sSup (nonlinASup f '' Ici 0)
  have hzero := isCaputoIVPSol_zero_of_zero hα0 hα1 isSolInterval_Ici hf hf0
  have hml_lim : Tendsto (fun t : ℝ ↦ |x₀| * Real.mittagLefflerOne α (AStar * t ^ α))
      atTop (𝓝 0) := by
    simpa [mul_zero] using (tendsto_mittagLefflerOne_neg_atTop_zero hα0 hα1 hsup).const_mul |x₀|
  refine squeeze_zero_norm' ?_ hml_lim
  filter_upwards [eventually_ge_atTop (0 : ℝ)] with t ht
  rw [Real.norm_eq_abs]
  have hle_A : nonlinASup f t ≤ AStar := le_csSup hbdd ⟨t, ht, rfl⟩
  have hmono : Real.mittagLefflerOne α (nonlinASup f t * t ^ α) ≤
      Real.mittagLefflerOne α (AStar * t ^ α) :=
    mittagLefflerOne_monotone_of_le hα0 hα1
      (mul_le_mul_of_nonneg_right hle_A (Real.rpow_nonneg ht α))
  rcases lt_trichotomy x₀ 0 with hx₀_neg | rfl | hx₀_pos
  · have hsol_neg := caputoIVPSol_lt_of_lt hα0 hα1 isSolInterval_Ici hf hL_cont hLip hx hzero
      hx₀_neg t ht
    have hbd := (thm_nonlin0_neg hα0 hα1 isSolInterval_Ici hf hL_cont hLip hf0 hx₀_neg hx t ht).1
    have hmul : x₀ * Real.mittagLefflerOne α (AStar * t ^ α) ≤
        x₀ * Real.mittagLefflerOne α (nonlinASup f t * t ^ α) :=
      mul_le_mul_of_nonpos_left hmono hx₀_neg.le
    rw [abs_of_neg hsol_neg, abs_of_neg hx₀_neg]
    linarith [hbd, hmul]
  · have heq := caputoIVPSol_unique hα0 hα1 isSolInterval_Ici hf hL_cont hLip hx hzero ht
    simp [heq]
  · have hsol_pos := caputoIVPSol_lt_of_lt hα0 hα1 isSolInterval_Ici hf hL_cont hLip hzero hx
      hx₀_pos t ht
    have hbd := (thm_nonlin0_pos hα0 hα1 isSolInterval_Ici hf hL_cont hLip hf0 hx₀_pos hx t ht).2
    rw [abs_of_pos hsol_pos, abs_of_pos hx₀_pos]
    exact hbd.trans (mul_le_mul_of_nonneg_left hmono hx₀_pos.le)

/-- General nonlinear separation bounds via solution shifting: for any two solutions $x_1, x_2$
with $x_{10} < x_{20}$,
$$(x_{20} - x_{10}) E_\alpha(\tilde a_*(t) t^\alpha) \le x_2(t) - x_1(t) \le
  (x_{20} - x_{10}) E_\alpha(\tilde a^*(t) t^\alpha) \qquad (t \in J),$$
where $\tilde a_*(t), \tilde a^*(t)$ are the nonlinear quotient extrema of
$\tilde f(s, y) = f(s, y + x_1(s)) - f(s, x_1(s))$ (which satisfy $[-L^*(t), L^*(t)]$). -/
theorem thm_nonlin_general {α : ℝ} {J : Set ℝ} {f : ℝ → ℝ → ℝ} {L : ℝ → ℝ}
    {x₁₀ x₂₀ : ℝ} {x₁ x₂ : ℝ → ℝ} (hα0 : 0 < α) (hα1 : α ≤ 1) (hJ : IsSolInterval J)
    (hf : ContinuousOn (Function.uncurry f) (J ×ˢ univ))
    (hL_cont : ContinuousOn L J)
    (hLip : ∀ t ∈ J, ∀ u v : ℝ, |f t u - f t v| ≤ L t * |u - v|)
    (hx₁ : IsCaputoIVPSol α J f x₁₀ x₁) (hx₂ : IsCaputoIVPSol α J f x₂₀ x₂)
    (hlt : x₁₀ < x₂₀) :
    let fTil : ℝ → ℝ → ℝ := fun s y ↦ f s (y + x₁ s) - f s (x₁ s)
    ∀ t ∈ J,
      let S := (fun p : ℝ × ℝ ↦ fTil p.1 p.2 / p.2) '' (Icc 0 t ×ˢ ({0}ᶜ : Set ℝ))
      S.Nonempty ∧ BddBelow S ∧ BddAbove S ∧
        (x₂₀ - x₁₀) * Real.mittagLefflerOne α (nonlinAInf fTil t * t ^ α) ≤ x₂ t - x₁ t ∧
        x₂ t - x₁ t ≤ (x₂₀ - x₁₀) * Real.mittagLefflerOne α (nonlinASup fTil t * t ^ α) := by
  intro fTil t ht S
  have hfTil_cont : ContinuousOn (Function.uncurry fTil) (J ×ˢ univ) := by
    have hx₁_fst : ContinuousOn (fun p : ℝ × ℝ ↦ x₁ p.1) (J ×ˢ univ) :=
      hx₁.continuousOn.comp continuousOn_fst fun p hp ↦ hp.1
    have hp1 : ContinuousOn (fun p : ℝ × ℝ ↦ f p.1 (p.2 + x₁ p.1)) (J ×ˢ univ) :=
      hf.comp (continuousOn_fst.prodMk (continuousOn_snd.add hx₁_fst))
        fun p hp ↦ ⟨hp.1, mem_univ _⟩
    have hp2 : ContinuousOn (fun p : ℝ × ℝ ↦ f p.1 (x₁ p.1)) (J ×ˢ univ) :=
      hf.comp (continuousOn_fst.prodMk hx₁_fst) fun p hp ↦ ⟨hp.1, mem_univ _⟩
    exact hp1.sub hp2
  have hfTil_lip : ∀ s ∈ J, ∀ u v : ℝ, |fTil s u - fTil s v| ≤ L s * |u - v| := by
    intro s hs u v
    dsimp only [fTil]
    have hdiff : (f s (u + x₁ s) - f s (x₁ s)) - (f s (v + x₁ s) - f s (x₁ s)) =
        f s (u + x₁ s) - f s (v + x₁ s) := by ring
    rw [hdiff]
    simpa [add_sub_add_right_eq_sub] using hLip s hs (u + x₁ s) (v + x₁ s)
  have hfTil_0 : ∀ s ∈ J, fTil s 0 = 0 := fun s _ ↦ by simp [fTil]
  have hxTil_sol : IsCaputoIVPSol α J fTil (x₂₀ - x₁₀) (fun s ↦ x₂ s - x₁ s) := by
    refine (isCaputoIVPSol_iff_volterra hα0 hα1 hJ hfTil_cont).mpr
      ⟨hx₂.continuousOn.sub hx₁.continuousOn, fun s hs ↦ ?_⟩
    have hv₁ := ((isCaputoIVPSol_iff_volterra hα0 hα1 hJ hf).mp hx₁).2 s hs
    have hv₂ := ((isCaputoIVPSol_iff_volterra hα0 hα1 hJ hf).mp hx₂).2 s hs
    have hsub : Icc 0 s ⊆ J := hJ.Icc_subset_of_mem hs
    have hf2_s : ContinuousOn (fun r ↦ f r (x₂ r)) (Icc 0 s) :=
      (hf.comp (continuousOn_id.prodMk hx₂.continuousOn) fun r hr ↦ ⟨hr, mem_univ _⟩).mono hsub
    have hf1_s : ContinuousOn (fun r ↦ f r (x₁ r)) (Icc 0 s) :=
      (hf.comp (continuousOn_id.prodMk hx₁.continuousOn) fun r hr ↦ ⟨hr, mem_univ _⟩).mono hsub
    have hrl_sub := riemannLiouvilleIntegral_sub (hf2_s.riemannLiouvilleIntegrable hα0)
      (hf1_s.riemannLiouvilleIntegrable hα0)
    have hcongr : riemannLiouvilleIntegral α 0
        (fun r ↦ fTil r (x₂ r - x₁ r)) s =
        riemannLiouvilleIntegral α 0 ((fun r ↦ f r (x₂ r)) - fun r ↦ f r (x₁ r)) s :=
      riemannLiouvilleIntegral_congr fun r _ ↦ by
        dsimp only [fTil]
        simp [sub_add_cancel]
    rw [hcongr, hrl_sub, hv₂, hv₁]
    ring
  obtain ⟨hne, hbb, hba, _⟩ := lemma_astar hJ hL_cont hfTil_lip hfTil_0 t ht
  have hbd := thm_nonlin0_pos hα0 hα1 hJ hfTil_cont hL_cont hfTil_lip hfTil_0
    (sub_pos.mpr hlt) hxTil_sol t ht
  exact ⟨hne, hbb, hba, hbd.1, hbd.2⟩

end Papers.arxiv_2110_13147
