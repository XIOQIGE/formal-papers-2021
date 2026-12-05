module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Shao-Bo Lin, Kaidong Wang, Yao Wang,
   Ding-Xuan Zhou, "Universal Consistency of Deep Convolutional Neural Networks",
   arXiv:2106.12498, https://arxiv.org/abs/2106.12498, DOI:
   https://doi.org/10.1109/tit.2022.3151753. Original paper copyright (c) 2022 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import PaperLib.Analysis.Approximation.ConvolutionalNetwork.Basic
public import PaperLib.Analysis.Approximation.ConvolutionalNetwork.PseudoDim
public import PaperLib.Probability.EmpiricalProcess.HausslerCovering
public import Mathlib.Analysis.SpecialFunctions.Log.Base

import Mathlib.Analysis.Complex.ExponentialBounds

/-!
# Capacity and $L^1(\nu_m)$ Covering Estimates for Expansive Deep Convolutional Networks

Formalization of Appendix A.1 (`\subsubsection{Capacity estimate}`) of Shao-Bo Lin, Kaidong Wang,
Yao Wang, and Ding-Xuan Zhou, *Universal Consistency of Deep Convolutional Neural Networks*,
`arXiv:2106.12498` (`Universal-con-dcnn210520.tex`), establishing the
$L^p(\nu)$ and empirical $L^p$ packing–covering sandwich inequalities, Haussler's $L^1(\nu)$
packing bound via pseudo-dimension, the Bartlett–Harvey–Liaw–Mehrabian pseudo-dimension bound for
expansive deep convolutional networks (`EDCNN`) and its clipped class `clipClass M`, and the
explicit $L^1(\nu_m)$ metric entropy / covering-number upper bounds needed for consistency.

## Main declarations

* `Papers.arxiv_2106_12498.lpPackingCovering_sandwich`:
  repaired $L^p(\nu)$ packing–covering sandwich $M(2\varepsilon) \le N(\varepsilon) \le
  M(\varepsilon)$.
* `Papers.arxiv_2106_12498.empiricalLpPackingCovering_sandwich`:
  empirical $L^p$ specialization $M_p(2\varepsilon, \mathcal{V}, x) \le
  N_p(\varepsilon, \mathcal{V}, x) \le M_p(\varepsilon, \mathcal{V}, x)$.
* `Papers.arxiv_2106_12498.haussler_lpPacking_le_of_pdim`,
  `Papers.arxiv_2106_12498.haussler_lpPacking_le_of_pseudoDim_le`,
  `Papers.arxiv_2106_12498.haussler_lpPacking_le_of_pseudoDim_eq`:
  Haussler's $L^1(\nu)$ packing bound in terms of `HasPseudoDimLe` and `pseudoDim`.
* `Papers.arxiv_2106_12498.edcnn_pseudoDim_le`,
  `Papers.arxiv_2106_12498.edcnn_pseudoDim_le_enat`:
  pseudo-dimension bound for `EDCNN.hypothesisSpace d L s` with explicit constant $C_0 = 40$.
* `Papers.arxiv_2106_12498.clipClass_edcnn_hasPseudoDimLe`,
  `Papers.arxiv_2106_12498.clipClass_edcnn_pseudoDim_le`:
  preservation of the `EDCNN` pseudo-dimension bound under symmetric clipping `clipClass M`.
* `Papers.arxiv_2106_12498.edcnn_clip_coveringNumber_le_const`,
  `Papers.arxiv_2106_12498.edcnn_clip_coveringNumber_le`,
  `Papers.arxiv_2106_12498.edcnn_clip_empiricalLpCoveringNumber_le_exp`:
  empirical $L^1$ log-covering and exponential covering-number bounds for
  `clipClass M (EDCNN.hypothesisSpace d L s)` under $0 < \varepsilon \le M / 2$ and
  $1 \le d, L, s$.
* Non-vacuity and errata-sharpness witnesses:
  `Papers.arxiv_2106_12498.witness_edcnn_clip_coveringNumber_fin2`,
  `Papers.arxiv_2106_12498.witness_not_internalLpCoveringNumber_le_two_mul`,
  `Papers.arxiv_2106_12498.witness_not_edcnn_clip_coveringNumber_at_M`,
  `Papers.arxiv_2106_12498.witness_not_edcnn_clip_coveringNumber_s_zero`.

## Source correspondence

* `Universal-con-dcnn210520.tex` (`\subsubsection{Capacity
  estimate}`, lines 789–889):
  - `` — `lpPackingCovering_sandwich`,
    `empiricalLpPackingCovering_sandwich`.
  - `` — `haussler_lpPacking_le_of_pdim`,
    `haussler_lpPacking_le_of_pseudoDim_le`, `haussler_lpPacking_le_of_pseudoDim_eq`.
  - ``, `\eqref{bound-for-pseudo}` — `edcnn_pseudoDim_le`,
    `edcnn_pseudoDim_le_enat`.
  - `\eqref{trunction-hypothesis-space}` and lines 873–876 — `clipClass_edcnn_hasPseudoDimLe`,
    `clipClass_edcnn_pseudoDim_le`.
  - `` — `edcnn_clip_coveringNumber_le_const`,
    `edcnn_clip_coveringNumber_le`, `edcnn_clip_empiricalLpCoveringNumber_le_exp`, and witnesses.

## Formalization Notes

1. Line 791 prints the outer exponent $p$ instead of $1/p$ in $\|f\|_{L^p(\nu)}$; we use the
   canonical `ProbabilityTheory.lpNorm` definition with exponent $1/p$.
2. `` (line 804) prints an upper bound of
   $\mathcal{M}(2\varepsilon, \mathcal{V}, \|\cdot\|_{L^p(\nu)})$ instead of
   $\mathcal{M}(\varepsilon, \mathcal{V}, \|\cdot\|_{L^p(\nu)})$, which is false already on a
   two-point constant class (disproved in `witness_not_internalLpCoveringNumber_le_two_mul`).
3. `` (lines 883–885) states $0 < \varepsilon \le M$ and leaves $s$
   unrestricted outside Theorem 1 ($2 \le s \le d$). At $\varepsilon = M$ the right-hand side
   vanishes ($\log(M / M) = 0$) whereas $\pm M \in \pi_M \mathcal{H}_{L,s}$ force covering number
   $\ge 2$ (`witness_not_edcnn_clip_coveringNumber_at_M`). We repair the radius range to
   $0 < \varepsilon \le M / 2$ under $1 \le d, L, s$ (noting at $d = L = 1, s = 0$, $\log 1 = 0$
   also vanishes, `witness_not_edcnn_clip_coveringNumber_s_zero`).
- Standing hypotheses (`MemLp` for $L^p(\nu)$ distance, measurability in Haussler's bound, and
  $1 \le d, L$ in ``) are supplied explicitly; see `README.md`.
-/

@[expose] public section

open ConvolutionalNetwork MeasureTheory
open scoped ENNReal

namespace Papers.arxiv_2106_12498

noncomputable section

/-! ### 1. Packing–Covering Sandwiches and Haussler's Bound -/

section CoveringAndHaussler

/-- Repaired $L^p(\nu)$ packing–covering sandwich: for $p \ge 1$, $\varepsilon > 0$, and
$\mathcal{V} \subseteq L^p(\nu)$, $M(2\varepsilon, \mathcal{V}, L^p(\nu)) \le
N(\varepsilon, \mathcal{V}, L^p(\nu)) \le M(\varepsilon, \mathcal{V}, L^p(\nu))$. -/
theorem lpPackingCovering_sandwich {α : Type*} [MeasurableSpace α] {p : ℝ} (hp : 1 ≤ p)
    (ν : Measure α) {ε : ℝ} (hε : 0 < ε) {𝒱 : Set (α → ℝ)}
    (hmem : ∀ f ∈ 𝒱, MemLp f (ENNReal.ofReal p) ν) :
    ProbabilityTheory.lpPackingNumber p ν (2 * ε) 𝒱 ≤
        ProbabilityTheory.internalLpCoveringNumber p ν ε 𝒱 ∧
      ProbabilityTheory.internalLpCoveringNumber p ν ε 𝒱 ≤
        ProbabilityTheory.lpPackingNumber p ν ε 𝒱 :=
  ⟨ProbabilityTheory.lpPackingNumber_two_mul_le_internalLpCoveringNumber hp ν ε hmem,
    ProbabilityTheory.internalLpCoveringNumber_le_lpPackingNumber (by linarith) ν hε 𝒱⟩

/-- Empirical $L^p$ packing–covering sandwich for measurable function classes along
$x : \mathrm{Fin}\,m \to \alpha$ when $p \ge 1$ and $\varepsilon > 0$. -/
theorem empiricalLpPackingCovering_sandwich {α : Type*} [MeasurableSpace α] {m : ℕ} {p : ℝ}
    (hp : 1 ≤ p) {ε : ℝ} (hε : 0 < ε) {𝒱 : Set (α → ℝ)} (hmeas : ∀ f ∈ 𝒱, Measurable f)
    (x : Fin m → α) :
    ProbabilityTheory.empiricalLpPackingNumber p (2 * ε) 𝒱 x ≤
        ProbabilityTheory.empiricalLpCoveringNumber p ε 𝒱 x ∧
      ProbabilityTheory.empiricalLpCoveringNumber p ε 𝒱 x ≤
        ProbabilityTheory.empiricalLpPackingNumber p ε 𝒱 x :=
  ⟨ProbabilityTheory.empiricalLpPackingNumber_two_mul_le_empiricalLpCoveringNumber hp ε hmeas x,
    ProbabilityTheory.empiricalLpCoveringNumber_le_empiricalLpPackingNumber (by linarith) hε 𝒱 x⟩

/-- Haussler's $L^1(\nu)$ packing bound under `ProbabilityTheory.HasPseudoDimLe 𝒱 d` for
measurable functions bounded in $[-R, R]$ and $0 < \varepsilon \le R$. -/
theorem haussler_lpPacking_le_of_pdim {α : Type*} [MeasurableSpace α] {ν : Measure α}
    [IsProbabilityMeasure ν] {𝒱 : Set (α → ℝ)} {d : ℕ}
    (hpdim : ProbabilityTheory.HasPseudoDimLe 𝒱 d) {R ε : ℝ} (hR : 0 < R) (hε : 0 < ε)
    (hεR : ε ≤ R) (hmeas : ∀ f ∈ 𝒱, Measurable f) (hbdd : ∀ f ∈ 𝒱, ∀ x, |f x| ≤ R) :
    ProbabilityTheory.lpPackingNumber 1 ν (2 * ε) 𝒱 ≠ ⊤ ∧
      ((ProbabilityTheory.lpPackingNumber 1 ν (2 * ε) 𝒱).toNat : ℝ) ≤
        2 * (2 * Real.exp 1 * R / ε * Real.log (2 * Real.exp 1 * R / ε)) ^ d :=
  hpdim.lpPackingNumber_two_mul_le hR hε hεR hmeas hbdd

/-- Haussler's $L^1(\nu)$ packing bound assuming `ProbabilityTheory.pseudoDim 𝒱 ≤ d`. -/
theorem haussler_lpPacking_le_of_pseudoDim_le {α : Type*} [MeasurableSpace α] {ν : Measure α}
    [IsProbabilityMeasure ν] {𝒱 : Set (α → ℝ)} {d : ℕ}
    (hpdim : ProbabilityTheory.pseudoDim 𝒱 ≤ (d : ℕ∞)) {R ε : ℝ} (hR : 0 < R) (hε : 0 < ε)
    (hεR : ε ≤ R) (hmeas : ∀ f ∈ 𝒱, Measurable f) (hbdd : ∀ f ∈ 𝒱, ∀ x, |f x| ≤ R) :
    ProbabilityTheory.lpPackingNumber 1 ν (2 * ε) 𝒱 ≠ ⊤ ∧
      ((ProbabilityTheory.lpPackingNumber 1 ν (2 * ε) 𝒱).toNat : ℝ) ≤
        2 * (2 * Real.exp 1 * R / ε * Real.log (2 * Real.exp 1 * R / ε)) ^ d :=
  haussler_lpPacking_le_of_pdim (ProbabilityTheory.pseudoDim_le_iff_hasPseudoDimLe.mp hpdim)
    hR hε hεR hmeas hbdd

/-- Haussler's $L^1(\nu)$ packing bound assuming `ProbabilityTheory.pseudoDim 𝒱 = d`. -/
theorem haussler_lpPacking_le_of_pseudoDim_eq {α : Type*} [MeasurableSpace α] {ν : Measure α}
    [IsProbabilityMeasure ν] {𝒱 : Set (α → ℝ)} {d : ℕ}
    (hpdim : ProbabilityTheory.pseudoDim 𝒱 = (d : ℕ∞)) {R ε : ℝ} (hR : 0 < R) (hε : 0 < ε)
    (hεR : ε ≤ R) (hmeas : ∀ f ∈ 𝒱, Measurable f) (hbdd : ∀ f ∈ 𝒱, ∀ x, |f x| ≤ R) :
    ProbabilityTheory.lpPackingNumber 1 ν (2 * ε) 𝒱 ≠ ⊤ ∧
      ((ProbabilityTheory.lpPackingNumber 1 ν (2 * ε) 𝒱).toNat : ℝ) ≤
        2 * (2 * Real.exp 1 * R / ε * Real.log (2 * Real.exp 1 * R / ε)) ^ d :=
  haussler_lpPacking_le_of_pseudoDim_le hpdim.le hR hε hεR hmeas hbdd

end CoveringAndHaussler

/-! ### 2. Pseudo-Dimension Bounds for `EDCNN` and Clipped `EDCNN` Classes -/

section EDCNNPseudoDim

/-- Existence of an absolute constant $C_0 > 0$ bounding the pseudo-dimension (`HasPseudoDimLe`)
of `EDCNN.hypothesisSpace d L s` by $\lfloor C_0 L n_{L,s} \log d_{L,s} \rfloor$ for $1 \le d$ and
$1 \le L$, witnessed by $C_0 = 40$. -/
theorem edcnn_pseudoDim_le :
    ∃ C₀ : ℝ, 0 < C₀ ∧ ∀ (d L s : ℕ), 1 ≤ d → 1 ≤ L →
      ProbabilityTheory.HasPseudoDimLe (ConvolutionalNetwork.EDCNN.hypothesisSpace d L s)
        (Nat.floor (C₀ * (L : ℝ) * (ConvolutionalNetwork.EDCNN.freeParamCount L s d : ℝ) *
          Real.log (ConvolutionalNetwork.EDCNN.neuronCount L s d : ℝ))) :=
  ⟨40, by norm_num, fun _ _ _ hd hL ↦ EDCNN.hasPseudoDimLe_hypothesisSpace hd hL⟩

/-- Existence of an absolute constant $C_0 > 0$ bounding `ProbabilityTheory.pseudoDim` of
`EDCNN.hypothesisSpace d L s` in $\mathbb{N}_\infty$ for $1 \le d$ and $1 \le L$, witnessed by
$C_0 = 40$. -/
theorem edcnn_pseudoDim_le_enat :
    ∃ C₀ : ℝ, 0 < C₀ ∧ ∀ (d L s : ℕ), 1 ≤ d → 1 ≤ L →
      ProbabilityTheory.pseudoDim (ConvolutionalNetwork.EDCNN.hypothesisSpace d L s) ≤
        Nat.floor (C₀ * (L : ℝ) * (ConvolutionalNetwork.EDCNN.freeParamCount L s d : ℝ) *
          Real.log (ConvolutionalNetwork.EDCNN.neuronCount L s d : ℝ)) :=
  ⟨40, by norm_num, fun _ _ _ hd hL ↦ EDCNN.pseudoDim_hypothesisSpace_le hd hL⟩

/-- Symmetric clipping to $[-M, M]$ ($0 \le M$) preserves the `HasPseudoDimLe` bound for
`EDCNN.hypothesisSpace d L s` when $1 \le d$ and $1 \le L$. -/
theorem clipClass_edcnn_hasPseudoDimLe {d L s : ℕ} {M : ℝ}
    (hd : 1 ≤ d) (hL : 1 ≤ L) (hM : 0 ≤ M) :
    ProbabilityTheory.HasPseudoDimLe
      (ProbabilityTheory.clipClass M (ConvolutionalNetwork.EDCNN.hypothesisSpace d L s))
      (Nat.floor (40 * (L : ℝ) * (ConvolutionalNetwork.EDCNN.freeParamCount L s d : ℝ) *
        Real.log (ConvolutionalNetwork.EDCNN.neuronCount L s d : ℝ))) :=
  (EDCNN.hasPseudoDimLe_hypothesisSpace hd hL).clipClass hM

/-- Symmetric clipping to $[-M, M]$ ($0 \le M$) preserves the `pseudoDim` upper bound for
`EDCNN.hypothesisSpace d L s` when $1 \le d$ and $1 \le L$. -/
theorem clipClass_edcnn_pseudoDim_le {d L s : ℕ} {M : ℝ}
    (hd : 1 ≤ d) (hL : 1 ≤ L) (hM : 0 ≤ M) :
    ProbabilityTheory.pseudoDim
        (ProbabilityTheory.clipClass M (ConvolutionalNetwork.EDCNN.hypothesisSpace d L s)) ≤
      Nat.floor (40 * (L : ℝ) * (ConvolutionalNetwork.EDCNN.freeParamCount L s d : ℝ) *
        Real.log (ConvolutionalNetwork.EDCNN.neuronCount L s d : ℝ)) :=
  ProbabilityTheory.pseudoDim_le_iff_hasPseudoDimLe.mpr
    (clipClass_edcnn_hasPseudoDimLe hd hL hM)

end EDCNNPseudoDim

/-! ### 3. Empirical $L^1$ Covering-Number Bounds for Clipped `EDCNN`s -/

section EDCNNCovering

private lemma freeParamCount_le_three_mul {d L s : ℕ} (hd : 1 ≤ d) (hL : 1 ≤ L) :
    EDCNN.freeParamCount L s d ≤ 3 * L * (L * s + d) := by
  rw [EDCNN.freeParamCount_def]
  have hs_le : s ≤ L * s := Nat.le_mul_of_pos_left s hL
  have h1 : (s + 1) * L ≤ L * (L * s + d) := by
    calc (s + 1) * L = L * (s + 1) := by ring
      _ ≤ L * (L * s + d) := Nat.mul_le_mul_left L (by omega)
  have h2 : d + L * s ≤ L * (L * s + d) := by
    calc d + L * s = 1 * (L * s + d) := by ring
      _ ≤ L * (L * s + d) := Nat.mul_le_mul_right (L * s + d) hL
  have h3 : ∑ k ∈ Finset.range L, (d + (k + 1) * s) ≤ L * (L * s + d) := by
    calc ∑ k ∈ Finset.range L, (d + (k + 1) * s)
        ≤ ∑ _k ∈ Finset.range L, (d + L * s) := by
          refine Finset.sum_le_sum fun k hk ↦ ?_
          have hkL : k + 1 ≤ L := Nat.succ_le_of_lt (Finset.mem_range.mp hk)
          exact Nat.add_le_add_left (Nat.mul_le_mul_right s hkL) d
      _ = L * (L * s + d) := by rw [Finset.sum_const, Finset.card_range, smul_eq_mul]; ring
  calc EDCNN.freeParamCount L s d
      = (s + 1) * L + (d + L * s) + ∑ k ∈ Finset.range L, (d + (k + 1) * s) := by
        rw [EDCNN.freeParamCount_def]
    _ ≤ L * (L * s + d) + L * (L * s + d) + L * (L * s + d) := by gcongr
    _ = 3 * L * (L * s + d) := by ring

private lemma neuronCount_le_cube {d L s : ℕ} (hd : 1 ≤ d) (hL : 1 ≤ L) (hs : 1 ≤ s) :
    EDCNN.neuronCount L s d ≤ (L * (s + d)) ^ 3 := by
  rw [EDCNN.neuronCount_def]
  have hLsd : 2 ≤ L * (s + d) := by nlinarith
  have h1 : 1 + d ≤ L * (s + d) := by
    calc 1 + d ≤ s + d := by omega
      _ = 1 * (s + d) := by ring
      _ ≤ L * (s + d) := Nat.mul_le_mul_right (s + d) hL
  have hsum : ∑ k ∈ Finset.range L, (d + (k + 1) * s) ≤ L ^ 2 * (s + d) := by
    calc ∑ k ∈ Finset.range L, (d + (k + 1) * s)
        ≤ ∑ _k ∈ Finset.range L, (d + L * s) := by
          refine Finset.sum_le_sum fun k hk ↦ ?_
          have hkL : k + 1 ≤ L := Nat.succ_le_of_lt (Finset.mem_range.mp hk)
          exact Nat.add_le_add_left (Nat.mul_le_mul_right s hkL) d
      _ = L * (d + L * s) := by simp [Finset.sum_const]
      _ ≤ L * (L * d + L * s) := by
          refine Nat.mul_le_mul_left L ?_
          have hdL : d ≤ L * d := Nat.le_mul_of_pos_left d hL
          omega
      _ = L ^ 2 * (s + d) := by ring
  have hsq1 : L * (s + d) ≤ (L * (s + d)) ^ 2 := by
    calc L * (s + d) = 1 * (L * (s + d)) := by ring
      _ ≤ (L * (s + d)) * (L * (s + d)) := by gcongr; omega
      _ = (L * (s + d)) ^ 2 := by ring
  have hsq2 : L ^ 2 * (s + d) ≤ (L * (s + d)) ^ 2 := by
    have hsd1 : 1 ≤ s + d := by omega
    calc L ^ 2 * (s + d) ≤ L ^ 2 * (s + d) ^ 2 := by nlinarith
      _ = (L * (s + d)) ^ 2 := by ring
  calc 1 + d + ∑ k ∈ Finset.range L, (d + (k + 1) * s)
      ≤ (L * (s + d)) ^ 2 + (L * (s + d)) ^ 2 := by omega
    _ = 2 * (L * (s + d)) ^ 2 := by ring
    _ ≤ (L * (s + d)) * (L * (s + d)) ^ 2 := Nat.mul_le_mul_right _ hLsd
    _ = (L * (s + d)) ^ 3 := by ring

private lemma log_two_gt_half : (1 : ℝ) / 2 < Real.log 2 := by
  have h : Real.exp 1 < (2 : ℝ) ^ 2 := by linarith [Real.exp_one_lt_d9]
  have hlog := Real.log_lt_log (Real.exp_pos 1) h
  rw [Real.log_exp, Real.log_pow] at hlog
  push_cast at hlog
  linarith

private lemma measurable_of_mem_clipClass_edcnn {d L s : ℕ} {M : ℝ}
    {f : EuclideanSpace ℝ (Fin d) → ℝ}
    (hf : f ∈ ProbabilityTheory.clipClass M (EDCNN.hypothesisSpace d L s)) :
    Measurable f := by
  refine ProbabilityTheory.measurable_of_mem_clipClass (fun g hg ↦ ?_) hf
  obtain ⟨θ, rfl⟩ := EDCNN.mem_hypothesisSpace_iff.mp hg
  exact EDCNN.measurable_eval θ

private lemma zero_mem_clipClass_edcnn {d L s : ℕ} {M : ℝ} (hM : 0 ≤ M) :
    (0 : EuclideanSpace ℝ (Fin d) → ℝ) ∈
      ProbabilityTheory.clipClass M (EDCNN.hypothesisSpace d L s) := by
  refine ProbabilityTheory.mem_clipClass_iff.mpr ⟨0, EDCNN.zero_mem_hypothesisSpace d L s, ?_⟩
  funext x
  simp [Real.clipReal_zero_right hM]

private lemma edcnn_pdim_floor_le {d L s : ℕ} (hd : 1 ≤ d) (hL : 1 ≤ L) (hs : 1 ≤ s) :
    (Nat.floor (40 * (L : ℝ) * (EDCNN.freeParamCount L s d : ℝ) *
        Real.log (EDCNN.neuronCount L s d : ℝ)) : ℝ) ≤
      360 * (L : ℝ) ^ 2 * ((L : ℝ) * s + d) * Real.log ((L : ℝ) * (s + d)) := by
  have hD_pos : (1 : ℝ) ≤ (EDCNN.neuronCount L s d : ℝ) := by
    exact_mod_cast EDCNN.neuronCount_pos L s d
  have hlog_nn : 0 ≤ Real.log (EDCNN.neuronCount L s d : ℝ) := Real.log_nonneg hD_pos
  have hfloor := Nat.floor_le (show 0 ≤ 40 * (L : ℝ) * (EDCNN.freeParamCount L s d : ℝ) *
    Real.log (EDCNN.neuronCount L s d : ℝ) by positivity)
  have hfp : (EDCNN.freeParamCount L s d : ℝ) ≤ 3 * (L : ℝ) * ((L : ℝ) * s + d) := by
    exact_mod_cast freeParamCount_le_three_mul hd hL
  have hneu : (EDCNN.neuronCount L s d : ℝ) ≤ ((L : ℝ) * (s + d)) ^ 3 := by
    exact_mod_cast neuronCount_le_cube hd hL hs
  have hlog_neu : Real.log (EDCNN.neuronCount L s d : ℝ) ≤ 3 * Real.log ((L : ℝ) * (s + d)) := by
    have hLsd_pos : (0 : ℝ) < (L : ℝ) * (s + d) := by positivity
    have h1 := Real.log_le_log (by positivity) hneu
    rwa [Real.log_pow, Nat.cast_ofNat] at h1
  have hLsd_ge1 : (1 : ℝ) ≤ (L : ℝ) * (s + d) := by
    have hL1 : (1 : ℝ) ≤ L := by exact_mod_cast hL
    have hsd1 : (1 : ℝ) ≤ (s : ℝ) + d := by
      exact_mod_cast (by omega : 1 ≤ s + d)
    exact one_le_mul_of_one_le_of_one_le hL1 hsd1
  have hlog_Lsd_nn : 0 ≤ Real.log ((L : ℝ) * (s + d)) := Real.log_nonneg hLsd_ge1
  calc (Nat.floor (40 * (L : ℝ) * (EDCNN.freeParamCount L s d : ℝ) *
        Real.log (EDCNN.neuronCount L s d : ℝ)) : ℝ)
      ≤ 40 * (L : ℝ) * (EDCNN.freeParamCount L s d : ℝ) *
          Real.log (EDCNN.neuronCount L s d : ℝ) := hfloor
    _ ≤ 40 * (L : ℝ) * (3 * (L : ℝ) * ((L : ℝ) * s + d)) *
          (3 * Real.log ((L : ℝ) * (s + d))) := by gcongr
    _ = 360 * (L : ℝ) ^ 2 * ((L : ℝ) * s + d) * Real.log ((L : ℝ) * (s + d)) := by ring

private lemma edcnn_clip_covering_real_bound {d L s m : ℕ} (hd : 1 ≤ d) (hL : 1 ≤ L) (hs : 1 ≤ s)
    {M ε : ℝ} (hM : 0 < M) (hε : 0 < ε) (hεM : ε ≤ M / 2) :
    let ℱ := ProbabilityTheory.clipClass M (EDCNN.hypothesisSpace d L s)
    let E : ℝ := 3601 * (L : ℝ) ^ 2 * ((L : ℝ) * s + d) *
      Real.log ((L : ℝ) * (s + d)) * Real.log (M / ε)
    (∀ x : Fin m → EuclideanSpace ℝ (Fin d),
      ProbabilityTheory.empiricalLpCoveringNumber 1 ε ℱ x ≤ (Nat.floor (Real.exp E) : ℕ∞)) ∧
    (⨆ x : Fin m → EuclideanSpace ℝ (Fin d),
      ProbabilityTheory.empiricalLpCoveringNumber 1 ε ℱ x) ≠ ⊤ ∧
    (1 : ℝ) ≤ ((⨆ x : Fin m → EuclideanSpace ℝ (Fin d),
      ProbabilityTheory.empiricalLpCoveringNumber 1 ε ℱ x).toNat : ℝ) ∧
    Real.log (((⨆ x : Fin m → EuclideanSpace ℝ (Fin d),
      ProbabilityTheory.empiricalLpCoveringNumber 1 ε ℱ x).toNat : ℝ)) ≤ E := by
  intro ℱ E
  let D_pdim : ℕ := Nat.floor (40 * (L : ℝ) * (EDCNN.freeParamCount L s d : ℝ) *
    Real.log (EDCNN.neuronCount L s d : ℝ))
  have hpdim : ProbabilityTheory.HasPseudoDimLe ℱ D_pdim :=
    clipClass_edcnn_hasPseudoDimLe hd hL hM.le
  have hmeas : ∀ f ∈ ℱ, Measurable f := fun f hf ↦ measurable_of_mem_clipClass_edcnn hf
  have hbdd : ∀ f ∈ ℱ, ∀ z, |f z| ≤ M := fun f hf z ↦
    ProbabilityTheory.abs_le_of_mem_clipClass hM.le hf z
  let u : ℝ := M / ε
  have hu_ge2 : 2 ≤ u := (le_div_iff₀ hε).mpr (by linarith)
  have hu_pos : 0 < u := by linarith
  have hlog_u_nn : 0 ≤ Real.log u := Real.log_nonneg (by linarith)
  let y : ℝ := 4 * Real.exp 1 * M / ε
  have hy_eq : y = 4 * Real.exp 1 * u := by dsimp [y, u]; ring
  have hy_pos : 0 < y := by positivity
  have hexp_ge2 : (2 : ℝ) ≤ Real.exp 1 := by linarith [Real.add_one_le_exp (1 : ℝ)]
  have hy_gt_exp : Real.exp 1 < y := by
    have h1 : Real.exp 1 < 4 * Real.exp 1 * 2 := by nlinarith [Real.exp_pos 1]
    have h2 : 4 * Real.exp 1 * 2 ≤ 4 * Real.exp 1 * u := by gcongr
    linarith [hy_eq]
  have hlog_y_gt1 : 1 < Real.log y := by
    simpa [Real.log_exp] using Real.log_lt_log (Real.exp_pos 1) hy_gt_exp
  have hlog_y_le_y : Real.log y ≤ y := by
    linarith [Real.log_le_sub_one_of_pos hy_pos]
  have hy_le_u5 : y ≤ u ^ 5 := by
    have h4e_lt16 : 4 * Real.exp 1 < 16 := by linarith [Real.exp_one_lt_d9]
    have h16_le : (16 : ℝ) ≤ u ^ 4 := by
      have : (2 : ℝ) ^ 4 ≤ u ^ 4 := by gcongr
      norm_num at this
      exact this
    calc y = (4 * Real.exp 1) * u := hy_eq
      _ ≤ u ^ 4 * u := by gcongr; linarith
      _ = u ^ 5 := by ring
  have hylog_ge1 : 1 ≤ y * Real.log y := by
    have hy_gt1 : 1 ≤ y := by linarith [Real.add_one_le_exp (1 : ℝ)]
    exact one_le_mul_of_one_le_of_one_le hy_gt1 hlog_y_gt1.le
  have hylog_le_u10 : y * Real.log y ≤ u ^ 10 := by
    calc y * Real.log y ≤ y * y := by gcongr
      _ = y ^ 2 := by ring
      _ ≤ (u ^ 5) ^ 2 := by gcongr
      _ = u ^ 10 := by ring
  have hB_le_pow : 2 * (y * Real.log y) ^ D_pdim ≤ u ^ (10 * D_pdim + 1) := by
    calc 2 * (y * Real.log y) ^ D_pdim
        ≤ u * (u ^ 10) ^ D_pdim := by gcongr
      _ = u * u ^ (10 * D_pdim) := by rw [← pow_mul]
      _ = u ^ (10 * D_pdim + 1) := by rw [pow_succ']
  have hL2_ge1 : (1 : ℝ) ≤ (L : ℝ) ^ 2 := by
    have hL1 : (1 : ℝ) ≤ (L : ℝ) := by exact_mod_cast hL
    exact one_le_pow₀ hL1
  have hLsd_ge2 : (2 : ℝ) ≤ (L : ℝ) * s + d := by
    have h1 : (2 : ℕ) ≤ L * s + d := by nlinarith
    exact_mod_cast h1
  have hlog_Lsd_gt : (1 : ℝ) / 2 < Real.log ((L : ℝ) * (s + d)) := by
    have h2_le : (2 : ℝ) ≤ (L : ℝ) * (s + d) := by
      have h1 : (2 : ℕ) ≤ L * (s + d) := by nlinarith
      exact_mod_cast h1
    exact log_two_gt_half.trans_le (Real.log_le_log (by norm_num) h2_le)
  have h1_le_prod : 1 ≤ (L : ℝ) ^ 2 * ((L : ℝ) * s + d) * Real.log ((L : ℝ) * (s + d)) := by
    have h12 : (2 : ℝ) ≤ (L : ℝ) ^ 2 * ((L : ℝ) * s + d) := by nlinarith
    nlinarith [hlog_Lsd_gt]
  have hcoef_le : ((10 * D_pdim + 1 : ℕ) : ℝ) ≤
      3601 * (L : ℝ) ^ 2 * ((L : ℝ) * s + d) * Real.log ((L : ℝ) * (s + d)) := by
    have hpdim_le := edcnn_pdim_floor_le hd hL hs
    push_cast
    linarith
  have hpow_le_exp : u ^ (10 * D_pdim + 1) ≤ Real.exp E := by
    have hlog_pow : Real.log (u ^ (10 * D_pdim + 1)) ≤ E := by
      rw [Real.log_pow]
      have h1 := mul_le_mul_of_nonneg_right hcoef_le hlog_u_nn
      simpa [E, u, mul_assoc] using h1
    calc u ^ (10 * D_pdim + 1) = Real.exp (Real.log (u ^ (10 * D_pdim + 1))) :=
          (Real.exp_log (pow_pos hu_pos _)).symm
      _ ≤ Real.exp E := Real.exp_le_exp.mpr hlog_pow
  have hcov_x : ∀ x : Fin m → EuclideanSpace ℝ (Fin d),
      ProbabilityTheory.empiricalLpCoveringNumber 1 ε ℱ x ≤ (Nat.floor (Real.exp E) : ℕ∞) := by
    intro x
    obtain ⟨hne_x, hle_x⟩ :=
      hpdim.empiricalLpCoveringNumber_one_le hM hε (by linarith) hmeas hbdd x
    have hreal_x : ((ProbabilityTheory.empiricalLpCoveringNumber 1 ε ℱ x).toNat : ℝ) ≤
        Real.exp E := hle_x.trans (hB_le_pow.trans hpow_le_exp)
    have hnat_x : (ProbabilityTheory.empiricalLpCoveringNumber 1 ε ℱ x).toNat ≤
        Nat.floor (Real.exp E) := Nat.le_floor hreal_x
    calc ProbabilityTheory.empiricalLpCoveringNumber 1 ε ℱ x
        = ((ProbabilityTheory.empiricalLpCoveringNumber 1 ε ℱ x).toNat : ℕ∞) :=
          (ENat.natCast_toNat hne_x).symm
      _ ≤ (Nat.floor (Real.exp E) : ℕ∞) := Nat.cast_le.mpr hnat_x
  have hsup_le : (⨆ x : Fin m → EuclideanSpace ℝ (Fin d),
      ProbabilityTheory.empiricalLpCoveringNumber 1 ε ℱ x) ≤ (Nat.floor (Real.exp E) : ℕ∞) :=
    iSup_le hcov_x
  have hsup_ne_top : (⨆ x : Fin m → EuclideanSpace ℝ (Fin d),
      ProbabilityTheory.empiricalLpCoveringNumber 1 ε ℱ x) ≠ ⊤ :=
    ne_top_of_le_ne_top (ENat.natCast_ne_top _) hsup_le
  have hne_ℱ : ℱ.Nonempty := ⟨0, zero_mem_clipClass_edcnn hM.le⟩
  have hpos_x0 : 0 < ProbabilityTheory.empiricalLpCoveringNumber 1 ε ℱ
      (fun _ : Fin m ↦ (0 : EuclideanSpace ℝ (Fin d))) :=
    (ProbabilityTheory.empiricalLpCoveringNumber_pos_iff (m := m) 1 ε ℱ
      (fun _ : Fin m ↦ (0 : EuclideanSpace ℝ (Fin d)))).mpr hne_ℱ
  have hone_le_sup : (1 : ℕ∞) ≤ ⨆ x : Fin m → EuclideanSpace ℝ (Fin d),
      ProbabilityTheory.empiricalLpCoveringNumber 1 ε ℱ x :=
    (Order.one_le_iff_pos.mpr hpos_x0).trans
      (le_iSup _ (fun _ : Fin m ↦ (0 : EuclideanSpace ℝ (Fin d))))
  have hone_le_toNat : (1 : ℝ) ≤ ((⨆ x : Fin m → EuclideanSpace ℝ (Fin d),
      ProbabilityTheory.empiricalLpCoveringNumber 1 ε ℱ x).toNat : ℝ) := by
    have h1 : (1 : ℕ∞) ≤ ((⨆ x : Fin m → EuclideanSpace ℝ (Fin d),
        ProbabilityTheory.empiricalLpCoveringNumber 1 ε ℱ x).toNat : ℕ∞) := by
      rwa [ENat.natCast_toNat hsup_ne_top]
    exact_mod_cast (Nat.cast_le.mp h1)
  have hsup_real_le : ((⨆ x : Fin m → EuclideanSpace ℝ (Fin d),
      ProbabilityTheory.empiricalLpCoveringNumber 1 ε ℱ x).toNat : ℝ) ≤ Real.exp E := by
    have h1 : ((⨆ x : Fin m → EuclideanSpace ℝ (Fin d),
        ProbabilityTheory.empiricalLpCoveringNumber 1 ε ℱ x).toNat : ℕ∞) ≤
        (Nat.floor (Real.exp E) : ℕ∞) := by
      rwa [ENat.natCast_toNat hsup_ne_top]
    have h2 : (⨆ x : Fin m → EuclideanSpace ℝ (Fin d),
        ProbabilityTheory.empiricalLpCoveringNumber 1 ε ℱ x).toNat ≤ Nat.floor (Real.exp E) :=
      Nat.cast_le.mp h1
    exact ((Nat.cast_le (α := ℝ)).mpr h2).trans (Nat.floor_le (Real.exp_pos E).le)
  have hlog_sup_le : Real.log (((⨆ x : Fin m → EuclideanSpace ℝ (Fin d),
      ProbabilityTheory.empiricalLpCoveringNumber 1 ε ℱ x).toNat : ℝ)) ≤ E := by
    have h1 := Real.log_le_log (by linarith) hsup_real_le
    rwa [Real.log_exp] at h1
  exact ⟨hcov_x, hsup_ne_top, hone_le_toNat, hlog_sup_le⟩

/-- Explicit-constant empirical $L^1$ log-covering bound for `clipClass M (EDCNN.hypothesisSpace
d L s)` with constant $c^* = 8000$, valid for all $1 \le d, L, s$, $0 < M$, and
$0 < \varepsilon \le M / 2$. -/
theorem edcnn_clip_coveringNumber_le_const {d L s m : ℕ} (hd : 1 ≤ d) (hL : 1 ≤ L) (hs : 1 ≤ s)
    {M ε : ℝ} (hM : 0 < M) (hε : 0 < ε) (hεM : ε ≤ M / 2) :
    (⨆ x : Fin m → EuclideanSpace ℝ (Fin d),
      ProbabilityTheory.empiricalLpCoveringNumber 1 ε
        (ProbabilityTheory.clipClass M (ConvolutionalNetwork.EDCNN.hypothesisSpace d L s)) x) ≠ ⊤ ∧
    Real.logb 2 (((⨆ x : Fin m → EuclideanSpace ℝ (Fin d),
      ProbabilityTheory.empiricalLpCoveringNumber 1 ε
        (ProbabilityTheory.clipClass M (ConvolutionalNetwork.EDCNN.hypothesisSpace d L s))
        x).toNat : ℝ)) ≤
      8000 * (L : ℝ) ^ 2 * ((L : ℝ) * s + d) * Real.log ((L : ℝ) * (s + d)) * Real.log (M / ε) := by
  obtain ⟨_, hne_top, hone_le, hlog_le⟩ :=
    edcnn_clip_covering_real_bound (m := m) hd hL hs hM hε hεM
  refine ⟨hne_top, ?_⟩
  rw [← Real.log_div_log]
  have hlog_nn : 0 ≤ Real.log (((⨆ x : Fin m → EuclideanSpace ℝ (Fin d),
      ProbabilityTheory.empiricalLpCoveringNumber 1 ε
        (ProbabilityTheory.clipClass M (ConvolutionalNetwork.EDCNN.hypothesisSpace d L s))
        x).toNat : ℝ)) := Real.log_nonneg hone_le
  have hlog2_pos : 0 < Real.log 2 := by linarith [log_two_gt_half]
  have hdiv_le : Real.log (((⨆ x : Fin m → EuclideanSpace ℝ (Fin d),
      ProbabilityTheory.empiricalLpCoveringNumber 1 ε
        (ProbabilityTheory.clipClass M (ConvolutionalNetwork.EDCNN.hypothesisSpace d L s))
        x).toNat : ℝ)) / Real.log 2 ≤
      2 * Real.log (((⨆ x : Fin m → EuclideanSpace ℝ (Fin d),
        ProbabilityTheory.empiricalLpCoveringNumber 1 ε
          (ProbabilityTheory.clipClass M (ConvolutionalNetwork.EDCNN.hypothesisSpace d L s))
          x).toNat : ℝ)) := by
    rw [div_le_iff₀ hlog2_pos]
    nlinarith [log_two_gt_half]
  have hLsd_ge1 : (1 : ℝ) ≤ (L : ℝ) * (s + d) := by
    have hL1 : (1 : ℝ) ≤ L := by exact_mod_cast hL
    have hsd1 : (1 : ℝ) ≤ (s : ℝ) + d := by exact_mod_cast (by omega : 1 ≤ s + d)
    exact one_le_mul_of_one_le_of_one_le hL1 hsd1
  have hu_ge1 : 1 ≤ M / ε := (one_le_div hε).mpr (by linarith)
  have hprod_nn : 0 ≤ (L : ℝ) ^ 2 * ((L : ℝ) * s + d) * Real.log ((L : ℝ) * (s + d)) *
      Real.log (M / ε) :=
    mul_nonneg (mul_nonneg (mul_nonneg (sq_nonneg _) (by positivity))
      (Real.log_nonneg hLsd_ge1)) (Real.log_nonneg hu_ge1)
  calc Real.log (((⨆ x : Fin m → EuclideanSpace ℝ (Fin d),
        ProbabilityTheory.empiricalLpCoveringNumber 1 ε
          (ProbabilityTheory.clipClass M (ConvolutionalNetwork.EDCNN.hypothesisSpace d L s))
          x).toNat : ℝ)) / Real.log 2
      ≤ 2 * Real.log (((⨆ x : Fin m → EuclideanSpace ℝ (Fin d),
          ProbabilityTheory.empiricalLpCoveringNumber 1 ε
            (ProbabilityTheory.clipClass M (ConvolutionalNetwork.EDCNN.hypothesisSpace d L s))
            x).toNat : ℝ)) := hdiv_le
    _ ≤ 2 * (3601 * (L : ℝ) ^ 2 * ((L : ℝ) * s + d) * Real.log ((L : ℝ) * (s + d)) *
          Real.log (M / ε)) := by gcongr
    _ ≤ 8000 * (L : ℝ) ^ 2 * ((L : ℝ) * s + d) * Real.log ((L : ℝ) * (s + d)) *
          Real.log (M / ε) := by nlinarith

/-- Existence of an absolute constant $c^* > 0$ bounding the base-2 empirical $L^1$ log-covering
number of `clipClass M (EDCNN.hypothesisSpace d L s)` by
$c^* L^2 (L s + d) \log(L(s + d)) \log(M / \varepsilon)$ for all $1 \le d, L, s$, $0 < M$, and
$0 < \varepsilon \le M / 2$. -/
theorem edcnn_clip_coveringNumber_le :
    ∃ c_star : ℝ, 0 < c_star ∧ ∀ (d L s m : ℕ), 1 ≤ d → 1 ≤ L → 1 ≤ s →
      ∀ {M ε : ℝ}, 0 < M → 0 < ε → ε ≤ M / 2 →
        (⨆ x : Fin m → EuclideanSpace ℝ (Fin d),
          ProbabilityTheory.empiricalLpCoveringNumber 1 ε
            (ProbabilityTheory.clipClass M (ConvolutionalNetwork.EDCNN.hypothesisSpace d L s))
            x) ≠ ⊤ ∧
        Real.logb 2 (((⨆ x : Fin m → EuclideanSpace ℝ (Fin d),
          ProbabilityTheory.empiricalLpCoveringNumber 1 ε
            (ProbabilityTheory.clipClass M (ConvolutionalNetwork.EDCNN.hypothesisSpace d L s))
            x).toNat : ℝ)) ≤
          c_star * (L : ℝ) ^ 2 * ((L : ℝ) * s + d) *
            Real.log ((L : ℝ) * (s + d)) * Real.log (M / ε) :=
  ⟨8000, by norm_num, fun d L s m hd hL hs M ε hM hε hεM ↦
    edcnn_clip_coveringNumber_le_const hd hL hs hM hε hεM⟩

/-- Explicit exponential covering-number bound for `clipClass M (EDCNN.hypothesisSpace d L s)`
along any sample `x : Fin m → EuclideanSpace ℝ (Fin d)`, ready for direct substitution as the
cover-size bound $K$ in Pollard/Györfi concentration inequalities. -/
theorem edcnn_clip_empiricalLpCoveringNumber_le_exp {d L s m : ℕ}
    (hd : 1 ≤ d) (hL : 1 ≤ L) (hs : 1 ≤ s) {M ε : ℝ} (hM : 0 < M) (hε : 0 < ε) (hεM : ε ≤ M / 2)
    (x : Fin m → EuclideanSpace ℝ (Fin d)) :
    ProbabilityTheory.empiricalLpCoveringNumber 1 ε
        (ProbabilityTheory.clipClass M (ConvolutionalNetwork.EDCNN.hypothesisSpace d L s)) x ≤
      (Nat.floor (Real.exp (4000 * (L : ℝ) ^ 2 * ((L : ℝ) * s + d) *
        Real.log ((L : ℝ) * (s + d)) * Real.log (M / ε))) : ℕ∞) := by
  have hcov := (edcnn_clip_covering_real_bound (m := m) hd hL hs hM hε hεM).1 x
  have hLsd_ge1 : (1 : ℝ) ≤ (L : ℝ) * (s + d) := by
    have hL1 : (1 : ℝ) ≤ L := by exact_mod_cast hL
    have hsd1 : (1 : ℝ) ≤ (s : ℝ) + d := by exact_mod_cast (by omega : 1 ≤ s + d)
    exact one_le_mul_of_one_le_of_one_le hL1 hsd1
  have hu_ge1 : 1 ≤ M / ε := (one_le_div hε).mpr (by linarith)
  have hprod_nn : 0 ≤ (L : ℝ) ^ 2 * ((L : ℝ) * s + d) * Real.log ((L : ℝ) * (s + d)) *
      Real.log (M / ε) :=
    mul_nonneg (mul_nonneg (mul_nonneg (sq_nonneg _) (by positivity))
      (Real.log_nonneg hLsd_ge1)) (Real.log_nonneg hu_ge1)
  have hexp_le : Real.exp (3601 * (L : ℝ) ^ 2 * ((L : ℝ) * s + d) *
      Real.log ((L : ℝ) * (s + d)) * Real.log (M / ε)) ≤
      Real.exp (4000 * (L : ℝ) ^ 2 * ((L : ℝ) * s + d) *
        Real.log ((L : ℝ) * (s + d)) * Real.log (M / ε)) :=
    Real.exp_le_exp.mpr (by nlinarith)
  exact hcov.trans (Nat.cast_le.mpr (Nat.floor_mono hexp_le))

end EDCNNCovering

/-! ### 4. Non-Vacuity and Sharpness Witnesses -/

section Witnesses

private lemma two_le_empiricalLpCoveringNumber_const_pair {d L s : ℕ} (hL : 1 ≤ L)
    (hdim : 0 < d + L * s) {M ε : ℝ}
    {a b : ℝ} (ha : |a| ≤ M) (hb : |b| ≤ M) (hab : 2 * ε ≤ |a - b|) :
    (2 : ℕ∞) ≤ ProbabilityTheory.empiricalLpCoveringNumber 1 ε
      (ProbabilityTheory.clipClass M (EDCNN.hypothesisSpace d L s)) (fun _ : Fin 1 ↦ 0) := by
  classical
  let x₀ : Fin 1 → EuclideanSpace ℝ (Fin d) := fun _ ↦ 0
  let ℱ := ProbabilityTheory.clipClass M (EDCNN.hypothesisSpace d L s)
  let fa : EuclideanSpace ℝ (Fin d) → ℝ := fun _ ↦ a
  let fb : EuclideanSpace ℝ (Fin d) → ℝ := fun _ ↦ b
  have hfa_mem : fa ∈ ℱ := ProbabilityTheory.mem_clipClass_iff.mpr
    ⟨fa, EDCNN.const_mem_hypothesisSpace hL hdim a,
      funext fun _ ↦ Real.clipReal_eq_self_of_abs_le ha⟩
  have hfb_mem : fb ∈ ℱ := ProbabilityTheory.mem_clipClass_iff.mpr
    ⟨fb, EDCNN.const_mem_hypothesisSpace hL hdim b,
      funext fun _ ↦ Real.clipReal_eq_self_of_abs_le hb⟩
  rw [ProbabilityTheory.empiricalLpCoveringNumber_eq_internalLpCoveringNumber (by decide : 0 < 1),
    ProbabilityTheory.internalLpCoveringNumber_def]
  refine le_iInf₂ fun C hC_sub ↦ le_iInf fun hC_cov ↦ ?_
  obtain ⟨ga, hgaC, hda⟩ := hC_cov fa hfa_mem
  obtain ⟨gb, hgbC, hdb⟩ := hC_cov fb hfb_mem
  have hma : Measurable fa := measurable_const
  have hmb : Measurable fb := measurable_const
  have hmga : Measurable ga := measurable_of_mem_clipClass_edcnn (hC_sub hgaC)
  have hmgb : Measurable gb := measurable_of_mem_clipClass_edcnn (hC_sub hgbC)
  rw [ProbabilityTheory.lpDist_empiricalMeasureOfFintype 1 x₀ hma hmga] at hda
  rw [ProbabilityTheory.lpDist_empiricalMeasureOfFintype 1 x₀ hmb hmgb] at hdb
  simp only [Real.rpow_one, one_div, inv_one, Fintype.card_fin, Nat.cast_one, one_mul,
    Finset.univ_unique, Fin.default_eq_zero, Finset.sum_singleton, fa, fb] at hda hdb
  have hne : ga ≠ gb := fun heq ↦ by
    subst heq
    have htri : |a - b| ≤ |a - ga (x₀ 0)| + |b - ga (x₀ 0)| := by
      have hsub := abs_sub (a - ga (x₀ 0)) (b - ga (x₀ 0))
      simpa [sub_sub_sub_cancel_right] using hsub
    linarith
  have hcard : 2 ≤ C.card := Finset.one_lt_card.mpr ⟨ga, hgaC, gb, hgbC, hne⟩
  exact_mod_cast hcard

/-- Non-vacuity witness for `edcnn_clip_coveringNumber_le` and
`edcnn_clip_empiricalLpCoveringNumber_le_exp` at `d = 2, L = 1, s = 2, M = 1, ε = 1 / 4`,
establishing joint hypothesis consistency, finiteness, the explicit entropy upper bound, and a
nontrivial covering lower bound `(5 : ℕ∞) ≤ N₁` (hence `2 ≤ Real.logb 2 (N₁.toNat : ℝ)`). -/
theorem witness_edcnn_clip_coveringNumber_fin2 :
    let ℱ := ProbabilityTheory.clipClass (1 : ℝ)
      (ConvolutionalNetwork.EDCNN.hypothesisSpace 2 1 2)
    let N₁ : ℕ∞ := ⨆ x : Fin 1 → EuclideanSpace ℝ (Fin 2),
      ProbabilityTheory.empiricalLpCoveringNumber 1 (1 / 4 : ℝ) ℱ x
    N₁ ≠ ⊤ ∧ (5 : ℕ∞) ≤ N₁ ∧ 2 ≤ Real.logb 2 (N₁.toNat : ℝ) ∧
      Real.logb 2 (N₁.toNat : ℝ) ≤
        8000 * ((1 : ℕ) : ℝ) ^ 2 * (((1 : ℕ) : ℝ) * (2 : ℕ) + (2 : ℕ)) *
          Real.log (((1 : ℕ) : ℝ) * ((2 : ℕ) + (2 : ℕ))) * Real.log (1 / (1 / 4)) ∧
      ProbabilityTheory.empiricalLpCoveringNumber 1 (1 / 4 : ℝ) ℱ (fun _ : Fin 1 ↦ 0) ≤
        (Nat.floor (Real.exp (4000 * ((1 : ℕ) : ℝ) ^ 2 * (((1 : ℕ) : ℝ) * (2 : ℕ) + (2 : ℕ)) *
          Real.log (((1 : ℕ) : ℝ) * ((2 : ℕ) + (2 : ℕ))) * Real.log (1 / (1 / 4)))) : ℕ∞) := by
  classical
  dsimp only
  let ℱ := ProbabilityTheory.clipClass (1 : ℝ) (EDCNN.hypothesisSpace 2 1 2)
  let x₀ : Fin 1 → EuclideanSpace ℝ (Fin 2) := fun _ ↦ 0
  let N₁ : ℕ∞ := ⨆ x : Fin 1 → EuclideanSpace ℝ (Fin 2),
    ProbabilityTheory.empiricalLpCoveringNumber 1 (1 / 4 : ℝ) ℱ x
  obtain ⟨hne_top, hlog_ub⟩ :=
    edcnn_clip_coveringNumber_le_const (d := 2) (L := 1) (s := 2) (m := 1)
      (by omega) (by omega) (by omega) (M := 1) (ε := 1 / 4)
      one_pos (by norm_num) (by norm_num)
  have hexp_ub :=
    edcnn_clip_empiricalLpCoveringNumber_le_exp (d := 2) (L := 1) (s := 2) (m := 1)
      (by omega) (by omega) (by omega) (M := 1) (ε := 1 / 4)
      one_pos (by norm_num) (by norm_num) x₀
  have h5_le_x₀ : (5 : ℕ∞) ≤ ProbabilityTheory.empiricalLpCoveringNumber 1 (1 / 4 : ℝ) ℱ x₀ := by
    let f : Fin 5 → EuclideanSpace ℝ (Fin 2) → ℝ := fun k _ ↦ (-1 : ℝ) + (k.val : ℝ) / 2
    have hf_mem : ∀ k : Fin 5, f k ∈ ℱ := fun k ↦ by
      refine ProbabilityTheory.mem_clipClass_iff.mpr
        ⟨f k, EDCNN.const_mem_hypothesisSpace (by omega) (by omega) _, funext fun _ ↦ ?_⟩
      refine Real.clipReal_eq_self_of_abs_le ?_
      dsimp only [f]
      fin_cases k <;> norm_num
    rw [ProbabilityTheory.empiricalLpCoveringNumber_eq_internalLpCoveringNumber (by decide : 0 < 1),
      ProbabilityTheory.internalLpCoveringNumber_def]
    refine le_iInf₂ fun C hC_sub ↦ le_iInf fun hC_cov ↦ ?_
    have hpick : ∀ k : Fin 5, ∃ c ∈ C,
        ProbabilityTheory.lpDist 1
          (TauCeti.Probability.empiricalMeasureOfFintype x₀ : Measure _) (f k) c < 1 / 4 :=
      fun k ↦ hC_cov (f k) (hf_mem k)
    let φ : Fin 5 → C := fun k ↦ ⟨(hpick k).choose, (hpick k).choose_spec.1⟩
    have hφ_inj : Function.Injective φ := fun k₁ k₂ heq ↦ by
      by_contra hne
      let c := (φ k₁).1
      have h1 : ProbabilityTheory.lpDist 1
          (TauCeti.Probability.empiricalMeasureOfFintype x₀ : Measure _) (f k₁) c < 1 / 4 :=
        (hpick k₁).choose_spec.2
      have h2 : ProbabilityTheory.lpDist 1
          (TauCeti.Probability.empiricalMeasureOfFintype x₀ : Measure _) (f k₂) c < 1 / 4 := by
        have h2' := (hpick k₂).choose_spec.2
        rwa [show (hpick k₂).choose = c from congrArg Subtype.val heq.symm] at h2'
      have hm1 : Measurable (f k₁) := measurable_const
      have hm2 : Measurable (f k₂) := measurable_const
      have hmc : Measurable c := measurable_of_mem_clipClass_edcnn (hC_sub (φ k₁).2)
      rw [ProbabilityTheory.lpDist_empiricalMeasureOfFintype 1 x₀ hm1 hmc] at h1
      rw [ProbabilityTheory.lpDist_empiricalMeasureOfFintype 1 x₀ hm2 hmc] at h2
      simp only [Real.rpow_one, one_div, inv_one, Fintype.card_fin, Nat.cast_one, one_mul,
        Finset.univ_unique, Fin.default_eq_zero, Finset.sum_singleton, f] at h1 h2
      have htri : |((-1 : ℝ) + (k₁.val : ℝ) / 2) - ((-1 : ℝ) + (k₂.val : ℝ) / 2)| ≤
          |(-1 : ℝ) + (k₁.val : ℝ) / 2 - c (x₀ 0)| + |(-1 : ℝ) + (k₂.val : ℝ) / 2 - c (x₀ 0)| := by
        have hs := abs_sub ((-1 : ℝ) + (k₁.val : ℝ) / 2 - c (x₀ 0))
          ((-1 : ℝ) + (k₂.val : ℝ) / 2 - c (x₀ 0))
        simpa [sub_sub_sub_cancel_right] using hs
      have hgap : (1 : ℝ) / 2 ≤
          |((-1 : ℝ) + (k₁.val : ℝ) / 2) - ((-1 : ℝ) + (k₂.val : ℝ) / 2)| := by
        fin_cases k₁ <;> fin_cases k₂ <;> first | exact absurd rfl hne | norm_num
      linarith
    have hcard : 5 ≤ C.card := by
      simpa using Fintype.card_le_of_injective φ hφ_inj
    exact_mod_cast hcard
  have h5_le_N₁ : (5 : ℕ∞) ≤ N₁ := h5_le_x₀.trans (le_iSup _ x₀)
  have h4_le_toNat : (4 : ℝ) ≤ (N₁.toNat : ℝ) := by
    have h1 : (5 : ℕ∞) ≤ (N₁.toNat : ℕ∞) := by rwa [ENat.natCast_toNat hne_top]
    have h2 : 5 ≤ N₁.toNat := Nat.cast_le.mp h1
    exact_mod_cast (by omega : 4 ≤ N₁.toNat)
  have hlog2_ge : 2 ≤ Real.logb 2 (N₁.toNat : ℝ) := by
    rw [← Real.log_div_log]
    have hlog2_pos : 0 < Real.log 2 := by linarith [log_two_gt_half]
    rw [le_div_iff₀ hlog2_pos]
    have hlog_4 : Real.log ((2 : ℝ) ^ 2) ≤ Real.log (N₁.toNat : ℝ) :=
      Real.log_le_log (by norm_num) (by linarith)
    rw [Real.log_pow, Nat.cast_ofNat] at hlog_4
    linarith
  exact ⟨hne_top, h5_le_N₁, hlog2_ge, hlog_ub, hexp_ub⟩

/-- Erratum witness for `` (line 804): for every $\varepsilon > 0$,
the literal printed upper bound $N(\varepsilon, \mathcal{V}, L^1(\nu)) \le M(2\varepsilon,
\mathcal{V}, L^1(\nu))$ fails on a two-point constant class in $L^1(\delta_0)$. -/
theorem witness_not_internalLpCoveringNumber_le_two_mul {ε : ℝ} (hε : 0 < ε) :
    let ν : Measure ℝ := Measure.dirac 0
    let V : Set (ℝ → ℝ) := {(fun _ : ℝ ↦ (0 : ℝ)), (fun _ : ℝ ↦ (3 / 2 : ℝ) * ε)}
    IsProbabilityMeasure ν ∧ (∀ f ∈ V, MemLp f (ENNReal.ofReal 1) ν) ∧
      ¬ ProbabilityTheory.internalLpCoveringNumber 1 ν ε V ≤
        ProbabilityTheory.lpPackingNumber 1 ν (2 * ε) V := by
  intro ν V
  have hprob : IsProbabilityMeasure ν := inferInstance
  have hmem : ∀ f ∈ V, MemLp f (ENNReal.ofReal 1) ν := by
    rintro f (rfl | rfl) <;> exact memLp_const _
  have hcov := ProbabilityTheory.internalLpCoveringNumber_two_point_witness ν hε
  have hpack := ProbabilityTheory.lpPackingNumber_two_mul_two_point_witness ν hε
  refine ⟨hprob, hmem, ?_⟩
  rw [hcov, hpack]
  decide

/-- Erratum witness for `` at $\varepsilon = M$: when
$\varepsilon = M = 1$, the right-hand side vanishes because $\log(M / \varepsilon) = \log 1 = 0$,
whereas the empirical covering number is at least $2$ (`Real.logb 2 ≥ 1`), refuting any bound of
the form `≤ c_star * ... * Real.log (M / ε)` at $\varepsilon = M$. -/
theorem witness_not_edcnn_clip_coveringNumber_at_M (c_star : ℝ) :
    let N₁ := ⨆ x : Fin 1 → EuclideanSpace ℝ (Fin 2),
      ProbabilityTheory.empiricalLpCoveringNumber 1 (1 : ℝ)
        (ProbabilityTheory.clipClass 1 (EDCNN.hypothesisSpace 2 1 2)) x
    (2 : ℕ∞) ≤ N₁ ∧ ¬ Real.logb 2 (N₁.toNat : ℝ) ≤
      c_star * ((1 : ℕ) : ℝ) ^ 2 * (((1 : ℕ) : ℝ) * (2 : ℕ) + (2 : ℕ)) *
        Real.log (((1 : ℕ) : ℝ) * ((2 : ℕ) + (2 : ℕ))) * Real.log ((1 : ℝ) / 1) := by
  dsimp only
  let ℱ := ProbabilityTheory.clipClass (1 : ℝ) (EDCNN.hypothesisSpace 2 1 2)
  let N₁ := ⨆ x : Fin 1 → EuclideanSpace ℝ (Fin 2),
    ProbabilityTheory.empiricalLpCoveringNumber 1 (1 : ℝ) ℱ x
  have h2_le_x₀ : (2 : ℕ∞) ≤ ProbabilityTheory.empiricalLpCoveringNumber 1 (1 : ℝ) ℱ
      (fun _ : Fin 1 ↦ 0) :=
    two_le_empiricalLpCoveringNumber_const_pair (d := 2) (L := 1) (s := 2)
      (by omega) (by omega) (a := -1) (b := 1)
      (by norm_num) (by norm_num) (by norm_num)
  have h2_le_N₁ : (2 : ℕ∞) ≤ N₁ := h2_le_x₀.trans (le_iSup _ (fun _ : Fin 1 ↦ 0))
  have hne_top : N₁ ≠ ⊤ := by
    have hcov_le : N₁ ≤ ⨆ x : Fin 1 → EuclideanSpace ℝ (Fin 2),
        ProbabilityTheory.empiricalLpCoveringNumber 1 (1 / 4 : ℝ) ℱ x :=
      iSup_mono fun x ↦ ProbabilityTheory.empiricalLpCoveringNumber_anti_eps 1 (by norm_num) ℱ x
    exact ne_top_of_le_ne_top witness_edcnn_clip_coveringNumber_fin2.1 hcov_le
  have h1_le_log : 1 ≤ Real.logb 2 (N₁.toNat : ℝ) := by
    have h1 : (2 : ℕ∞) ≤ (N₁.toNat : ℕ∞) := by rwa [ENat.natCast_toNat hne_top]
    have h2 : (2 : ℝ) ≤ (N₁.toNat : ℝ) := by exact_mod_cast (Nat.cast_le.mp h1)
    rw [← Real.log_div_log]
    have hlog2_pos : 0 < Real.log 2 := by linarith [log_two_gt_half]
    rw [le_div_iff₀ hlog2_pos, one_mul]
    exact Real.log_le_log (by norm_num) h2
  refine ⟨h2_le_N₁, ?_⟩
  simp only [div_self one_ne_zero, Real.log_one, mul_zero]
  linarith

/-- Sharpness witness for `1 ≤ s` in `edcnn_clip_coveringNumber_le`: at $d = 1, L = 1, s = 0$,
$\log(L(s + d)) = \log 1 = 0$ makes the right-hand side vanish, whereas the empirical covering
number is at least $2$ (`Real.logb 2 ≥ 1`). -/
theorem witness_not_edcnn_clip_coveringNumber_s_zero (c_star : ℝ) :
    let N₁ := ⨆ x : Fin 1 → EuclideanSpace ℝ (Fin 1),
      ProbabilityTheory.empiricalLpCoveringNumber 1 (1 / 4 : ℝ)
        (ProbabilityTheory.clipClass 1 (EDCNN.hypothesisSpace 1 1 0)) x
    (2 : ℕ∞) ≤ N₁ ∧ ¬ Real.logb 2 (N₁.toNat : ℝ) ≤
      c_star * ((1 : ℕ) : ℝ) ^ 2 * (((1 : ℕ) : ℝ) * (0 : ℕ) + (1 : ℕ)) *
        Real.log (((1 : ℕ) : ℝ) * ((0 : ℕ) + (1 : ℕ))) * Real.log (1 / (1 / 4)) := by
  dsimp only
  let ℱ := ProbabilityTheory.clipClass (1 : ℝ) (EDCNN.hypothesisSpace 1 1 0)
  let N₁ := ⨆ x : Fin 1 → EuclideanSpace ℝ (Fin 1),
    ProbabilityTheory.empiricalLpCoveringNumber 1 (1 / 4 : ℝ) ℱ x
  have h2_le_x₀ : (2 : ℕ∞) ≤ ProbabilityTheory.empiricalLpCoveringNumber 1 (1 / 4 : ℝ) ℱ
      (fun _ : Fin 1 ↦ 0) :=
    two_le_empiricalLpCoveringNumber_const_pair (d := 1) (L := 1) (s := 0)
      (by omega) (by omega) (a := -1) (b := 1)
      (by norm_num) (by norm_num) (by norm_num)
  have h2_le_N₁ : (2 : ℕ∞) ≤ N₁ := h2_le_x₀.trans (le_iSup _ (fun _ : Fin 1 ↦ 0))
  have hpdim : ProbabilityTheory.HasPseudoDimLe ℱ
      (Nat.floor (40 * ((1 : ℕ) : ℝ) * (EDCNN.freeParamCount 1 0 1 : ℝ) *
        Real.log (EDCNN.neuronCount 1 0 1 : ℝ))) :=
    clipClass_edcnn_hasPseudoDimLe (d := 1) (L := 1) (s := 0) (by omega) (by omega) zero_le_one
  have hne_top : N₁ ≠ ⊤ := by
    have hcov_x : ∀ x : Fin 1 → EuclideanSpace ℝ (Fin 1),
        ProbabilityTheory.empiricalLpCoveringNumber 1 (1 / 4 : ℝ) ℱ x ≤
          (Nat.floor (2 * (4 * Real.exp 1 * 1 / (1 / 4) *
            Real.log (4 * Real.exp 1 * 1 / (1 / 4))) ^
            Nat.floor (40 * ((1 : ℕ) : ℝ) * (EDCNN.freeParamCount 1 0 1 : ℝ) *
              Real.log (EDCNN.neuronCount 1 0 1 : ℝ))) : ℕ∞) := fun x ↦ by
      obtain ⟨hne_x, hle_x⟩ := hpdim.empiricalLpCoveringNumber_one_le one_pos
        (by norm_num : (0 : ℝ) < 1 / 4) (by norm_num)
        (fun f hf ↦ measurable_of_mem_clipClass_edcnn hf)
        (fun f hf z ↦ ProbabilityTheory.abs_le_of_mem_clipClass zero_le_one hf z) x
      calc ProbabilityTheory.empiricalLpCoveringNumber 1 (1 / 4 : ℝ) ℱ x
          = ((ProbabilityTheory.empiricalLpCoveringNumber 1 (1 / 4 : ℝ) ℱ x).toNat : ℕ∞) :=
            (ENat.natCast_toNat hne_x).symm
        _ ≤ _ := Nat.cast_le.mpr (Nat.le_floor hle_x)
    exact ne_top_of_le_ne_top (ENat.natCast_ne_top _) (iSup_le hcov_x)
  have h1_le_log : 1 ≤ Real.logb 2 (N₁.toNat : ℝ) := by
    have h1 : (2 : ℕ∞) ≤ (N₁.toNat : ℕ∞) := by rwa [ENat.natCast_toNat hne_top]
    have h2 : (2 : ℝ) ≤ (N₁.toNat : ℝ) := by exact_mod_cast (Nat.cast_le.mp h1)
    rw [← Real.log_div_log]
    have hlog2_pos : 0 < Real.log 2 := by linarith [log_two_gt_half]
    rw [le_div_iff₀ hlog2_pos, one_mul]
    exact Real.log_le_log (by norm_num) h2
  refine ⟨h2_le_N₁, ?_⟩
  norm_num
  linarith

end Witnesses

end

end Papers.arxiv_2106_12498
