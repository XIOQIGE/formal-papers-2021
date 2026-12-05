module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: A. R. Mirotin, "Hausdorff Operators on Some
   Spaces of Holomorphic Functions on the Unit Disc", arXiv:2101.05227,
   https://arxiv.org/abs/2101.05227. Original paper copyright (c) 2021 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.Complex.DiskSpace.Basic
public import PaperLib.Analysis.Complex.DiskSpace.HardyCompositionBounds
public import Papers.arxiv_2101_05227.Defs

import PaperLib.Analysis.Complex.DiskSpace.RadialDensity
import Mathlib.MeasureTheory.Integral.DominatedConvergence

/-!
# Boundedness and Identity Approximation of Disc Hausdorff Operators on $H^p(\mathbb{D})$

This module formalizes Theorem 3(1) and Theorem 5 from Section 2.3 and Section 3 of A. R. Mirotin,
*Hausdorff Operators on Some Spaces of Holomorphic Functions on the Unit Disc*
(`arXiv:2101.05227`).

## Main declarations

* `Papers.«arxiv-2101.05227».compOpHardy` and `Papers.«arxiv-2101.05227».norm_compOpHardy_le`:
  composition operators $f \mapsto f \circ \varphi_w$ on $H^p(\mathbb{D})$ ($1 \le p < \infty$) for
  $w \in \mathbb{D}$, satisfying
  $\|f \circ \varphi_w\|_{H^p} \le ((1 + |w|) / (1 - |w|))^{1/p} \|f\|_{H^p}$.
* `Papers.«arxiv-2101.05227».hausdorffOpHardy` and
  `Papers.«arxiv-2101.05227».norm_hausdorffOpHardy_le`: boundedness and operator norm estimate
  $\|\mathcal{H}_{K,\mu}\|_{H^p \to H^p} \le
  \int_{\mathbb{D}} |K(w)| ((1 + |w|) / (1 - |w|))^{1/p}\, d\mu(w)$
  for $K(w) / (1 - |w|)^{1/p} \in L^1(\mu)$ and $1 \le p < \infty$ (Theorem 3(1)).
* `Papers.«arxiv-2101.05227».approxHausdorffOpHardy`,
  `Papers.«arxiv-2101.05227».norm_approxHausdorffOpHardy_le_of_lt_third`, and
  `Papers.«arxiv-2101.05227».tendsto_approxHausdorffOpHardy`: uniform boundedness for
  $\varepsilon \in (0, 1/3)$ and identity approximation
  $\lim_{\varepsilon \to 0^+} \|\mathcal{H}_\varepsilon f - f\|_{H^p} = 0$
  for $K \in L^1(\mu)$ with $\int_{\mathbb{D}} K\, d\mu = 1$ (Theorem 5).

## Source correspondence

* `main.tex` (`arXiv:2101.05227`):
  - Composition bound in proof of Theorem 3(1) (`main.tex:330-332`): `compOpHardy`,
    `norm_compOpHardy_le`.
  - Theorem 3(1) (`main.tex:305-311`, proof `main.tex:323-385`): `hausdorffOpHardy`,
    `hausdorffOpHardy_apply_of_mem`, `norm_hausdorffOpHardy_le`.
  - Section 3 dilated operators (12) and Theorem 5 (`main.tex:487-496, 548-594`):
    `approxHausdorffOpHardy`, `norm_approxHausdorffOpHardy_le_of_lt_third`,
    `tendsto_approxHausdorffOpHardy`.
-/

public section

namespace Papers.arxiv_2101_05227

open Complex MeasureTheory Metric Set Filter
open scoped ENNReal Topology

/-! ### Composition with involutive Möbius automorphisms on $H^p(\mathbb{D})$ ($1 \le p < \infty$)
-/

/-- Composition operator $f \mapsto f \circ \varphi_w$ on $H^p(\mathbb{D})$ ($1 \le p < \infty$)
for $w \in \mathbb{D}$. -/
noncomputable def compOpHardy (p : ℝ) [Fact (1 ≤ p)] {w : ℂ} (hw : w ∈ ball (0 : ℂ) 1) :
    Complex.DiskHardySpace p →L[ℂ] Complex.DiskHardySpace p :=
  Complex.DiskHardySpace.compOp p
    (differentiableOn_diskInvolutiveMobius hw) (mapsTo_diskInvolutiveMobius hw)

/-- Definitional unfolding of `compOpHardy`. -/
theorem compOpHardy_def (p : ℝ) [Fact (1 ≤ p)] {w : ℂ} (hw : w ∈ ball (0 : ℂ) 1) :
    compOpHardy p hw = Complex.DiskHardySpace.compOp p
      (differentiableOn_diskInvolutiveMobius hw) (mapsTo_diskInvolutiveMobius hw) := by rfl

/-- Pointwise evaluation of `compOpHardy` inside the open unit disc $\mathbb{D}$. -/
@[simp]
theorem compOpHardy_apply_of_mem (p : ℝ) [Fact (1 ≤ p)] {w : ℂ} (hw : w ∈ ball (0 : ℂ) 1)
    (f : Complex.DiskHardySpace p) {z : ℂ} (hz : z ∈ ball (0 : ℂ) 1) :
    compOpHardy p hw f z = f (diskInvolutiveMobius w z) :=
  Complex.DiskHardySpace.compOp_apply_of_mem p
    (differentiableOn_diskInvolutiveMobius hw) (mapsTo_diskInvolutiveMobius hw) f hz

/-- `compOpHardy` vanishes outside the open unit disc $\mathbb{D}$. -/
@[simp]
theorem compOpHardy_apply_of_notMem (p : ℝ) [Fact (1 ≤ p)] {w : ℂ} (hw : w ∈ ball (0 : ℂ) 1)
    (f : Complex.DiskHardySpace p) {z : ℂ} (hz : z ∉ ball (0 : ℂ) 1) :
    compOpHardy p hw f z = 0 :=
  Complex.DiskHardySpace.compOp_apply_of_notMem p
    (differentiableOn_diskInvolutiveMobius hw) (mapsTo_diskInvolutiveMobius hw) f hz

/-- Operator norm bound
$\|f \circ \varphi_w\|_{H^p} \le ((1 + \|w\|) / (1 - \|w\|))^{1/p} \|f\|_{H^p}$
for $1 \le p < \infty$ and $w \in \mathbb{D}$ (`main.tex:330-332`). -/
theorem norm_compOpHardy_le (p : ℝ) [Fact (1 ≤ p)] {w : ℂ} (hw : w ∈ ball (0 : ℂ) 1) :
    ‖compOpHardy p hw‖ ≤ ((1 + ‖w‖) / (1 - ‖w‖)) ^ (1 / p) := by
  simpa [compOpHardy, diskInvolutiveMobius_apply_zero] using
    Complex.DiskHardySpace.norm_compOp_le p
      (differentiableOn_diskInvolutiveMobius hw) (mapsTo_diskInvolutiveMobius hw)

/-- Uniform operator norm bound for `compOpHardy` on a closed subdisc $\overline{D(0, r)}$
($r < 1$). -/
theorem norm_compOpHardy_le_of_mem_closedBall (p : ℝ) [Fact (1 ≤ p)] {r : ℝ}
    (hr1 : r < 1) {w : ℂ} (hw : w ∈ closedBall (0 : ℂ) r) :
    ‖compOpHardy p (closedBall_subset_ball hr1 hw)‖ ≤ ((1 + r) / (1 - r)) ^ (1 / p) := by
  have hp : 0 < p := lt_of_lt_of_le zero_lt_one Fact.out
  have hw_norm : ‖w‖ ≤ r := mem_closedBall_zero_iff.mp hw
  have hw0 : 0 ≤ ‖w‖ := norm_nonneg w
  have hnum0 : 0 ≤ 1 + r := by linarith [norm_nonneg w]
  have hden_pos : 0 < 1 - r := by linarith
  have hdiv : (1 + ‖w‖) / (1 - ‖w‖) ≤ (1 + r) / (1 - r) :=
    div_le_div₀ hnum0 (by linarith) hden_pos (by linarith)
  have hdiv_nonneg : 0 ≤ (1 + ‖w‖) / (1 - ‖w‖) :=
    div_nonneg (by linarith [norm_nonneg w]) (by linarith)
  exact (norm_compOpHardy_le p (closedBall_subset_ball hr1 hw)).trans
    (Real.rpow_le_rpow hdiv_nonneg hdiv (by positivity))

/-! ### Strong continuity of $w \mapsto f \circ \varphi_w$ on $\mathbb{D}$ -/

private noncomputable def compOpHardyAux (p : ℝ) [Fact (1 ≤ p)] (w : ℂ) :
    Complex.DiskHardySpace p →L[ℂ] Complex.DiskHardySpace p := by
  classical exact if hw : w ∈ ball (0 : ℂ) 1 then compOpHardy p hw else 0

private lemma compOpHardyAux_eq_of_mem (p : ℝ) [Fact (1 ≤ p)] {w : ℂ}
    (hw : w ∈ ball (0 : ℂ) 1) :
    compOpHardyAux p w = compOpHardy p hw := by
  dsimp [compOpHardyAux]
  split_ifs
  rfl

private lemma norm_pow_sub_pow_le {a b : ℂ} (ha : ‖a‖ ≤ 1) (hb : ‖b‖ ≤ 1) (k : ℕ) :
    ‖a ^ k - b ^ k‖ ≤ (k : ℝ) * ‖a - b‖ := by
  induction k with
  | zero => simp
  | succ k ih =>
    have hsplit : a ^ (k + 1) - b ^ (k + 1) = a ^ k * (a - b) + (a ^ k - b ^ k) * b := by ring
    calc
      ‖a ^ (k + 1) - b ^ (k + 1)‖
        ≤ ‖a ^ k * (a - b)‖ + ‖(a ^ k - b ^ k) * b‖ := by
            rw [hsplit]
            exact norm_add_le _ _
      _ = ‖a‖ ^ k * ‖a - b‖ + ‖a ^ k - b ^ k‖ * ‖b‖ := by
            rw [norm_mul, norm_mul, norm_pow]
      _ ≤ 1 ^ k * ‖a - b‖ + ((k : ℝ) * ‖a - b‖) * 1 := by
            have ha_pow : ‖a‖ ^ k ≤ 1 ^ k := pow_le_pow_left₀ (norm_nonneg a) ha k
            exact add_le_add
              (mul_le_mul_of_nonneg_right ha_pow (norm_nonneg _))
              (mul_le_mul ih hb (norm_nonneg _) (by positivity))
      _ = ((k + 1 : ℕ) : ℝ) * ‖a - b‖ := by
            push_cast
            ring

private lemma norm_diskInvolutiveMobius_sub_le {r : ℝ} (hr1 : r < 1) {w₁ w₂ : ℂ}
    (hw₁ : w₁ ∈ closedBall (0 : ℂ) r) (hw₂ : w₂ ∈ closedBall (0 : ℂ) r)
    {z : ℂ} (hz : z ∈ ball (0 : ℂ) 1) :
    ‖diskInvolutiveMobius w₁ z - diskInvolutiveMobius w₂ z‖ ≤
      (4 / (1 - r) ^ 2) * ‖w₁ - w₂‖ := by
  have hw₁_ball : w₁ ∈ ball (0 : ℂ) 1 := closedBall_subset_ball hr1 hw₁
  have hw₂_ball : w₂ ∈ ball (0 : ℂ) 1 := closedBall_subset_ball hr1 hw₂
  have hz_closed : z ∈ closedBall (0 : ℂ) 1 := ball_subset_closedBall hz
  have hd₁ : 1 - starRingEnd ℂ w₁ * z ≠ 0 := one_sub_star_mul_ne_zero hw₁_ball hz_closed
  have hd₂ : 1 - starRingEnd ℂ w₂ * z ≠ 0 := one_sub_star_mul_ne_zero hw₂_ball hz_closed
  have hd₁' : 1 - z * starRingEnd ℂ w₁ ≠ 0 := by rwa [mul_comm]
  have hd₂' : 1 - z * starRingEnd ℂ w₂ ≠ 0 := by rwa [mul_comm]
  have halg : diskInvolutiveMobius w₁ z - diskInvolutiveMobius w₂ z =
      ((w₁ - w₂) * (1 - starRingEnd ℂ w₂ * z) +
        (w₂ - z) * (starRingEnd ℂ w₁ - starRingEnd ℂ w₂) * z) /
      ((1 - starRingEnd ℂ w₁ * z) * (1 - starRingEnd ℂ w₂ * z)) := by
    rw [diskInvolutiveMobius_apply, diskInvolutiveMobius_apply]
    field_simp [hd₁, hd₂, hd₁', hd₂']
    ring
  have hw₁_norm : ‖w₁‖ ≤ r := mem_closedBall_zero_iff.mp hw₁
  have hw₂_norm : ‖w₂‖ ≤ r := mem_closedBall_zero_iff.mp hw₂
  have hz_norm : ‖z‖ ≤ 1 := mem_closedBall_zero_iff.mp hz_closed
  have hnum1 : ‖(w₁ - w₂) * (1 - starRingEnd ℂ w₂ * z)‖ ≤ ‖w₁ - w₂‖ * 2 := by
    rw [norm_mul]
    have hfac : ‖1 - starRingEnd ℂ w₂ * z‖ ≤ 2 := by
      calc
        ‖1 - starRingEnd ℂ w₂ * z‖ ≤ ‖(1 : ℂ)‖ + ‖starRingEnd ℂ w₂ * z‖ := norm_sub_le _ _
        _ = 1 + ‖w₂‖ * ‖z‖ := by simp
        _ ≤ 1 + 1 * 1 := by nlinarith [norm_nonneg w₂, norm_nonneg z]
        _ = 2 := by norm_num
    exact mul_le_mul_of_nonneg_left hfac (norm_nonneg _)
  have hnum2 : ‖(w₂ - z) * (starRingEnd ℂ w₁ - starRingEnd ℂ w₂) * z‖ ≤ 2 * ‖w₁ - w₂‖ := by
    rw [norm_mul, norm_mul]
    have hwz : ‖w₂ - z‖ ≤ 2 := by
      calc
        ‖w₂ - z‖ ≤ ‖w₂‖ + ‖z‖ := norm_sub_le _ _
        _ ≤ 1 + 1 := by linarith
        _ = 2 := by norm_num
    have hstar : ‖starRingEnd ℂ w₁ - starRingEnd ℂ w₂‖ = ‖w₁ - w₂‖ := by
      rw [← map_sub, Complex.norm_conj]
    rw [hstar]
    calc
      ‖w₂ - z‖ * ‖w₁ - w₂‖ * ‖z‖ ≤ 2 * ‖w₁ - w₂‖ * 1 := by
        refine mul_le_mul ?_ hz_norm (norm_nonneg z) (by positivity)
        exact mul_le_mul_of_nonneg_right hwz (norm_nonneg _)
      _ = 2 * ‖w₁ - w₂‖ := by ring
  have hnum : ‖(w₁ - w₂) * (1 - starRingEnd ℂ w₂ * z) +
      (w₂ - z) * (starRingEnd ℂ w₁ - starRingEnd ℂ w₂) * z‖ ≤ 4 * ‖w₁ - w₂‖ := by
    calc
      ‖(w₁ - w₂) * (1 - starRingEnd ℂ w₂ * z) +
          (w₂ - z) * (starRingEnd ℂ w₁ - starRingEnd ℂ w₂) * z‖
        ≤ ‖(w₁ - w₂) * (1 - starRingEnd ℂ w₂ * z)‖ +
            ‖(w₂ - z) * (starRingEnd ℂ w₁ - starRingEnd ℂ w₂) * z‖ := norm_add_le _ _
      _ ≤ ‖w₁ - w₂‖ * 2 + 2 * ‖w₁ - w₂‖ := add_le_add hnum1 hnum2
      _ = 4 * ‖w₁ - w₂‖ := by ring
  have hden_pos : 0 < 1 - r := by linarith
  have hden1 : 1 - r ≤ ‖1 - starRingEnd ℂ w₁ * z‖ := by
    have h1 := norm_one_sub_star_mul_ge w₁ z
    nlinarith [norm_nonneg w₁, norm_nonneg z]
  have hden2 : 1 - r ≤ ‖1 - starRingEnd ℂ w₂ * z‖ := by
    have h2 := norm_one_sub_star_mul_ge w₂ z
    nlinarith [norm_nonneg w₂, norm_nonneg z]
  have hden : (1 - r) ^ 2 ≤ ‖(1 - starRingEnd ℂ w₁ * z) * (1 - starRingEnd ℂ w₂ * z)‖ := by
    rw [norm_mul, sq]
    exact mul_le_mul hden1 hden2 hden_pos.le (norm_nonneg _)
  rw [halg, norm_div]
  calc
    ‖(w₁ - w₂) * (1 - starRingEnd ℂ w₂ * z) +
        (w₂ - z) * (starRingEnd ℂ w₁ - starRingEnd ℂ w₂) * z‖ /
      ‖(1 - starRingEnd ℂ w₁ * z) * (1 - starRingEnd ℂ w₂ * z)‖
      ≤ (4 * ‖w₁ - w₂‖) / (1 - r) ^ 2 :=
        div_le_div₀ (by positivity) hnum (sq_pos_of_pos hden_pos) hden
    _ = (4 / (1 - r) ^ 2) * ‖w₁ - w₂‖ := by ring

private lemma continuousOn_compOpHardyAux_monomial_closedBall (p : ℝ) [Fact (1 ≤ p)] {r : ℝ}
    (hr1 : r < 1) (k : ℕ) :
    ContinuousOn (fun w : ℂ ↦ compOpHardyAux p w (Complex.DiskHardySpace.monomial p k))
      (closedBall (0 : ℂ) r) := by
  let L : ℝ := (k : ℝ) * (4 / (1 - r) ^ 2)
  have hL : 0 ≤ L := by
    have hden : 0 < 1 - r := by linarith
    positivity
  rw [Metric.continuousOn_iff]
  intro w₀ hw₀ ε hε
  refine ⟨ε / (L + 1), by positivity, fun w hw hdist ↦ ?_⟩
  rw [dist_eq_norm] at hdist ⊢
  have hw₀_ball : w₀ ∈ ball (0 : ℂ) 1 := closedBall_subset_ball hr1 hw₀
  have hw_ball : w ∈ ball (0 : ℂ) 1 := closedBall_subset_ball hr1 hw
  rw [compOpHardyAux_eq_of_mem p hw_ball, compOpHardyAux_eq_of_mem p hw₀_ball]
  have hnorm_le :
      ‖compOpHardy p hw_ball (Complex.DiskHardySpace.monomial p k) -
        compOpHardy p hw₀_ball (Complex.DiskHardySpace.monomial p k)‖ ≤ L * ‖w - w₀‖ := by
    refine Complex.DiskHardySpace.norm_le_of_forall_apply_le _
      (mul_nonneg hL (norm_nonneg _)) fun z hz ↦ ?_
    rw [Complex.DiskHardySpace.sub_apply, compOpHardy_apply_of_mem p hw_ball _ hz,
      compOpHardy_apply_of_mem p hw₀_ball _ hz,
      Complex.DiskHardySpace.monomial_apply_of_mem k (mapsTo_diskInvolutiveMobius hw_ball hz),
      Complex.DiskHardySpace.monomial_apply_of_mem k (mapsTo_diskInvolutiveMobius hw₀_ball hz)]
    have ha : ‖diskInvolutiveMobius w z‖ ≤ 1 :=
      (mem_ball_zero_iff.mp (mapsTo_diskInvolutiveMobius hw_ball hz)).le
    have hb : ‖diskInvolutiveMobius w₀ z‖ ≤ 1 :=
      (mem_ball_zero_iff.mp (mapsTo_diskInvolutiveMobius hw₀_ball hz)).le
    calc
      ‖(diskInvolutiveMobius w z) ^ k - (diskInvolutiveMobius w₀ z) ^ k‖
        ≤ (k : ℝ) * ‖diskInvolutiveMobius w z - diskInvolutiveMobius w₀ z‖ :=
            norm_pow_sub_pow_le ha hb k
      _ ≤ (k : ℝ) * ((4 / (1 - r) ^ 2) * ‖w - w₀‖) :=
            mul_le_mul_of_nonneg_left
              (norm_diskInvolutiveMobius_sub_le hr1 hw hw₀ hz) (Nat.cast_nonneg k)
      _ = L * ‖w - w₀‖ := by dsimp [L]; ring
  calc
    ‖compOpHardy p hw_ball (Complex.DiskHardySpace.monomial p k) -
        compOpHardy p hw₀_ball (Complex.DiskHardySpace.monomial p k)‖
      ≤ L * ‖w - w₀‖ := hnorm_le
    _ ≤ L * (ε / (L + 1)) := mul_le_mul_of_nonneg_left hdist.le hL
    _ < (L + 1) * (ε / (L + 1)) := by nlinarith [show 0 < ε / (L + 1) by positivity]
    _ = ε := mul_div_cancel₀ ε (by linarith)

private lemma continuousOn_compOpHardyAux_closedBall (p : ℝ) [Fact (1 ≤ p)] {r : ℝ}
    (hr1 : r < 1) (f : Complex.DiskHardySpace p) :
    ContinuousOn (fun w : ℂ ↦ compOpHardyAux p w f) (closedBall (0 : ℂ) r) := by
  have hspan : ∀ g ∈ Submodule.span ℂ (Set.range (Complex.DiskHardySpace.monomial p)),
      ContinuousOn (fun w : ℂ ↦ compOpHardyAux p w g) (closedBall (0 : ℂ) r) := by
    intro g hg
    induction hg using Submodule.span_induction with
    | mem x hx =>
      rcases hx with ⟨k, rfl⟩
      exact continuousOn_compOpHardyAux_monomial_closedBall p hr1 k
    | zero =>
      simpa using
        (continuousOn_const : ContinuousOn (fun _ : ℂ ↦ (0 : Complex.DiskHardySpace p))
          (closedBall (0 : ℂ) r))
    | add x y _ _ hx hy =>
      simp only [map_add]
      exact hx.add hy
    | smul c x _ hx =>
      simp only [map_smul]
      exact hx.const_smul c
  rw [Metric.continuousOn_iff]
  intro w₀ hw₀ ε hε
  have hr0 : 0 ≤ r := (norm_nonneg w₀).trans (mem_closedBall_zero_iff.mp hw₀)
  let M : ℝ := ((1 + r) / (1 - r)) ^ (1 / p)
  have hM : 0 ≤ M := Real.rpow_nonneg (div_nonneg (by linarith) (by linarith)) _
  have hM1_pos : 0 < M + 1 := by linarith
  have h3M1_pos : 0 < 3 * (M + 1) := by linarith
  have hstep_pos : 0 < ε / (3 * (M + 1)) := div_pos hε h3M1_pos
  obtain ⟨h, hh_span, hdist_fh⟩ := Metric.mem_closure_iff.mp
    ((Complex.DiskHardySpace.dense_span_monomial p) f) (ε / (3 * (M + 1))) hstep_pos
  rw [dist_eq_norm] at hdist_fh
  obtain ⟨δ, hδ, hδ_cont⟩ := Metric.continuousOn_iff.mp (hspan h hh_span)
    w₀ hw₀ (ε / 3) (by linarith)
  refine ⟨δ, hδ, fun w hw hdist_w ↦ ?_⟩
  have hcont_h := hδ_cont w hw hdist_w
  rw [dist_eq_norm] at hcont_h
  have hw_ball : w ∈ ball (0 : ℂ) 1 := closedBall_subset_ball hr1 hw
  have hw₀_ball : w₀ ∈ ball (0 : ℂ) 1 := closedBall_subset_ball hr1 hw₀
  have hbound1 : ‖compOpHardyAux p w (f - h)‖ ≤ M * ‖f - h‖ := by
    rw [compOpHardyAux_eq_of_mem p hw_ball]
    exact (compOpHardy p hw_ball).le_of_opNorm_le
      (norm_compOpHardy_le_of_mem_closedBall p hr1 hw) (f - h)
  have hbound2 : ‖compOpHardyAux p w₀ (h - f)‖ ≤ M * ‖f - h‖ := by
    rw [compOpHardyAux_eq_of_mem p hw₀_ball, norm_sub_rev]
    exact (compOpHardy p hw₀_ball).le_of_opNorm_le
      (norm_compOpHardy_le_of_mem_closedBall p hr1 hw₀) (h - f)
  have hdecomp : compOpHardyAux p w f - compOpHardyAux p w₀ f =
      compOpHardyAux p w (f - h) + (compOpHardyAux p w h - compOpHardyAux p w₀ h) +
        compOpHardyAux p w₀ (h - f) := by
    simp only [map_sub]
    abel
  have hterm1 : M * ‖f - h‖ ≤ ε / 3 := by
    calc
      M * ‖f - h‖ ≤ (M + 1) * (ε / (3 * (M + 1))) :=
        mul_le_mul (by linarith) hdist_fh.le (norm_nonneg _) hM1_pos.le
      _ = ε / 3 := by
        field_simp [hM1_pos.ne']
  rw [dist_eq_norm]
  calc
    ‖compOpHardyAux p w f - compOpHardyAux p w₀ f‖
      ≤ ‖compOpHardyAux p w (f - h) + (compOpHardyAux p w h - compOpHardyAux p w₀ h)‖ +
          ‖compOpHardyAux p w₀ (h - f)‖ := by
          rw [hdecomp]
          exact norm_add_le _ _
    _ ≤ ‖compOpHardyAux p w (f - h)‖ + ‖compOpHardyAux p w h - compOpHardyAux p w₀ h‖ +
          ‖compOpHardyAux p w₀ (h - f)‖ := by
          gcongr
          exact norm_add_le _ _
    _ ≤ M * ‖f - h‖ + ‖compOpHardyAux p w h - compOpHardyAux p w₀ h‖ + M * ‖f - h‖ := by
          gcongr
    _ < ε / 3 + ε / 3 + ε / 3 := by linarith
    _ = ε := by ring

private lemma continuousOn_compOpHardyAux (p : ℝ) [Fact (1 ≤ p)] (f : Complex.DiskHardySpace p) :
    ContinuousOn (fun w : ℂ ↦ compOpHardyAux p w f) (ball (0 : ℂ) 1) := by
  intro w₀ hw₀
  rw [mem_ball_zero_iff] at hw₀
  let r : ℝ := (‖w₀‖ + 1) / 2
  have hr1 : r < 1 := by dsimp [r]; linarith
  have hw₀_r : w₀ ∈ ball (0 : ℂ) r := by
    rw [mem_ball_zero_iff]
    dsimp [r]
    linarith [norm_nonneg w₀]
  have hcont_r : ContinuousOn (fun w : ℂ ↦ compOpHardyAux p w f) (ball (0 : ℂ) r) :=
    (continuousOn_compOpHardyAux_closedBall p hr1 f).mono ball_subset_closedBall
  exact ((hcont_r w₀ hw₀_r).continuousAt (isOpen_ball.mem_nhds hw₀_r)).continuousWithinAt

/-! ### Theorem 3(1): Boundedness and norm estimate on $H^p(\mathbb{D})$ ($1 \le p < \infty$) -/

private lemma aestronglyMeasurable_kernel_of_integrableOn_hardy {p : ℝ} (hp0 : 0 < p)
    {K : ℂ → ℂ} {μ : Measure ℂ}
    (hK_int : IntegrableOn (fun w ↦ K w / (((1 - ‖w‖) ^ (1 / p) : ℝ) : ℂ))
      (ball (0 : ℂ) 1) μ) :
    AEStronglyMeasurable K (μ.restrict (ball (0 : ℂ) 1)) := by
  have hm_rpow : Continuous (fun w : ℂ ↦ (((1 - ‖w‖) ^ (1 / p) : ℝ) : ℂ)) :=
    Complex.continuous_ofReal.comp
      ((continuous_const.sub continuous_norm).rpow_const fun _ ↦ Or.inr (by positivity))
  refine (hK_int.aestronglyMeasurable.mul hm_rpow.aestronglyMeasurable).congr ?_
  filter_upwards [ae_restrict_mem measurableSet_ball] with w hw
  have hw_pos : 0 < (1 - ‖w‖) ^ (1 / p) :=
    Real.rpow_pos_of_pos (sub_pos.mpr (mem_ball_zero_iff.mp hw)) _
  exact div_mul_cancel₀ _ (Complex.ofReal_ne_zero.mpr hw_pos.ne')

private lemma integrableOn_kernel_hardyWeight (p : ℝ) [Fact (1 ≤ p)] {K : ℂ → ℂ} {μ : Measure ℂ}
    (hK_int : IntegrableOn (fun w ↦ K w / (((1 - ‖w‖) ^ (1 / p) : ℝ) : ℂ)) (ball (0 : ℂ) 1) μ) :
    IntegrableOn (fun w ↦ ‖K w‖ * ((1 + ‖w‖) / (1 - ‖w‖)) ^ (1 / p)) (ball (0 : ℂ) 1) μ := by
  have hp : 0 < p := lt_of_lt_of_le zero_lt_one Fact.out
  have hK_meas := aestronglyMeasurable_kernel_of_integrableOn_hardy hp hK_int
  have hmeas : AEStronglyMeasurable (fun w ↦ ‖K w‖ * ((1 + ‖w‖) / (1 - ‖w‖)) ^ (1 / p))
      (μ.restrict (ball (0 : ℂ) 1)) := by
    refine hK_meas.norm.mul ?_
    exact (((measurable_const.add continuous_norm.measurable).div
      (measurable_const.sub continuous_norm.measurable)).pow_const (1 / p)).aestronglyMeasurable
  refine (hK_int.norm.const_mul ((2 : ℝ) ^ (1 / p))).mono' hmeas ?_
  filter_upwards [ae_restrict_mem measurableSet_ball] with w hw
  rw [mem_ball_zero_iff] at hw
  have hw_nonneg : 0 ≤ ‖w‖ := norm_nonneg w
  have hden_pos : 0 < 1 - ‖w‖ := by linarith
  have hden_rpow_pos : 0 < (1 - ‖w‖) ^ (1 / p) := Real.rpow_pos_of_pos hden_pos _
  have hnorm_val : ‖‖K w‖ * ((1 + ‖w‖) / (1 - ‖w‖)) ^ (1 / p)‖ =
      ‖K w‖ * ((1 + ‖w‖) ^ (1 / p) / (1 - ‖w‖) ^ (1 / p)) := by
    rw [Real.norm_of_nonneg (by positivity), Real.div_rpow (by linarith) hden_pos.le]
  have hnum_le : (1 + ‖w‖) ^ (1 / p) ≤ (2 : ℝ) ^ (1 / p) :=
    Real.rpow_le_rpow (by linarith) (by linarith) (by positivity)
  have hrhs : (2 : ℝ) ^ (1 / p) * ‖K w / (((1 - ‖w‖) ^ (1 / p) : ℝ) : ℂ)‖ =
      ‖K w‖ * ((2 : ℝ) ^ (1 / p) / (1 - ‖w‖) ^ (1 / p)) := by
    rw [norm_div, Complex.norm_real, Real.norm_of_nonneg hden_rpow_pos.le]
    ring
  rw [hnorm_val, hrhs]
  exact mul_le_mul_of_nonneg_left
    (div_le_div_of_nonneg_right hnum_le hden_rpow_pos.le) (norm_nonneg _)

private lemma integrableOn_compOpHardy (p : ℝ) [Fact (1 ≤ p)] {K : ℂ → ℂ} {μ : Measure ℂ}
    (hK_int : IntegrableOn (fun w ↦ K w / (((1 - ‖w‖) ^ (1 / p) : ℝ) : ℂ)) (ball (0 : ℂ) 1) μ)
    (f : Complex.DiskHardySpace p) :
    IntegrableOn (fun w ↦ K w • compOpHardyAux p w f) (ball (0 : ℂ) 1) μ := by
  have hp : 0 < p := lt_of_lt_of_le zero_lt_one Fact.out
  have hK_meas := aestronglyMeasurable_kernel_of_integrableOn_hardy hp hK_int
  have hmeas : AEStronglyMeasurable (fun w ↦ K w • compOpHardyAux p w f)
      (μ.restrict (ball (0 : ℂ) 1)) :=
    hK_meas.smul ((continuousOn_compOpHardyAux p f).aestronglyMeasurable measurableSet_ball)
  refine ((integrableOn_kernel_hardyWeight p hK_int).mul_const ‖f‖).mono' hmeas ?_
  filter_upwards [ae_restrict_mem measurableSet_ball] with w hw
  rw [compOpHardyAux_eq_of_mem p hw, norm_smul]
  calc
    ‖K w‖ * ‖compOpHardy p hw f‖
      ≤ ‖K w‖ * (‖compOpHardy p hw‖ * ‖f‖) :=
          mul_le_mul_of_nonneg_left ((compOpHardy p hw).le_opNorm f) (norm_nonneg _)
    _ ≤ ‖K w‖ * (((1 + ‖w‖) / (1 - ‖w‖)) ^ (1 / p) * ‖f‖) :=
          mul_le_mul_of_nonneg_left
            (mul_le_mul_of_nonneg_right (norm_compOpHardy_le p hw) (norm_nonneg _))
            (norm_nonneg _)
    _ = ‖K w‖ * ((1 + ‖w‖) / (1 - ‖w‖)) ^ (1 / p) * ‖f‖ := by ring

private lemma norm_integral_compOpHardy_le (p : ℝ) [Fact (1 ≤ p)] {K : ℂ → ℂ} {μ : Measure ℂ}
    (hK_int : IntegrableOn (fun w ↦ K w / (((1 - ‖w‖) ^ (1 / p) : ℝ) : ℂ)) (ball (0 : ℂ) 1) μ)
    (f : Complex.DiskHardySpace p) :
    ‖∫ w in ball (0 : ℂ) 1, K w • compOpHardyAux p w f ∂μ‖ ≤
      (∫ w in ball (0 : ℂ) 1, ‖K w‖ * ((1 + ‖w‖) / (1 - ‖w‖)) ^ (1 / p) ∂μ) * ‖f‖ := by
  calc
    ‖∫ w in ball (0 : ℂ) 1, K w • compOpHardyAux p w f ∂μ‖
      ≤ ∫ w in ball (0 : ℂ) 1, ‖K w • compOpHardyAux p w f‖ ∂μ :=
          norm_integral_le_integral_norm _
    _ ≤ ∫ w in ball (0 : ℂ) 1,
          (‖K w‖ * ((1 + ‖w‖) / (1 - ‖w‖)) ^ (1 / p)) * ‖f‖ ∂μ := by
          refine setIntegral_mono_on (integrableOn_compOpHardy p hK_int f).norm
            ((integrableOn_kernel_hardyWeight p hK_int).mul_const ‖f‖)
            measurableSet_ball fun w hw ↦ ?_
          rw [compOpHardyAux_eq_of_mem p hw, norm_smul]
          calc
            ‖K w‖ * ‖compOpHardy p hw f‖
              ≤ ‖K w‖ * (‖compOpHardy p hw‖ * ‖f‖) :=
                  mul_le_mul_of_nonneg_left ((compOpHardy p hw).le_opNorm f) (norm_nonneg _)
            _ ≤ ‖K w‖ * (((1 + ‖w‖) / (1 - ‖w‖)) ^ (1 / p) * ‖f‖) :=
                  mul_le_mul_of_nonneg_left
                    (mul_le_mul_of_nonneg_right (norm_compOpHardy_le p hw) (norm_nonneg _))
                    (norm_nonneg _)
            _ = (‖K w‖ * ((1 + ‖w‖) / (1 - ‖w‖)) ^ (1 / p)) * ‖f‖ := by ring
    _ = (∫ w in ball (0 : ℂ) 1, ‖K w‖ * ((1 + ‖w‖) / (1 - ‖w‖)) ^ (1 / p) ∂μ) * ‖f‖ :=
          integral_mul_const _ _

private lemma bochner_integral_compOpHardy_apply (p : ℝ) [Fact (1 ≤ p)] {K : ℂ → ℂ} {μ : Measure ℂ}
    (hK_int : IntegrableOn (fun w ↦ K w / (((1 - ‖w‖) ^ (1 / p) : ℝ) : ℂ)) (ball (0 : ℂ) 1) μ)
    (f : Complex.DiskHardySpace p) {z : ℂ} (hz : z ∈ ball (0 : ℂ) 1) :
    (∫ w in ball (0 : ℂ) 1, K w • compOpHardyAux p w f ∂μ) z = hausdorffOpVal K μ f z := by
  have hev := bochner_integral_eval_of_continuous_eval
    (Complex.DiskHardySpace.evalCLM p z hz) (integrableOn_compOpHardy p hK_int f)
  simp only [Complex.DiskHardySpace.evalCLM_apply] at hev
  rw [hev, hausdorffOpVal_apply]
  refine setIntegral_congr_fun measurableSet_ball fun w hw ↦ ?_
  rw [compOpHardyAux_eq_of_mem p hw, Complex.DiskHardySpace.smul_apply,
    compOpHardy_apply_of_mem p hw f hz]

/-- The bounded linear disc Hausdorff operator $\mathcal{H}_{K,\mu}$ on $H^p(\mathbb{D})$
($1 \le p < \infty$) for $K(w) / (1 - |w|)^{1/p} \in L^1(\mu)$
(Theorem 3(1), `main.tex:305-311`). -/
noncomputable def hausdorffOpHardy (p : ℝ) [Fact (1 ≤ p)] {K : ℂ → ℂ} {μ : Measure ℂ}
    (hK_int : IntegrableOn (fun w ↦ K w / (((1 - ‖w‖) ^ (1 / p) : ℝ) : ℂ)) (ball (0 : ℂ) 1) μ) :
    Complex.DiskHardySpace p →L[ℂ] Complex.DiskHardySpace p :=
  LinearMap.mkContinuous
    { toFun := fun f ↦ ∫ w in ball (0 : ℂ) 1, K w • compOpHardyAux p w f ∂μ
      map_add' := fun f g ↦ by
        simp only [map_add, smul_add]
        exact integral_add (integrableOn_compOpHardy p hK_int f)
          (integrableOn_compOpHardy p hK_int g)
      map_smul' := fun c f ↦ by
        have hrew : (fun w ↦ K w • compOpHardyAux p w (c • f)) =
            fun w ↦ c • (K w • compOpHardyAux p w f) := by
          ext w
          rw [map_smul, smul_comm]
        rw [hrew, RingHom.id_apply, integral_smul] }
    (∫ w in ball (0 : ℂ) 1, ‖K w‖ * ((1 + ‖w‖) / (1 - ‖w‖)) ^ (1 / p) ∂μ)
    (norm_integral_compOpHardy_le p hK_int)

/-- Definitional unfolding of `hausdorffOpHardy` as a Bochner integral in $H^p(\mathbb{D})$. -/
theorem hausdorffOpHardy_def (p : ℝ) [Fact (1 ≤ p)] {K : ℂ → ℂ} {μ : Measure ℂ}
    (hK_int : IntegrableOn (fun w ↦ K w / (((1 - ‖w‖) ^ (1 / p) : ℝ) : ℂ)) (ball (0 : ℂ) 1) μ)
    (f : Complex.DiskHardySpace p) :
    hausdorffOpHardy p hK_int f =
      ∫ w in ball (0 : ℂ) 1,
        K w • (@dite _ (w ∈ ball (0 : ℂ) 1) (Classical.propDecidable _)
          (fun hw ↦ compOpHardy p hw f) (fun _ ↦ 0)) ∂μ := by
  change (∫ w in ball (0 : ℂ) 1, K w • compOpHardyAux p w f ∂μ) = _
  refine setIntegral_congr_fun measurableSet_ball fun w hw ↦ ?_
  rw [compOpHardyAux_eq_of_mem p hw]
  split_ifs
  rfl

/-- Pointwise evaluation of `hausdorffOpHardy` inside $\mathbb{D}$ agrees with `hausdorffOpVal`. -/
@[simp]
theorem hausdorffOpHardy_apply_of_mem (p : ℝ) [Fact (1 ≤ p)] {K : ℂ → ℂ} {μ : Measure ℂ}
    (hK_int : IntegrableOn (fun w ↦ K w / (((1 - ‖w‖) ^ (1 / p) : ℝ) : ℂ)) (ball (0 : ℂ) 1) μ)
    (f : Complex.DiskHardySpace p) {z : ℂ} (hz : z ∈ ball (0 : ℂ) 1) :
    hausdorffOpHardy p hK_int f z = hausdorffOpVal K μ f z :=
  bochner_integral_compOpHardy_apply p hK_int f hz

/-- `hausdorffOpHardy` vanishes outside the open unit disc $\mathbb{D}$. -/
@[simp]
theorem hausdorffOpHardy_apply_of_notMem (p : ℝ) [Fact (1 ≤ p)] {K : ℂ → ℂ} {μ : Measure ℂ}
    (hK_int : IntegrableOn (fun w ↦ K w / (((1 - ‖w‖) ^ (1 / p) : ℝ) : ℂ)) (ball (0 : ℂ) 1) μ)
    (f : Complex.DiskHardySpace p) {z : ℂ} (hz : z ∉ ball (0 : ℂ) 1) :
    hausdorffOpHardy p hK_int f z = 0 :=
  (hausdorffOpHardy p hK_int f).eq_zero_of_notMem hz

/-- Operator norm estimate for $\mathcal{H}_{K,\mu}$ on $H^p(\mathbb{D})$ ($1 \le p < \infty$)
(Theorem 3(1), `main.tex:308-311`). -/
theorem norm_hausdorffOpHardy_le (p : ℝ) [Fact (1 ≤ p)] {K : ℂ → ℂ} {μ : Measure ℂ}
    (hK_int : IntegrableOn (fun w ↦ K w / (((1 - ‖w‖) ^ (1 / p) : ℝ) : ℂ)) (ball (0 : ℂ) 1) μ) :
    ‖hausdorffOpHardy p hK_int‖ ≤
      ∫ w in ball (0 : ℂ) 1, ‖K w‖ * ((1 + ‖w‖) / (1 - ‖w‖)) ^ (1 / p) ∂μ := by
  refine ContinuousLinearMap.opNorm_le_bound _ ?_
    (norm_integral_compOpHardy_le p hK_int)
  refine setIntegral_nonneg measurableSet_ball fun w hw ↦ ?_
  rw [mem_ball_zero_iff] at hw
  have hden : 0 < 1 - ‖w‖ := by linarith
  positivity

/-! ### Theorem 5: Identity approximation by dilated Hausdorff operators on $H^p(\mathbb{D})$ -/

/-- Reflection operator $f^\triangle(z) = f(-z)$ on $H^p(\mathbb{D})$ ($1 \le p < \infty$)
(`main.tex:487`). -/
noncomputable def reflectOpHardy (p : ℝ) [Fact (1 ≤ p)] :
    Complex.DiskHardySpace p →L[ℂ] Complex.DiskHardySpace p :=
  Complex.DiskHardySpace.compOp p differentiableOn_id.neg fun z hz ↦ by
    simpa [mem_ball_zero_iff] using hz

/-- Definitional unfolding of `reflectOpHardy`. -/
theorem reflectOpHardy_def (p : ℝ) [Fact (1 ≤ p)] :
    reflectOpHardy p = Complex.DiskHardySpace.compOp p differentiableOn_id.neg fun z hz ↦ by
      simpa [mem_ball_zero_iff] using hz := by rfl

/-- Pointwise evaluation of `reflectOpHardy` inside $\mathbb{D}$. -/
@[simp]
theorem reflectOpHardy_apply_of_mem (p : ℝ) [Fact (1 ≤ p)]
    (f : Complex.DiskHardySpace p) {z : ℂ} (hz : z ∈ ball (0 : ℂ) 1) :
    reflectOpHardy p f z = f (-z) :=
  Complex.DiskHardySpace.compOp_apply_of_mem p _ _ f hz

/-- `reflectOpHardy` vanishes outside $\mathbb{D}$. -/
@[simp]
theorem reflectOpHardy_apply_of_notMem (p : ℝ) [Fact (1 ≤ p)]
    (f : Complex.DiskHardySpace p) {z : ℂ} (hz : z ∉ ball (0 : ℂ) 1) :
    reflectOpHardy p f z = 0 :=
  Complex.DiskHardySpace.compOp_apply_of_notMem p _ _ f hz

/-- Operator norm bound $\|f^\triangle\|_{H^p} \le \|f\|_{H^p}$ (`main.tex:568`). -/
theorem norm_reflectOpHardy_le (p : ℝ) [Fact (1 ≤ p)] :
    ‖reflectOpHardy p‖ ≤ 1 := by
  have hp : 0 < p := lt_of_lt_of_le zero_lt_one Fact.out
  simpa [reflectOpHardy, Real.one_rpow] using
    Complex.DiskHardySpace.norm_compOp_le p differentiableOn_id.neg fun z hz ↦ by
      simpa [mem_ball_zero_iff] using hz

/-- Scaling $w \in \mathbb{D}$ by $\varepsilon \in (0, 1)$ keeps $\varepsilon w \in \mathbb{D}$. -/
theorem mul_mem_ball_of_mem_Ioo_of_mem_ball {ε : ℝ} (hε0 : 0 < ε) (hε1 : ε < 1)
    {w : ℂ} (hw : w ∈ ball (0 : ℂ) 1) :
    (ε : ℂ) * w ∈ ball (0 : ℂ) 1 := by
  rw [mem_ball_zero_iff] at hw ⊢
  rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg hε0.le]
  exact (mul_le_of_le_one_right hε0.le hw.le).trans_lt hε1

/-- The dilated reflected composition operator $(f \circ \varphi_{\varepsilon w})^\triangle$
on $H^p(\mathbb{D})$ ($1 \le p < \infty$) for $0 < \varepsilon < 1$ and $w \in \mathbb{D}$. -/
noncomputable def dilatedReflectOpHardy (p : ℝ) [Fact (1 ≤ p)] {ε : ℝ} (hε0 : 0 < ε)
    (hε1 : ε < 1) {w : ℂ} (hw : w ∈ ball (0 : ℂ) 1) :
    Complex.DiskHardySpace p →L[ℂ] Complex.DiskHardySpace p :=
  (reflectOpHardy p).comp (compOpHardy p (mul_mem_ball_of_mem_Ioo_of_mem_ball hε0 hε1 hw))

/-- Definitional unfolding of `dilatedReflectOpHardy`. -/
theorem dilatedReflectOpHardy_def (p : ℝ) [Fact (1 ≤ p)] {ε : ℝ} (hε0 : 0 < ε)
    (hε1 : ε < 1) {w : ℂ} (hw : w ∈ ball (0 : ℂ) 1) :
    dilatedReflectOpHardy p hε0 hε1 hw =
      (reflectOpHardy p).comp
        (compOpHardy p (mul_mem_ball_of_mem_Ioo_of_mem_ball hε0 hε1 hw)) := by rfl

/-- Pointwise evaluation of `dilatedReflectOpHardy` inside $\mathbb{D}$. -/
@[simp]
theorem dilatedReflectOpHardy_apply_of_mem (p : ℝ) [Fact (1 ≤ p)] {ε : ℝ} (hε0 : 0 < ε)
    (hε1 : ε < 1) {w : ℂ} (hw : w ∈ ball (0 : ℂ) 1) (f : Complex.DiskHardySpace p)
    {z : ℂ} (hz : z ∈ ball (0 : ℂ) 1) :
    dilatedReflectOpHardy p hε0 hε1 hw f z = f (diskInvolutiveMobius ((ε : ℂ) * w) (-z)) := by
  have hneg : -z ∈ ball (0 : ℂ) 1 := by simpa [mem_ball_zero_iff] using hz
  rw [dilatedReflectOpHardy_def, ContinuousLinearMap.comp_apply,
    reflectOpHardy_apply_of_mem p _ hz, compOpHardy_apply_of_mem p _ f hneg]

/-- `dilatedReflectOpHardy` vanishes outside $\mathbb{D}$. -/
@[simp]
theorem dilatedReflectOpHardy_apply_of_notMem (p : ℝ) [Fact (1 ≤ p)] {ε : ℝ} (hε0 : 0 < ε)
    (hε1 : ε < 1) {w : ℂ} (hw : w ∈ ball (0 : ℂ) 1) (f : Complex.DiskHardySpace p)
    {z : ℂ} (hz : z ∉ ball (0 : ℂ) 1) :
    dilatedReflectOpHardy p hε0 hε1 hw f z = 0 := by
  simp [dilatedReflectOpHardy, hz]

/-- Norm bound $\|(f \circ \varphi_{\varepsilon w})^\triangle\|_{H^p} \le
((1 + \varepsilon) / (1 - \varepsilon))^{1/p} \|f\|_{H^p}$ (`main.tex:568`). -/
theorem norm_dilatedReflectOpHardy_le (p : ℝ) [Fact (1 ≤ p)] {ε : ℝ} (hε0 : 0 < ε)
    (hε1 : ε < 1) {w : ℂ} (hw : w ∈ ball (0 : ℂ) 1) :
    ‖dilatedReflectOpHardy p hε0 hε1 hw‖ ≤ ((1 + ε) / (1 - ε)) ^ (1 / p) := by
  have hp : 0 < p := lt_of_lt_of_le zero_lt_one Fact.out
  have hεw_mem : (ε : ℂ) * w ∈ closedBall (0 : ℂ) ε := by
    rw [mem_closedBall_zero_iff, norm_mul, Complex.norm_real, Real.norm_of_nonneg hε0.le]
    exact mul_le_of_le_one_right hε0.le (mem_ball_zero_iff.mp hw).le
  calc
    ‖dilatedReflectOpHardy p hε0 hε1 hw‖
      ≤ ‖reflectOpHardy p‖ *
          ‖compOpHardy p (mul_mem_ball_of_mem_Ioo_of_mem_ball hε0 hε1 hw)‖ :=
          ContinuousLinearMap.opNorm_comp_le _ _
    _ ≤ 1 * ((1 + ε) / (1 - ε)) ^ (1 / p) :=
          mul_le_mul (norm_reflectOpHardy_le p)
            (norm_compOpHardy_le_of_mem_closedBall p hε1 hεw_mem)
            (norm_nonneg _) zero_le_one
    _ = ((1 + ε) / (1 - ε)) ^ (1 / p) := one_mul _

/-- Uniform norm bound $\|(f \circ \varphi_{\varepsilon w})^\triangle\|_{H^p} \le
2^{1/p} \|f\|_{H^p}$ for $\varepsilon \in (0, 1/3)$ (`main.tex:570-573`, eq. (23)). -/
theorem norm_dilatedReflectOpHardy_le_of_lt_third (p : ℝ) [Fact (1 ≤ p)] {ε : ℝ}
    (hε0 : 0 < ε) (hε3 : ε < 1 / 3) {w : ℂ} (hw : w ∈ ball (0 : ℂ) 1) :
    ‖dilatedReflectOpHardy p hε0 (by linarith) hw‖ ≤ (2 : ℝ) ^ (1 / p) := by
  have hp : 0 < p := lt_of_lt_of_le zero_lt_one Fact.out
  have hden : 0 < 1 - ε := by linarith
  have hdiv : (1 + ε) / (1 - ε) ≤ 2 := by
    rw [div_le_iff₀ hden]
    linarith
  exact (norm_dilatedReflectOpHardy_le p hε0 (by linarith) hw).trans
    (Real.rpow_le_rpow (by positivity) hdiv (by positivity))

private noncomputable def dilatedReflectOpHardyAux (p : ℝ) [Fact (1 ≤ p)] (ε : ℝ) (w : ℂ) :
    Complex.DiskHardySpace p →L[ℂ] Complex.DiskHardySpace p :=
  (reflectOpHardy p).comp (compOpHardyAux p ((ε : ℂ) * w))

private lemma dilatedReflectOpHardyAux_eq_of_mem (p : ℝ) [Fact (1 ≤ p)] {ε : ℝ}
    (hε0 : 0 < ε) (hε1 : ε < 1) {w : ℂ} (hw : w ∈ ball (0 : ℂ) 1) :
    dilatedReflectOpHardyAux p ε w = dilatedReflectOpHardy p hε0 hε1 hw := by
  simp [dilatedReflectOpHardyAux, dilatedReflectOpHardy,
    compOpHardyAux_eq_of_mem p (mul_mem_ball_of_mem_Ioo_of_mem_ball hε0 hε1 hw)]

private lemma continuousOn_dilatedReflectOpHardyAux (p : ℝ) [Fact (1 ≤ p)] {ε : ℝ}
    (hε0 : 0 < ε) (hε1 : ε < 1) (f : Complex.DiskHardySpace p) :
    ContinuousOn (fun w : ℂ ↦ dilatedReflectOpHardyAux p ε w f) (ball (0 : ℂ) 1) := by
  have hmul_cont : ContinuousOn (fun w : ℂ ↦ (ε : ℂ) * w) (ball (0 : ℂ) 1) :=
    (continuous_const.mul continuous_id).continuousOn
  have hmaps : MapsTo (fun w : ℂ ↦ (ε : ℂ) * w) (ball (0 : ℂ) 1) (ball (0 : ℂ) 1) :=
    fun w hw ↦ mul_mem_ball_of_mem_Ioo_of_mem_ball hε0 hε1 hw
  exact (reflectOpHardy p).continuous.comp_continuousOn
    ((continuousOn_compOpHardyAux p f).comp hmul_cont hmaps)

private lemma integrableOn_dilatedReflectOpHardy (p : ℝ) [Fact (1 ≤ p)] {K : ℂ → ℂ}
    {μ : Measure ℂ} (hK : IntegrableOn K (ball (0 : ℂ) 1) μ) {ε : ℝ} (hε0 : 0 < ε)
    (hε1 : ε < 1) (f : Complex.DiskHardySpace p) :
    IntegrableOn (fun w ↦ K w • dilatedReflectOpHardyAux p ε w f) (ball (0 : ℂ) 1) μ := by
  have hmeas : AEStronglyMeasurable (fun w ↦ K w • dilatedReflectOpHardyAux p ε w f)
      (μ.restrict (ball (0 : ℂ) 1)) :=
    hK.aestronglyMeasurable.smul
      ((continuousOn_dilatedReflectOpHardyAux p hε0 hε1 f).aestronglyMeasurable measurableSet_ball)
  refine (hK.norm.const_mul (((1 + ε) / (1 - ε)) ^ (1 / p) * ‖f‖)).mono' hmeas ?_
  filter_upwards [ae_restrict_mem measurableSet_ball] with w hw
  rw [dilatedReflectOpHardyAux_eq_of_mem p hε0 hε1 hw, norm_smul]
  calc
    ‖K w‖ * ‖dilatedReflectOpHardy p hε0 hε1 hw f‖
      ≤ ‖K w‖ * (‖dilatedReflectOpHardy p hε0 hε1 hw‖ * ‖f‖) :=
          mul_le_mul_of_nonneg_left
            ((dilatedReflectOpHardy p hε0 hε1 hw).le_opNorm f) (norm_nonneg _)
    _ ≤ ‖K w‖ * (((1 + ε) / (1 - ε)) ^ (1 / p) * ‖f‖) :=
          mul_le_mul_of_nonneg_left
            (mul_le_mul_of_nonneg_right
              (norm_dilatedReflectOpHardy_le p hε0 hε1 hw) (norm_nonneg _))
            (norm_nonneg _)
    _ = ((1 + ε) / (1 - ε)) ^ (1 / p) * ‖f‖ * ‖K w‖ := by ring

private lemma norm_integral_dilatedReflectOpHardy_le (p : ℝ) [Fact (1 ≤ p)] {K : ℂ → ℂ}
    {μ : Measure ℂ} (hK : IntegrableOn K (ball (0 : ℂ) 1) μ) {ε : ℝ} (hε0 : 0 < ε)
    (hε1 : ε < 1) (f : Complex.DiskHardySpace p) :
    ‖∫ w in ball (0 : ℂ) 1, K w • dilatedReflectOpHardyAux p ε w f ∂μ‖ ≤
      (((1 + ε) / (1 - ε)) ^ (1 / p) * ∫ w in ball (0 : ℂ) 1, ‖K w‖ ∂μ) * ‖f‖ := by
  calc
    ‖∫ w in ball (0 : ℂ) 1, K w • dilatedReflectOpHardyAux p ε w f ∂μ‖
      ≤ ∫ w in ball (0 : ℂ) 1, ‖K w • dilatedReflectOpHardyAux p ε w f‖ ∂μ :=
          norm_integral_le_integral_norm _
    _ ≤ ∫ w in ball (0 : ℂ) 1,
          ((1 + ε) / (1 - ε)) ^ (1 / p) * ‖f‖ * ‖K w‖ ∂μ := by
          refine setIntegral_mono_on
            (integrableOn_dilatedReflectOpHardy p hK hε0 hε1 f).norm
            (hK.norm.const_mul (((1 + ε) / (1 - ε)) ^ (1 / p) * ‖f‖))
            measurableSet_ball fun w hw ↦ ?_
          rw [dilatedReflectOpHardyAux_eq_of_mem p hε0 hε1 hw, norm_smul]
          calc
            ‖K w‖ * ‖dilatedReflectOpHardy p hε0 hε1 hw f‖
              ≤ ‖K w‖ * (‖dilatedReflectOpHardy p hε0 hε1 hw‖ * ‖f‖) :=
                  mul_le_mul_of_nonneg_left
                    ((dilatedReflectOpHardy p hε0 hε1 hw).le_opNorm f) (norm_nonneg _)
            _ ≤ ‖K w‖ * (((1 + ε) / (1 - ε)) ^ (1 / p) * ‖f‖) :=
                  mul_le_mul_of_nonneg_left
                    (mul_le_mul_of_nonneg_right
                      (norm_dilatedReflectOpHardy_le p hε0 hε1 hw) (norm_nonneg _))
                    (norm_nonneg _)
            _ = ((1 + ε) / (1 - ε)) ^ (1 / p) * ‖f‖ * ‖K w‖ := by ring
    _ = ((1 + ε) / (1 - ε)) ^ (1 / p) * ‖f‖ * ∫ w in ball (0 : ℂ) 1, ‖K w‖ ∂μ :=
          integral_const_mul _ _
    _ = (((1 + ε) / (1 - ε)) ^ (1 / p) * ∫ w in ball (0 : ℂ) 1, ‖K w‖ ∂μ) * ‖f‖ := by ring

/-- The dilated Hausdorff approximation operator
$\mathcal{H}_\varepsilon f(z) = \int_{\mathbb{D}} K(w)
(f \circ \varphi_{\varepsilon w})^\triangle(z)\, d\mu(w)$
on $H^p(\mathbb{D})$ ($1 \le p < \infty$, $0 < \varepsilon < 1$) for $K \in L^1(\mu)$
(`main.tex:488-491`, eq. (12)). -/
noncomputable def approxHausdorffOpHardy (p : ℝ) [Fact (1 ≤ p)] {K : ℂ → ℂ} {μ : Measure ℂ}
    (hK : IntegrableOn K (ball (0 : ℂ) 1) μ) (ε : ℝ) (hε0 : 0 < ε) (hε1 : ε < 1) :
    Complex.DiskHardySpace p →L[ℂ] Complex.DiskHardySpace p :=
  LinearMap.mkContinuous
    { toFun := fun f ↦ ∫ w in ball (0 : ℂ) 1, K w • dilatedReflectOpHardyAux p ε w f ∂μ
      map_add' := fun f g ↦ by
        simp only [map_add, smul_add]
        exact integral_add (integrableOn_dilatedReflectOpHardy p hK hε0 hε1 f)
          (integrableOn_dilatedReflectOpHardy p hK hε0 hε1 g)
      map_smul' := fun c f ↦ by
        have hrew : (fun w ↦ K w • dilatedReflectOpHardyAux p ε w (c • f)) =
            fun w ↦ c • (K w • dilatedReflectOpHardyAux p ε w f) := by
          ext w
          rw [map_smul, smul_comm]
        rw [hrew, RingHom.id_apply, integral_smul] }
    (((1 + ε) / (1 - ε)) ^ (1 / p) * ∫ w in ball (0 : ℂ) 1, ‖K w‖ ∂μ)
    (norm_integral_dilatedReflectOpHardy_le p hK hε0 hε1)

/-- Definitional unfolding of `approxHausdorffOpHardy` as a Bochner integral in
$H^p(\mathbb{D})$. -/
theorem approxHausdorffOpHardy_def (p : ℝ) [Fact (1 ≤ p)] {K : ℂ → ℂ} {μ : Measure ℂ}
    (hK : IntegrableOn K (ball (0 : ℂ) 1) μ) (ε : ℝ) (hε0 : 0 < ε) (hε1 : ε < 1)
    (f : Complex.DiskHardySpace p) :
    approxHausdorffOpHardy p hK ε hε0 hε1 f =
      ∫ w in ball (0 : ℂ) 1,
        K w • (@dite _ (w ∈ ball (0 : ℂ) 1) (Classical.propDecidable _)
          (fun hw ↦ dilatedReflectOpHardy p hε0 hε1 hw f) (fun _ ↦ 0)) ∂μ := by
  change (∫ w in ball (0 : ℂ) 1, K w • dilatedReflectOpHardyAux p ε w f ∂μ) = _
  refine setIntegral_congr_fun measurableSet_ball fun w hw ↦ ?_
  rw [dilatedReflectOpHardyAux_eq_of_mem p hε0 hε1 hw]
  split_ifs
  rfl

/-- Pointwise evaluation of `approxHausdorffOpHardy` inside $\mathbb{D}$ agrees with
`approxHausdorffOpVal`. -/
@[simp]
theorem approxHausdorffOpHardy_apply_of_mem (p : ℝ) [Fact (1 ≤ p)] {K : ℂ → ℂ} {μ : Measure ℂ}
    (hK : IntegrableOn K (ball (0 : ℂ) 1) μ) (ε : ℝ) (hε0 : 0 < ε) (hε1 : ε < 1)
    (f : Complex.DiskHardySpace p) {z : ℂ} (hz : z ∈ ball (0 : ℂ) 1) :
    approxHausdorffOpHardy p hK ε hε0 hε1 f z = approxHausdorffOpVal K μ ε f z := by
  have hev := bochner_integral_eval_of_continuous_eval
    (Complex.DiskHardySpace.evalCLM p z hz)
    (integrableOn_dilatedReflectOpHardy p hK hε0 hε1 f)
  simp only [Complex.DiskHardySpace.evalCLM_apply] at hev
  change (∫ w in ball (0 : ℂ) 1, K w • dilatedReflectOpHardyAux p ε w f ∂μ) z = _
  rw [hev, approxHausdorffOpVal_apply]
  refine setIntegral_congr_fun measurableSet_ball fun w hw ↦ ?_
  rw [dilatedReflectOpHardyAux_eq_of_mem p hε0 hε1 hw, Complex.DiskHardySpace.smul_apply,
    dilatedReflectOpHardy_apply_of_mem p hε0 hε1 hw f hz]

/-- `approxHausdorffOpHardy` vanishes outside $\mathbb{D}$. -/
@[simp]
theorem approxHausdorffOpHardy_apply_of_notMem (p : ℝ) [Fact (1 ≤ p)] {K : ℂ → ℂ} {μ : Measure ℂ}
    (hK : IntegrableOn K (ball (0 : ℂ) 1) μ) (ε : ℝ) (hε0 : 0 < ε) (hε1 : ε < 1)
    (f : Complex.DiskHardySpace p) {z : ℂ} (hz : z ∉ ball (0 : ℂ) 1) :
    approxHausdorffOpHardy p hK ε hε0 hε1 f z = 0 :=
  (approxHausdorffOpHardy p hK ε hε0 hε1 f).eq_zero_of_notMem hz

/-- Operator norm bound for $\mathcal{H}_\varepsilon$ on $H^p(\mathbb{D})$
($0 < \varepsilon < 1$). -/
theorem norm_approxHausdorffOpHardy_le (p : ℝ) [Fact (1 ≤ p)] {K : ℂ → ℂ} {μ : Measure ℂ}
    (hK : IntegrableOn K (ball (0 : ℂ) 1) μ) (ε : ℝ) (hε0 : 0 < ε) (hε1 : ε < 1) :
    ‖approxHausdorffOpHardy p hK ε hε0 hε1‖ ≤
      ((1 + ε) / (1 - ε)) ^ (1 / p) * ∫ w in ball (0 : ℂ) 1, ‖K w‖ ∂μ := by
  refine ContinuousLinearMap.opNorm_le_bound _ ?_
    (norm_integral_dilatedReflectOpHardy_le p hK hε0 hε1)
  have hden : 0 < 1 - ε := by linarith
  exact mul_nonneg (by positivity)
    (setIntegral_nonneg measurableSet_ball fun _ _ ↦ norm_nonneg _)

/-- Uniform operator norm bound $\|\mathcal{H}_\varepsilon\|_{H^p \to H^p} \le
2^{1/p} \int_{\mathbb{D}} |K(w)|\, d\mu(w)$ for $\varepsilon \in (0, 1/3)$
(`main.tex:562-565`, eq. (22)). -/
theorem norm_approxHausdorffOpHardy_le_of_lt_third (p : ℝ) [Fact (1 ≤ p)] {K : ℂ → ℂ}
    {μ : Measure ℂ} (hK : IntegrableOn K (ball (0 : ℂ) 1) μ) (ε : ℝ) (hε0 : 0 < ε)
    (hε3 : ε < 1 / 3) :
    ‖approxHausdorffOpHardy p hK ε hε0 (by linarith)‖ ≤
      (2 : ℝ) ^ (1 / p) * ∫ w in ball (0 : ℂ) 1, ‖K w‖ ∂μ := by
  have hp : 0 < p := lt_of_lt_of_le zero_lt_one Fact.out
  have hden : 0 < 1 - ε := by linarith
  have hdiv : (1 + ε) / (1 - ε) ≤ 2 := by
    rw [div_le_iff₀ hden]
    linarith
  have hint_nonneg : 0 ≤ ∫ w in ball (0 : ℂ) 1, ‖K w‖ ∂μ :=
    setIntegral_nonneg measurableSet_ball fun _ _ ↦ norm_nonneg _
  exact (norm_approxHausdorffOpHardy_le p hK ε hε0 (by linarith)).trans
    (mul_le_mul_of_nonneg_right
      (Real.rpow_le_rpow (by positivity) hdiv (by positivity)) hint_nonneg)

/-- Polynomial rate estimate $\|(\varphi_{\varepsilon w}(z)^k)^\triangle - z^k\|_{H^p} \le
2 (k + 1) \varepsilon / (1 - \varepsilon)$ for $0 < \varepsilon < 1$ and $w \in \mathbb{D}$
(`main.tex:578-585`). -/
theorem norm_dilatedReflectOpHardy_monomial_sub_le (p : ℝ) [Fact (1 ≤ p)] {ε : ℝ}
    (hε0 : 0 < ε) (hε1 : ε < 1) {w : ℂ} (hw : w ∈ ball (0 : ℂ) 1) (k : ℕ) :
    ‖dilatedReflectOpHardy p hε0 hε1 hw (Complex.DiskHardySpace.monomial p k) -
        Complex.DiskHardySpace.monomial p k‖ ≤
      2 * ((k : ℝ) + 1) * ε / (1 - ε) := by
  have hden_pos : 0 < 1 - ε := by linarith
  have hrhs_nonneg : 0 ≤ 2 * ((k : ℝ) + 1) * ε / (1 - ε) := by positivity
  refine Complex.DiskHardySpace.norm_le_of_forall_apply_le _ hrhs_nonneg fun z hz ↦ ?_
  have hεw : (ε : ℂ) * w ∈ ball (0 : ℂ) 1 := mul_mem_ball_of_mem_Ioo_of_mem_ball hε0 hε1 hw
  have hnegz : -z ∈ ball (0 : ℂ) 1 := by simpa [mem_ball_zero_iff] using hz
  have hmob : diskInvolutiveMobius ((ε : ℂ) * w) (-z) ∈ ball (0 : ℂ) 1 :=
    mapsTo_diskInvolutiveMobius hεw hnegz
  rw [Complex.DiskHardySpace.sub_apply,
    dilatedReflectOpHardy_apply_of_mem p hε0 hε1 hw _ hz,
    Complex.DiskHardySpace.monomial_apply_of_mem k hmob,
    Complex.DiskHardySpace.monomial_apply_of_mem k hz]
  have hd : 1 - starRingEnd ℂ ((ε : ℂ) * w) * (-z) ≠ 0 :=
    one_sub_star_mul_ne_zero hεw (ball_subset_closedBall hnegz)
  have halg : diskInvolutiveMobius ((ε : ℂ) * w) (-z) - z =
      ((ε : ℂ) * w - (ε : ℂ) * starRingEnd ℂ w * z ^ 2) /
        (1 - starRingEnd ℂ ((ε : ℂ) * w) * (-z)) := by
    rw [diskInvolutiveMobius_apply, div_sub' hd]
    congr 1
    simp only [map_mul, Complex.conj_ofReal]
    ring
  rw [mem_ball_zero_iff] at hw hz
  have hnum : ‖(ε : ℂ) * w - (ε : ℂ) * starRingEnd ℂ w * z ^ 2‖ ≤ 2 * ε := by
    have hrew : (ε : ℂ) * w - (ε : ℂ) * starRingEnd ℂ w * z ^ 2 =
        (ε : ℂ) * (w - starRingEnd ℂ w * z ^ 2) := by ring
    rw [hrew, norm_mul, Complex.norm_real, Real.norm_of_nonneg hε0.le]
    have hsub : ‖w - starRingEnd ℂ w * z ^ 2‖ ≤ 2 := by
      calc
        ‖w - starRingEnd ℂ w * z ^ 2‖ ≤ ‖w‖ + ‖starRingEnd ℂ w * z ^ 2‖ := norm_sub_le _ _
        _ = ‖w‖ + ‖w‖ * ‖z‖ ^ 2 := by simp [norm_pow]
        _ ≤ 1 + 1 * 1 ^ 2 := by nlinarith [norm_nonneg w, norm_nonneg z]
        _ = 2 := by norm_num
    nlinarith
  have hden : 1 - ε ≤ ‖1 - starRingEnd ℂ ((ε : ℂ) * w) * (-z)‖ := by
    have h1 := norm_one_sub_star_mul_ge ((ε : ℂ) * w) (-z)
    rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg hε0.le, norm_neg] at h1
    have hwz_le : ‖w‖ * ‖z‖ ≤ 1 := by
      nlinarith [norm_nonneg w, norm_nonneg z]
    have hε_le : ε * ‖w‖ * ‖z‖ ≤ ε := by
      calc
        ε * ‖w‖ * ‖z‖ = ε * (‖w‖ * ‖z‖) := by ring
        _ ≤ ε * 1 := mul_le_mul_of_nonneg_left hwz_le hε0.le
        _ = ε := mul_one ε
    linarith
  have hdiff : ‖diskInvolutiveMobius ((ε : ℂ) * w) (-z) - z‖ ≤ 2 * ε / (1 - ε) := by
    rw [halg, norm_div]
    exact div_le_div₀ (by positivity) hnum hden_pos hden
  calc
    ‖(diskInvolutiveMobius ((ε : ℂ) * w) (-z)) ^ k - z ^ k‖
      ≤ (k : ℝ) * ‖diskInvolutiveMobius ((ε : ℂ) * w) (-z) - z‖ :=
          norm_pow_sub_pow_le (mem_ball_zero_iff.mp hmob).le hz.le k
    _ ≤ ((k : ℝ) + 1) * (2 * ε / (1 - ε)) :=
          mul_le_mul (by linarith) hdiff (norm_nonneg _) (by positivity)
    _ = 2 * ((k : ℝ) + 1) * ε / (1 - ε) := by ring

private lemma tendsto_norm_dilatedReflectOpHardy_sub (p : ℝ) [Fact (1 ≤ p)] {w : ℂ}
    (hw : w ∈ ball (0 : ℂ) 1) (f : Complex.DiskHardySpace p) :
    Tendsto (fun ε : ℝ ↦ ‖dilatedReflectOpHardyAux p ε w f - f‖) (𝓝[>] (0 : ℝ)) (𝓝 0) := by
  have hspan : ∀ g ∈ Submodule.span ℂ (Set.range (Complex.DiskHardySpace.monomial p)),
      Tendsto (fun ε : ℝ ↦ ‖dilatedReflectOpHardyAux p ε w g - g‖) (𝓝[>] (0 : ℝ)) (𝓝 0) := by
    intro g hg
    induction hg using Submodule.span_induction with
    | mem x hx =>
      rcases hx with ⟨k, rfl⟩
      refine squeeze_zero'
        (g := fun ε : ℝ ↦ 2 * ((k : ℝ) + 1) * ε / (1 - ε))
        (Filter.Eventually.of_forall fun _ ↦ norm_nonneg _) ?_ ?_
      · filter_upwards [Ioo_mem_nhdsGT (zero_lt_one : (0 : ℝ) < 1)] with ε hε
        rw [dilatedReflectOpHardyAux_eq_of_mem p hε.1 hε.2 hw]
        exact norm_dilatedReflectOpHardy_monomial_sub_le p hε.1 hε.2 hw k
      · have hid : Tendsto (fun ε : ℝ ↦ ε) (𝓝[>] (0 : ℝ)) (𝓝 0) :=
          tendsto_nhdsWithin_of_tendsto_nhds tendsto_id
        have hnum : Tendsto (fun ε : ℝ ↦ 2 * ((k : ℝ) + 1) * ε) (𝓝[>] (0 : ℝ)) (𝓝 0) := by
          simpa using (tendsto_const_nhds (x := 2 * ((k : ℝ) + 1))).mul hid
        have hden : Tendsto (fun ε : ℝ ↦ 1 - ε) (𝓝[>] (0 : ℝ)) (𝓝 1) := by
          simpa using (tendsto_const_nhds (x := (1 : ℝ))).sub hid
        have hquot : Tendsto (fun ε : ℝ ↦ (2 * ((k : ℝ) + 1) * ε) / (1 - ε))
            (𝓝[>] (0 : ℝ)) (𝓝 (0 / 1)) := hnum.div hden one_ne_zero
        simpa only [zero_div] using hquot
    | zero =>
      simp
    | add x y _ _ hx hy =>
      refine squeeze_zero'
        (g := fun ε : ℝ ↦
          ‖dilatedReflectOpHardyAux p ε w x - x‖ + ‖dilatedReflectOpHardyAux p ε w y - y‖)
        (Filter.Eventually.of_forall fun _ ↦ norm_nonneg _)
        (Filter.Eventually.of_forall fun ε ↦ ?_)
        (by simpa using hx.add hy)
      have hrew : dilatedReflectOpHardyAux p ε w (x + y) - (x + y) =
          (dilatedReflectOpHardyAux p ε w x - x) + (dilatedReflectOpHardyAux p ε w y - y) := by
        simp only [map_add]
        abel
      rw [hrew]
      exact norm_add_le _ _
    | smul c x _ hx =>
      refine squeeze_zero'
        (g := fun ε : ℝ ↦ ‖c‖ * ‖dilatedReflectOpHardyAux p ε w x - x‖)
        (Filter.Eventually.of_forall fun _ ↦ norm_nonneg _)
        (Filter.Eventually.of_forall fun ε ↦ ?_)
        (by simpa using hx.const_mul ‖c‖)
      have hrew : dilatedReflectOpHardyAux p ε w (c • x) - c • x =
          c • (dilatedReflectOpHardyAux p ε w x - x) := by
        simp only [map_smul, smul_sub]
      rw [hrew, norm_smul]
  rw [Metric.tendsto_nhds]
  intro η hη
  let C : ℝ := (2 : ℝ) ^ (1 / p) + 1
  have hC : 0 < C := by positivity
  obtain ⟨h, hh_span, hdist_fh⟩ := Metric.mem_closure_iff.mp
    ((Complex.DiskHardySpace.dense_span_monomial p) f) (η / (2 * C)) (by positivity)
  rw [dist_eq_norm] at hdist_fh
  have hh_ev : ∀ᶠ ε in 𝓝[>] (0 : ℝ),
      dist ‖dilatedReflectOpHardyAux p ε w h - h‖ 0 < η / 2 :=
    Metric.tendsto_nhds.mp (hspan h hh_span) (η / 2) (half_pos hη)
  filter_upwards [hh_ev, Ioo_mem_nhdsGT (by norm_num : (0 : ℝ) < 1 / 3)] with ε hε_h hε_third
  rw [Real.dist_eq, sub_zero, abs_of_nonneg (norm_nonneg _)] at hε_h ⊢
  have hbound_fh : ‖dilatedReflectOpHardyAux p ε w (f - h)‖ ≤
      (2 : ℝ) ^ (1 / p) * ‖f - h‖ := by
    rw [dilatedReflectOpHardyAux_eq_of_mem p hε_third.1 (by linarith [hε_third.2]) hw]
    exact (dilatedReflectOpHardy p hε_third.1 (by linarith [hε_third.2]) hw).le_of_opNorm_le
      (norm_dilatedReflectOpHardy_le_of_lt_third p hε_third.1 hε_third.2 hw) (f - h)
  have hdecomp : dilatedReflectOpHardyAux p ε w f - f =
      dilatedReflectOpHardyAux p ε w (f - h) +
        (dilatedReflectOpHardyAux p ε w h - h) + (h - f) := by
    simp only [map_sub]
    abel
  calc
    ‖dilatedReflectOpHardyAux p ε w f - f‖
      ≤ ‖dilatedReflectOpHardyAux p ε w (f - h) +
            (dilatedReflectOpHardyAux p ε w h - h)‖ + ‖h - f‖ := by
          rw [hdecomp]
          exact norm_add_le _ _
    _ ≤ ‖dilatedReflectOpHardyAux p ε w (f - h)‖ +
          ‖dilatedReflectOpHardyAux p ε w h - h‖ + ‖f - h‖ := by
          rw [norm_sub_rev]
          gcongr
          exact norm_add_le _ _
    _ ≤ (2 : ℝ) ^ (1 / p) * ‖f - h‖ +
          ‖dilatedReflectOpHardyAux p ε w h - h‖ + ‖f - h‖ := by
          gcongr
    _ = C * ‖f - h‖ + ‖dilatedReflectOpHardyAux p ε w h - h‖ := by
          dsimp [C]
          ring
    _ < C * (η / (2 * C)) + η / 2 := by
          gcongr
    _ = η := by
          field_simp [hC.ne']
          ring

/-- Identity approximation in $H^p(\mathbb{D})$ ($1 \le p < \infty$): if $K \in L^1(\mu)$ and
$\int_{\mathbb{D}} K(w)\, d\mu(w) = 1$, then $\lim_{\varepsilon \to 0^+}
\|\mathcal{H}_\varepsilon f - f\|_{H^p} = 0$ for every $f \in H^p(\mathbb{D})$
(Theorem 5, `main.tex:548-594`, eq. (19)). -/
theorem tendsto_approxHausdorffOpHardy (p : ℝ) [Fact (1 ≤ p)] {K : ℂ → ℂ} {μ : Measure ℂ}
    (hK : IntegrableOn K (ball (0 : ℂ) 1) μ)
    (hK_one : ∫ w in ball (0 : ℂ) 1, K w ∂μ = 1)
    (f : Complex.DiskHardySpace p) :
    Tendsto
      (fun ε : ℝ ↦
        ‖(@dite _ (ε ∈ Ioo (0 : ℝ) 1) (Classical.propDecidable _)
          (fun hε ↦ approxHausdorffOpHardy p hK ε hε.1 hε.2 f) (fun _ ↦ f)) - f‖)
      (𝓝[>] (0 : ℝ)) (𝓝 0) := by
  let μD : Measure ℂ := μ.restrict (ball (0 : ℂ) 1)
  let F : ℝ → ℂ → ℝ := fun ε w ↦ ‖K w‖ * ‖dilatedReflectOpHardyAux p ε w f - f‖
  let bound : ℂ → ℝ := fun w ↦ ((2 : ℝ) ^ (1 / p) + 1) * ‖f‖ * ‖K w‖
  have hdom : Tendsto (fun ε : ℝ ↦ ∫ w, F ε w ∂μD) (𝓝[>] (0 : ℝ)) (𝓝 (∫ w, (0 : ℝ) ∂μD)) := by
    refine tendsto_integral_filter_of_dominated_convergence bound ?_ ?_ ?_ ?_
    · filter_upwards [Ioo_mem_nhdsGT (zero_lt_one : (0 : ℝ) < 1)] with ε hε
      exact hK.norm.aestronglyMeasurable.mul
        (((continuousOn_dilatedReflectOpHardyAux p hε.1 hε.2 f).sub
          continuousOn_const).norm.aestronglyMeasurable measurableSet_ball)
    · filter_upwards [Ioo_mem_nhdsGT (by norm_num : (0 : ℝ) < 1 / 3)] with ε hε
      filter_upwards [ae_restrict_mem measurableSet_ball] with w hw
      have hε1 : ε < 1 := by linarith [hε.2]
      rw [Real.norm_of_nonneg (mul_nonneg (norm_nonneg _) (norm_nonneg _))]
      dsimp [F, bound]
      rw [dilatedReflectOpHardyAux_eq_of_mem p hε.1 hε1 hw]
      have hsub_le : ‖dilatedReflectOpHardy p hε.1 hε1 hw f - f‖ ≤
          ((2 : ℝ) ^ (1 / p) + 1) * ‖f‖ := by
        calc
          ‖dilatedReflectOpHardy p hε.1 hε1 hw f - f‖
            ≤ ‖dilatedReflectOpHardy p hε.1 hε1 hw f‖ + ‖f‖ := norm_sub_le _ _
          _ ≤ ‖dilatedReflectOpHardy p hε.1 hε1 hw‖ * ‖f‖ + ‖f‖ := by
                gcongr
                exact (dilatedReflectOpHardy p hε.1 hε1 hw).le_opNorm f
          _ ≤ (2 : ℝ) ^ (1 / p) * ‖f‖ + ‖f‖ := by
                gcongr
                exact norm_dilatedReflectOpHardy_le_of_lt_third p hε.1 hε.2 hw
          _ = ((2 : ℝ) ^ (1 / p) + 1) * ‖f‖ := by ring
      calc
        ‖K w‖ * ‖dilatedReflectOpHardy p hε.1 hε1 hw f - f‖
          ≤ ‖K w‖ * (((2 : ℝ) ^ (1 / p) + 1) * ‖f‖) :=
              mul_le_mul_of_nonneg_left hsub_le (norm_nonneg _)
        _ = ((2 : ℝ) ^ (1 / p) + 1) * ‖f‖ * ‖K w‖ := by ring
    · exact hK.norm.const_mul (((2 : ℝ) ^ (1 / p) + 1) * ‖f‖)
    · filter_upwards [ae_restrict_mem measurableSet_ball] with w hw
      simpa [F] using
        (tendsto_const_nhds : Tendsto (fun _ : ℝ ↦ ‖K w‖) (𝓝[>] (0 : ℝ)) (𝓝 ‖K w‖)).mul
          (tendsto_norm_dilatedReflectOpHardy_sub p hw f)
  simp only [integral_zero] at hdom
  refine squeeze_zero' (g := fun ε : ℝ ↦ ∫ w, F ε w ∂μD)
    (Filter.Eventually.of_forall fun _ ↦ norm_nonneg _) ?_ hdom
  filter_upwards [Ioo_mem_nhdsGT (zero_lt_one : (0 : ℝ) < 1)] with ε hε
  split_ifs with hε'
  · have hf_eq : f = ∫ w in ball (0 : ℂ) 1, K w • f ∂μ := by
      rw [integral_smul_const, hK_one, one_smul]
    have hdiff_eq : approxHausdorffOpHardy p hK ε hε'.1 hε'.2 f - f =
        ∫ w in ball (0 : ℂ) 1, K w • (dilatedReflectOpHardyAux p ε w f - f) ∂μ := by
      change (∫ w in ball (0 : ℂ) 1, K w • dilatedReflectOpHardyAux p ε w f ∂μ) - f = _
      conv_lhs => rhs; rw [hf_eq]
      rw [← integral_sub
        (integrableOn_dilatedReflectOpHardy p hK hε'.1 hε'.2 f) (hK.smul_const f)]
      refine setIntegral_congr_fun measurableSet_ball fun w _ ↦ ?_
      rw [smul_sub]
    rw [hdiff_eq]
    calc
      ‖∫ w in ball (0 : ℂ) 1, K w • (dilatedReflectOpHardyAux p ε w f - f) ∂μ‖
        ≤ ∫ w in ball (0 : ℂ) 1, ‖K w • (dilatedReflectOpHardyAux p ε w f - f)‖ ∂μ :=
            norm_integral_le_integral_norm _
      _ = ∫ w, F ε w ∂μD := by
            dsimp [F, μD]
            refine setIntegral_congr_fun measurableSet_ball fun w _ ↦ ?_
            rw [norm_smul]
  · exact (hε' hε).elim

end Papers.arxiv_2101_05227
