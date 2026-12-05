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

public import Papers.arxiv_2106_00045.Defs
public import PaperLib.Analysis.FractionalCalculus.PsiHilfer.WeightedSpace

import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Tactic

/-!
# Green's Function and Analytic Properties

Formalizes the continuity, strict positivity, nonnegativity, and uniform upper bounds of the
Green's function $\mathcal{G}(t, s)$ (``) from Section 2.3 of Faouzi Haddouchi,
*Existence results for a generalized fractional boundary value problem in $b$-metric space*
(`arXiv:2106.00045v1`), building on `Papers.arxiv_2106_00045.greensFun` from
`Papers.arxiv_2106_00045.Defs`:

- **Continuity on $[0, 1]^2$**: `Papers.arxiv_2106_00045.lem1_4_continuousOn`.
- **Strict positivity on $(0, 1)^2$ and nonnegativity on $[0, 1]^2$**:
  `Papers.arxiv_2106_00045.lem1_4_pos`, `Papers.arxiv_2106_00045.lem1_4_nonneg`.
- **Pointwise and supremum upper bounds on $[0, 1]^2$**:
  `Papers.arxiv_2106_00045.lem1_4_le`, `Papers.arxiv_2106_00045.lem1_4_sSup_le`.

## Main declarations

- `Papers.arxiv_2106_00045.lem1_4_continuousOn`, `Papers.arxiv_2106_00045.lem1_4_pos`,
  `Papers.arxiv_2106_00045.lem1_4_nonneg`, `Papers.arxiv_2106_00045.lem1_4_le`,
  `Papers.arxiv_2106_00045.lem1_4_sSup_le`.

## Source correspondence

- `main.tex`, Section 2 (`arXiv:2106.00045v1`):
  - ``: `Papers.arxiv_2106_00045.lem1_4_continuousOn`,
    `Papers.arxiv_2106_00045.lem1_4_pos`, `Papers.arxiv_2106_00045.lem1_4_nonneg`,
    `Papers.arxiv_2106_00045.lem1_4_le`, `Papers.arxiv_2106_00045.lem1_4_sSup_le`.

## Formalization notes

None.
-/

public section

open Filter MeasureTheory PaperLib.MeasureTheory Set
open scoped Topology

namespace Papers.arxiv_2106_00045

section GreensFunction

private lemma greensFun_continuousOn_aux {φ : ℝ → ℝ} {α β η : ℝ}
    (hφ : IsPsiScale φ 0 1) (hα : 2 < α) (hη : η ∈ Ioc 0 1) :
    ContinuousOn (fun p : ℝ × ℝ ↦ greensFun φ α β η p.1 p.2) (Icc 0 1 ×ˢ Icc 0 1) := by
  have hα2 : 0 < α - 2 := by linarith
  have hα1_pos : 0 < α - 1 := by linarith
  have heq : EqOn (fun p : ℝ × ℝ ↦ greensFun φ α β η p.1 p.2)
      (fun p : ℝ × ℝ ↦ (1 / (muConst φ α β η * Real.Gamma α)) *
        ((phiShift φ p.1) ^ (α - 1) * ((α - 1) * deriv φ 1 * (φ 1 - φ p.2) ^ (α - 2)) -
          (phiShift φ p.1) ^ (α - 1) * (β * (max (φ η - φ p.2) 0) ^ (α - 1)) -
          muConst φ α β η * (max (φ p.1 - φ p.2) 0) ^ (α - 1)))
      (Icc 0 1 ×ˢ Icc 0 1) := by
    rintro ⟨t, s⟩ ⟨ht, hs⟩
    dsimp only
    rw [greensFun_eq_sum]
    have hη_cc : η ∈ Icc (0 : ℝ) 1 := Ioc_subset_Icc_self hη
    have h1 : (if s ≤ η then (phiShift φ t) ^ (α - 1) * (β * (φ η - φ s) ^ (α - 1)) else 0) =
        (phiShift φ t) ^ (α - 1) * (β * (max (φ η - φ s) 0) ^ (α - 1)) := by
      split_ifs with hsη
      · have hle : 0 ≤ φ η - φ s :=
          sub_nonneg.mpr (hφ.strictMonoOn.monotoneOn hs hη_cc hsη)
        rw [max_eq_left hle]
      · have hsη_lt : η < s := lt_of_not_ge hsη
        have hlt : φ η - φ s ≤ 0 :=
          sub_nonpos.mpr (hφ.strictMonoOn.monotoneOn hη_cc hs hsη_lt.le)
        rw [max_eq_right hlt, Real.zero_rpow hα1_pos.ne', mul_zero, mul_zero]
    have h2 : (if s ≤ t then muConst φ α β η * (φ t - φ s) ^ (α - 1) else 0) =
        muConst φ α β η * (max (φ t - φ s) 0) ^ (α - 1) := by
      split_ifs with hst
      · have hle : 0 ≤ φ t - φ s :=
          sub_nonneg.mpr (hφ.strictMonoOn.monotoneOn hs ht hst)
        rw [max_eq_left hle]
      · have hst_lt : t < s := lt_of_not_ge hst
        have hlt : φ t - φ s ≤ 0 :=
          sub_nonpos.mpr (hφ.strictMonoOn.monotoneOn ht hs hst_lt.le)
        rw [max_eq_right hlt, Real.zero_rpow hα1_pos.ne', mul_zero]
    rw [h1, h2]
  refine ContinuousOn.congr ?_ heq
  have hφ1 : ContinuousOn (fun p : ℝ × ℝ ↦ φ p.1) (Icc 0 1 ×ˢ Icc 0 1) :=
    hφ.continuousOn.comp continuous_fst.continuousOn fun p hp ↦ hp.1
  have hφ2 : ContinuousOn (fun p : ℝ × ℝ ↦ φ p.2) (Icc 0 1 ×ˢ Icc 0 1) :=
    hφ.continuousOn.comp continuous_snd.continuousOn fun p hp ↦ hp.2
  have hΦ : ContinuousOn (fun p : ℝ × ℝ ↦ (phiShift φ p.1) ^ (α - 1))
      (Icc 0 1 ×ˢ Icc 0 1) := by
    simp only [phiShift_def]
    refine ContinuousOn.rpow_const (hφ1.sub continuousOn_const) ?_
    intro _ _
    exact Or.inr hα1_pos.le
  have h1s : ContinuousOn (fun p : ℝ × ℝ ↦ (φ 1 - φ p.2) ^ (α - 2))
      (Icc 0 1 ×ˢ Icc 0 1) := by
    refine ContinuousOn.rpow_const (continuousOn_const.sub hφ2) ?_
    intro _ _
    exact Or.inr hα2.le
  have hηs : ContinuousOn (fun p : ℝ × ℝ ↦ (max (φ η - φ p.2) 0) ^ (α - 1))
      (Icc 0 1 ×ˢ Icc 0 1) := by
    refine ContinuousOn.rpow_const ((continuousOn_const.sub hφ2).sup continuousOn_const) ?_
    intro _ _
    exact Or.inr hα1_pos.le
  have hts : ContinuousOn (fun p : ℝ × ℝ ↦ (max (φ p.1 - φ p.2) 0) ^ (α - 1))
      (Icc 0 1 ×ˢ Icc 0 1) := by
    refine ContinuousOn.rpow_const ((hφ1.sub hφ2).sup continuousOn_const) ?_
    intro _ _
    exact Or.inr hα1_pos.le
  exact continuousOn_const.mul
    (((hΦ.mul (continuousOn_const.mul h1s)).sub (hΦ.mul (continuousOn_const.mul hηs))).sub
      (continuousOn_const.mul hts))

/-- Continuity of the Green's function $\mathcal{G}(t, s)$ on $[0, 1] \times [0, 1]$ for any
$2 < \alpha$, $\eta \in (0, 1]$, and `IsPsiScale φ 0 1`. -/
theorem lem1_4_continuousOn {φ : ℝ → ℝ} {α β η : ℝ}
    (hφ : IsPsiScale φ 0 1) (hα : 2 < α) (hη : η ∈ Ioc 0 1) :
    ContinuousOn (fun p : ℝ × ℝ ↦ greensFun φ α β η p.1 p.2) (Icc 0 1 ×ˢ Icc 0 1) :=
  greensFun_continuousOn_aux hφ hα hη

private lemma phiShift_le_phiShift {φ : ℝ → ℝ} {a b : ℝ} (h : φ a ≤ φ b) :
    phiShift φ a ≤ phiShift φ b := by
  simp only [phiShift_def]
  exact sub_le_sub_right h (φ 0)

/-- Strict positivity of the Green's function on $(0, 1) \times (0, 1)$: for any $2 < \alpha$,
$\eta \in (0, 1]$, `IsPsiScale φ 0 1`, and
$0 \le \beta < (\alpha - 1)\varphi'(1)\frac{[\Phi(1)]^{\alpha - 2}}{[\Phi(\eta)]^{\alpha - 1}}$,
we have $\mathcal{G}(t, s) > 0$ for all $t, s \in (0, 1)$. -/
theorem lem1_4_pos {φ : ℝ → ℝ} {α β η t s : ℝ}
    (hφ : IsPsiScale φ 0 1) (hα_lo : 2 < α)
    (hη : η ∈ Ioc 0 1) (hβ0 : 0 ≤ β)
    (hβ_lt : β < (α - 1) * deriv φ 1 * (phiShift φ 1) ^ (α - 2) / (phiShift φ η) ^ (α - 1))
    (ht : t ∈ Ioo 0 1) (hs : s ∈ Ioo 0 1) :
    0 < greensFun φ α β η t s := by
  have hη_cc : η ∈ Icc (0 : ℝ) 1 := Ioc_subset_Icc_self hη
  have ht_cc : t ∈ Icc (0 : ℝ) 1 := Ioo_subset_Icc_self ht
  have hs_cc : s ∈ Icc (0 : ℝ) 1 := Ioo_subset_Icc_self hs
  have h0_cc : (0 : ℝ) ∈ Icc (0 : ℝ) 1 := ⟨le_rfl, zero_le_one⟩
  have h1_cc : (1 : ℝ) ∈ Icc (0 : ℝ) 1 := ⟨zero_le_one, le_rfl⟩
  have hΦs_pos : 0 < phiShift φ s := by
    rw [phiShift_def]
    exact sub_pos.mpr (hφ.strictMonoOn h0_cc hs_cc hs.1)
  have hΦt_pos : 0 < phiShift φ t := by
    rw [phiShift_def]
    exact sub_pos.mpr (hφ.strictMonoOn h0_cc ht_cc ht.1)
  have hΦη_pos : 0 < phiShift φ η := by
    rw [phiShift_def]
    exact sub_pos.mpr (hφ.strictMonoOn h0_cc hη_cc hη.1)
  have hΦ1_pos : 0 < phiShift φ 1 := by
    rw [phiShift_def]
    exact sub_pos.mpr (hφ.strictMonoOn h0_cc h1_cc zero_lt_one)
  have hΦt_lt1 : phiShift φ t < phiShift φ 1 := by
    simp only [phiShift_def]
    exact sub_lt_sub_right (hφ.strictMonoOn ht_cc h1_cc ht.2) (φ 0)
  have hΦs_lt1 : phiShift φ s < phiShift φ 1 := by
    simp only [phiShift_def]
    exact sub_lt_sub_right (hφ.strictMonoOn hs_cc h1_cc hs.2) (φ 0)
  have hΦη_le1 : phiShift φ η ≤ phiShift φ 1 :=
    phiShift_le_phiShift (hφ.strictMonoOn.monotoneOn hη_cc h1_cc hη.2)
  have hd1_pos : 0 < deriv φ 1 := hφ.deriv_pos 1 h1_cc
  have hα2 : 0 < α - 2 := by linarith
  set A : ℝ := (α - 1) * deriv φ 1 * (phiShift φ 1) ^ (α - 2)
  set B : ℝ := β * (phiShift φ η) ^ (α - 1)
  have hA_pos : 0 < A :=
    mul_pos (mul_pos (by linarith) hd1_pos) (Real.rpow_pos_of_pos hΦ1_pos _)
  have hB_nn : 0 ≤ B := mul_nonneg hβ0 (Real.rpow_pos_of_pos hΦη_pos _).le
  have hBA : B < A := (lt_div_iff₀ (Real.rpow_pos_of_pos hΦη_pos _)).mp hβ_lt
  have hμ_pos : 0 < muConst φ α β η := by
    rw [muConst_def]
    exact sub_pos.mpr hBA
  have hGam_pos : 0 < Real.Gamma α := Real.Gamma_pos_of_pos (by linarith)
  have hpref_pos : 0 < 1 / (muConst φ α β η * Real.Gamma α) :=
    div_pos one_pos (mul_pos hμ_pos hGam_pos)
  rw [greensFun_def]
  refine mul_pos hpref_pos ?_
  have hΦt_pow_pos : 0 < (phiShift φ t) ^ (α - 1) := Real.rpow_pos_of_pos hΦt_pos _
  have hΛ1_lt : lambdaRatio φ s 1 < 1 := by
    rw [lambdaRatio_def]
    exact (div_lt_one hΦ1_pos).mpr hΦs_lt1
  have h1Λ1_pos : 0 < 1 - lambdaRatio φ s 1 := sub_pos.mpr hΛ1_lt
  have hrpow_id : ∀ x : ℝ, 0 < phiShift φ x →
      φ x - φ s = phiShift φ x * (1 - lambdaRatio φ s x) := fun x hx ↦ by
    simp only [lambdaRatio_def, phiShift_def] at hx ⊢
    have hx' : φ x - φ 0 ≠ 0 := hx.ne'
    field_simp [hx']
    ring
  have hmain_eq : (phiShift φ t) ^ (α - 1) * ((α - 1) * deriv φ 1 * (φ 1 - φ s) ^ (α - 2)) =
      (phiShift φ t) ^ (α - 1) * (A * (1 - lambdaRatio φ s 1) ^ (α - 2)) := by
    rw [hrpow_id 1 hΦ1_pos, Real.mul_rpow hΦ1_pos.le h1Λ1_pos.le]
    dsimp only [A]
    ring
  have hrpow_mono_exp : ∀ {u : ℝ}, 0 ≤ u → u < 1 → u ^ (α - 1) ≤ u ^ (α - 2) := by
    intro u hu0 hu1
    rcases hu0.eq_or_lt with rfl | hu_pos
    · rw [Real.zero_rpow (by linarith), Real.zero_rpow hα2.ne']
    · exact Real.rpow_le_rpow_of_exponent_ge hu_pos hu1.le (by linarith)
  have hrpow_lt_exp : ∀ {u : ℝ}, 0 < u → u < 1 → u ^ (α - 1) < u ^ (α - 2) := by
    intro u hu0 hu1
    exact Real.rpow_lt_rpow_of_exponent_gt hu0 hu1 (by linarith)
  split_ifs with h1 h2 h3
  · -- Branch 1: s ≤ min η t
    have hsη : s ≤ η := h1.trans (min_le_left _ _)
    have hst : s ≤ t := h1.trans (min_le_right _ _)
    have h1Λt_nn : 0 ≤ 1 - lambdaRatio φ s t := by
      rw [lambdaRatio_def]
      exact sub_nonneg.mpr ((div_le_one hΦt_pos).mpr
        (phiShift_le_phiShift (hφ.strictMonoOn.monotoneOn hs_cc ht_cc hst)))
    have h1Λη_nn : 0 ≤ 1 - lambdaRatio φ s η := by
      rw [lambdaRatio_def]
      exact sub_nonneg.mpr ((div_le_one hΦη_pos).mpr
        (phiShift_le_phiShift (hφ.strictMonoOn.monotoneOn hs_cc hη_cc hsη)))
    have hbeta_eq : (phiShift φ t) ^ (α - 1) * (β * (φ η - φ s) ^ (α - 1)) =
        (phiShift φ t) ^ (α - 1) * (B * (1 - lambdaRatio φ s η) ^ (α - 1)) := by
      rw [hrpow_id η hΦη_pos, Real.mul_rpow hΦη_pos.le h1Λη_nn]
      dsimp only [B]
      ring
    have ht_eq : muConst φ α β η * (φ t - φ s) ^ (α - 1) =
        (phiShift φ t) ^ (α - 1) * ((A - B) * (1 - lambdaRatio φ s t) ^ (α - 1)) := by
      rw [hrpow_id t hΦt_pos, Real.mul_rpow hΦt_pos.le h1Λt_nn]
      rw [muConst_def]
      dsimp only [A, B]
      ring
    rw [hmain_eq, hbeta_eq, ht_eq, ← mul_sub, ← mul_sub]
    refine mul_pos hΦt_pow_pos ?_
    by_cases hηt : η ≤ t
    · -- Case 1: η ≤ t
      have hΛt_le_η : lambdaRatio φ s t ≤ lambdaRatio φ s η := by
        simp only [lambdaRatio_def]
        exact div_le_div_of_nonneg_left hΦs_pos.le hΦη_pos
          (phiShift_le_phiShift (hφ.strictMonoOn.monotoneOn hη_cc ht_cc hηt))
      have hΛ1_lt_t : lambdaRatio φ s 1 < lambdaRatio φ s t := by
        simp only [lambdaRatio_def]
        exact div_lt_div_of_pos_left hΦs_pos hΦt_pos hΦt_lt1
      have h1Λt_lt_1 : 1 - lambdaRatio φ s t < 1 - lambdaRatio φ s 1 := by linarith
      have h1Λη_le_t : 1 - lambdaRatio φ s η ≤ 1 - lambdaRatio φ s t := by linarith
      have h1Λt_lt1 : 1 - lambdaRatio φ s t < 1 := by
        have hΛt_pos : 0 < lambdaRatio φ s t := by
          rw [lambdaRatio_def]
          exact div_pos hΦs_pos hΦt_pos
        linarith
      have hterm1 : (1 - lambdaRatio φ s t) ^ (α - 1) < (1 - lambdaRatio φ s 1) ^ (α - 2) := by
        have hp1 : (1 - lambdaRatio φ s t) ^ (α - 2) < (1 - lambdaRatio φ s 1) ^ (α - 2) :=
          Real.rpow_lt_rpow h1Λt_nn h1Λt_lt_1 hα2
        exact (hrpow_mono_exp h1Λt_nn h1Λt_lt1).trans_lt hp1
      have hterm2 : (1 - lambdaRatio φ s η) ^ (α - 1) ≤ (1 - lambdaRatio φ s t) ^ (α - 1) :=
        Real.rpow_le_rpow h1Λη_nn h1Λη_le_t (by linarith)
      have hrew : A * (1 - lambdaRatio φ s 1) ^ (α - 2) -
          B * (1 - lambdaRatio φ s η) ^ (α - 1) -
          (A - B) * (1 - lambdaRatio φ s t) ^ (α - 1) =
          A * ((1 - lambdaRatio φ s 1) ^ (α - 2) - (1 - lambdaRatio φ s t) ^ (α - 1)) +
          B * ((1 - lambdaRatio φ s t) ^ (α - 1) - (1 - lambdaRatio φ s η) ^ (α - 1)) := by ring
      rw [hrew]
      exact add_pos_of_pos_of_nonneg (mul_pos hA_pos (sub_pos.mpr hterm1))
        (mul_nonneg hB_nn (sub_nonneg.mpr hterm2))
    · -- Case 2: t < η
      have htη : t < η := lt_of_not_ge hηt
      have hΦt_lt_η : phiShift φ t < phiShift φ η := by
        simp only [phiShift_def]
        exact sub_lt_sub_right (hφ.strictMonoOn ht_cc hη_cc htη) _
      have hΛη_lt_t : lambdaRatio φ s η < lambdaRatio φ s t := by
        simp only [lambdaRatio_def]
        exact div_lt_div_of_pos_left hΦs_pos hΦt_pos hΦt_lt_η
      have h1Λt_lt_η : 1 - lambdaRatio φ s t < 1 - lambdaRatio φ s η := by linarith
      have hΛ1_le_η : lambdaRatio φ s 1 ≤ lambdaRatio φ s η := by
        simp only [lambdaRatio_def]
        exact div_le_div_of_nonneg_left hΦs_pos.le hΦη_pos hΦη_le1
      have h1Λη_le_1 : 1 - lambdaRatio φ s η ≤ 1 - lambdaRatio φ s 1 := by linarith
      have h1Λη_lt1 : 1 - lambdaRatio φ s η < 1 := by
        have hΛη_pos : 0 < lambdaRatio φ s η := by
          rw [lambdaRatio_def]
          exact div_pos hΦs_pos hΦη_pos
        linarith
      have h1Λη_pos : 0 < 1 - lambdaRatio φ s η := h1Λt_nn.trans_lt h1Λt_lt_η
      have hAB_pos : 0 < A - B := sub_pos.mpr hBA
      have hp_tη : (1 - lambdaRatio φ s t) ^ (α - 1) < (1 - lambdaRatio φ s η) ^ (α - 1) :=
        Real.rpow_lt_rpow h1Λt_nn h1Λt_lt_η (by linarith)
      have hstep1 : A * (1 - lambdaRatio φ s 1) ^ (α - 2) -
          B * (1 - lambdaRatio φ s η) ^ (α - 1) -
          (A - B) * (1 - lambdaRatio φ s η) ^ (α - 1) <
          A * (1 - lambdaRatio φ s 1) ^ (α - 2) -
          B * (1 - lambdaRatio φ s η) ^ (α - 1) -
          (A - B) * (1 - lambdaRatio φ s t) ^ (α - 1) := by
        nlinarith
      have hstep2 : 0 < A * ((1 - lambdaRatio φ s 1) ^ (α - 2) -
          (1 - lambdaRatio φ s η) ^ (α - 1)) := by
        refine mul_pos hA_pos (sub_pos.mpr ?_)
        have h1' : (1 - lambdaRatio φ s η) ^ (α - 1) < (1 - lambdaRatio φ s η) ^ (α - 2) :=
          hrpow_lt_exp h1Λη_pos h1Λη_lt1
        have h2' : (1 - lambdaRatio φ s η) ^ (α - 2) ≤ (1 - lambdaRatio φ s 1) ^ (α - 2) :=
          Real.rpow_le_rpow h1Λη_pos.le h1Λη_le_1 hα2.le
        exact h1'.trans_le h2'
      linarith
  · -- Branch 2: t ≤ s ≤ η
    have hsη : s ≤ η := h2.2
    have h1Λη_nn : 0 ≤ 1 - lambdaRatio φ s η := by
      rw [lambdaRatio_def]
      exact sub_nonneg.mpr ((div_le_one hΦη_pos).mpr
        (phiShift_le_phiShift (hφ.strictMonoOn.monotoneOn hs_cc hη_cc hsη)))
    have h1Λη_lt1 : 1 - lambdaRatio φ s η < 1 := by
      have hΛη_pos : 0 < lambdaRatio φ s η := by
        rw [lambdaRatio_def]
        exact div_pos hΦs_pos hΦη_pos
      linarith
    have hΛ1_le_η : lambdaRatio φ s 1 ≤ lambdaRatio φ s η := by
      simp only [lambdaRatio_def]
      exact div_le_div_of_nonneg_left hΦs_pos.le hΦη_pos hΦη_le1
    have h1Λη_le_1 : 1 - lambdaRatio φ s η ≤ 1 - lambdaRatio φ s 1 := by linarith
    have hbeta_eq : (phiShift φ t) ^ (α - 1) * (β * (φ η - φ s) ^ (α - 1)) =
        (phiShift φ t) ^ (α - 1) * (B * (1 - lambdaRatio φ s η) ^ (α - 1)) := by
      rw [hrpow_id η hΦη_pos, Real.mul_rpow hΦη_pos.le h1Λη_nn]
      dsimp only [B]
      ring
    rw [hmain_eq, hbeta_eq, ← mul_sub]
    refine mul_pos hΦt_pow_pos ?_
    have h1' : (1 - lambdaRatio φ s η) ^ (α - 1) ≤ (1 - lambdaRatio φ s η) ^ (α - 2) :=
      hrpow_mono_exp h1Λη_nn h1Λη_lt1
    have h2' : (1 - lambdaRatio φ s η) ^ (α - 2) ≤ (1 - lambdaRatio φ s 1) ^ (α - 2) :=
      Real.rpow_le_rpow h1Λη_nn h1Λη_le_1 hα2.le
    have hB_le :
        B * (1 - lambdaRatio φ s η) ^ (α - 1) ≤ B * (1 - lambdaRatio φ s 1) ^ (α - 2) :=
      mul_le_mul_of_nonneg_left (h1'.trans h2') hB_nn
    have hBA_lt :
        B * (1 - lambdaRatio φ s 1) ^ (α - 2) < A * (1 - lambdaRatio φ s 1) ^ (α - 2) :=
      mul_lt_mul_of_pos_right hBA (Real.rpow_pos_of_pos h1Λ1_pos _)
    linarith
  · -- Branch 3: η ≤ s ≤ t
    have hst : s ≤ t := h3.2
    have h1Λt_nn : 0 ≤ 1 - lambdaRatio φ s t := by
      rw [lambdaRatio_def]
      exact sub_nonneg.mpr ((div_le_one hΦt_pos).mpr
        (phiShift_le_phiShift (hφ.strictMonoOn.monotoneOn hs_cc ht_cc hst)))
    have h1Λt_lt1 : 1 - lambdaRatio φ s t < 1 := by
      have hΛt_pos : 0 < lambdaRatio φ s t := by
        rw [lambdaRatio_def]
        exact div_pos hΦs_pos hΦt_pos
      linarith
    have hΛ1_lt_t : lambdaRatio φ s 1 < lambdaRatio φ s t := by
      simp only [lambdaRatio_def]
      exact div_lt_div_of_pos_left hΦs_pos hΦt_pos hΦt_lt1
    have h1Λt_lt_1 : 1 - lambdaRatio φ s t < 1 - lambdaRatio φ s 1 := by linarith
    have ht_eq : muConst φ α β η * (φ t - φ s) ^ (α - 1) =
        (phiShift φ t) ^ (α - 1) * ((A - B) * (1 - lambdaRatio φ s t) ^ (α - 1)) := by
      rw [hrpow_id t hΦt_pos, Real.mul_rpow hΦt_pos.le h1Λt_nn]
      rw [muConst_def]
      dsimp only [A, B]
      ring
    rw [hmain_eq, ht_eq, ← mul_sub]
    refine mul_pos hΦt_pow_pos ?_
    have hterm : (1 - lambdaRatio φ s t) ^ (α - 1) < (1 - lambdaRatio φ s 1) ^ (α - 2) :=
      (hrpow_mono_exp h1Λt_nn h1Λt_lt1).trans_lt (Real.rpow_lt_rpow h1Λt_nn h1Λt_lt_1 hα2)
    have hrew : A * (1 - lambdaRatio φ s 1) ^ (α - 2) -
        (A - B) * (1 - lambdaRatio φ s t) ^ (α - 1) =
        A * ((1 - lambdaRatio φ s 1) ^ (α - 2) - (1 - lambdaRatio φ s t) ^ (α - 1)) +
        B * (1 - lambdaRatio φ s t) ^ (α - 1) := by ring
    rw [hrew]
    exact add_pos_of_pos_of_nonneg (mul_pos hA_pos (sub_pos.mpr hterm))
      (mul_nonneg hB_nn (Real.rpow_nonneg h1Λt_nn _))
  · -- Branch 4: max η t ≤ s
    have h1s_pos : 0 < φ 1 - φ s := sub_pos.mpr (hφ.strictMonoOn hs_cc h1_cc hs.2)
    exact mul_pos hΦt_pow_pos
      (mul_pos (mul_pos (by linarith) hd1_pos) (Real.rpow_pos_of_pos h1s_pos _))

/-- Nonnegativity of $\mathcal{G}(t, s)$ on $[0, 1] \times [0, 1]$, obtained by continuous
extension from $(0, 1) \times (0, 1)$. -/
theorem lem1_4_nonneg {φ : ℝ → ℝ} {α β η t s : ℝ}
    (hφ : IsPsiScale φ 0 1) (hα_lo : 2 < α)
    (hη : η ∈ Ioc 0 1) (hβ0 : 0 ≤ β)
    (hβ_lt : β < (α - 1) * deriv φ 1 * (phiShift φ 1) ^ (α - 2) / (phiShift φ η) ^ (α - 1))
    (ht : t ∈ Icc 0 1) (hs : s ∈ Icc 0 1) :
    0 ≤ greensFun φ α β η t s := by
  have hcont := lem1_4_continuousOn hφ hα_lo hη (β := β)
  have hclos : closure (Ioo (0 : ℝ) 1 ×ˢ Ioo (0 : ℝ) 1) = Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) 1 := by
    rw [closure_prod_eq, closure_Ioo zero_ne_one]
  have hmem_clos : (t, s) ∈ closure (Ioo (0 : ℝ) 1 ×ˢ Ioo (0 : ℝ) 1) := hclos.symm ▸ ⟨ht, hs⟩
  obtain ⟨seq, hseq_mem, hseq_lim⟩ := mem_closure_iff_seq_limit.mp hmem_clos
  have hseq_cc : ∀ n, seq n ∈ Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) 1 := fun n ↦
    ⟨Ioo_subset_Icc_self (hseq_mem n).1, Ioo_subset_Icc_self (hseq_mem n).2⟩
  have hlim_val : Tendsto (fun n ↦ greensFun φ α β η (seq n).1 (seq n).2) atTop
      (nhds (greensFun φ α β η t s)) :=
    (hcont (t, s) ⟨ht, hs⟩).tendsto.comp
      (tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ hseq_lim
        (Eventually.of_forall hseq_cc))
  exact ge_of_tendsto hlim_val (Eventually.of_forall fun n ↦
    (lem1_4_pos hφ hα_lo hη hβ0 hβ_lt (hseq_mem n).1 (hseq_mem n).2).le)

/-- Uniform upper bound for the Green's function: for any $2 < \alpha$, $\eta \in (0, 1]$,
`IsPsiScale φ 0 1` with $\varphi([0, 1]) \subseteq [0, 1]$, and
$0 \le \beta < (\alpha - 1)\varphi'(1)\frac{[\Phi(1)]^{\alpha - 2}}{[\Phi(\eta)]^{\alpha - 1}}$,
we have $\mathcal{G}(t, s) \le
\frac{(\alpha - 1)\varphi'(1)(\varphi(1) - \varphi(s))^{\alpha - 2}}{\mu \Gamma(\alpha)}$
for all $t, s \in [0, 1]$. -/
theorem lem1_4_le {φ : ℝ → ℝ} {α β η t s : ℝ}
    (hφ : IsPsiScale φ 0 1) (hφ_ran : ∀ x ∈ Icc 0 1, φ x ∈ Icc 0 1)
    (hα_lo : 2 < α) (hη : η ∈ Ioc 0 1) (hβ0 : 0 ≤ β)
    (hβ_lt : β < (α - 1) * deriv φ 1 * (phiShift φ 1) ^ (α - 2) / (phiShift φ η) ^ (α - 1))
    (ht : t ∈ Icc 0 1) (hs : s ∈ Icc 0 1) :
    greensFun φ α β η t s ≤
      (α - 1) * deriv φ 1 * (φ 1 - φ s) ^ (α - 2) / (muConst φ α β η * Real.Gamma α) := by
  have hη_cc : η ∈ Icc (0 : ℝ) 1 := Ioc_subset_Icc_self hη
  have h0_cc : (0 : ℝ) ∈ Icc (0 : ℝ) 1 := ⟨le_rfl, zero_le_one⟩
  have h1_cc : (1 : ℝ) ∈ Icc (0 : ℝ) 1 := ⟨zero_le_one, le_rfl⟩
  have hΦη_pos : 0 < phiShift φ η := by
    rw [phiShift_def]
    exact sub_pos.mpr (hφ.strictMonoOn h0_cc hη_cc hη.1)
  have hμ_pos : 0 < muConst φ α β η := by
    have hlt := (lt_div_iff₀ (Real.rpow_pos_of_pos hΦη_pos _)).mp hβ_lt
    rw [muConst_def]
    exact sub_pos.mpr hlt
  have hGam_pos : 0 < Real.Gamma α := Real.Gamma_pos_of_pos (by linarith)
  have hden_pos : 0 < muConst φ α β η * Real.Gamma α := mul_pos hμ_pos hGam_pos
  have hΦt_nn : 0 ≤ phiShift φ t := by
    rw [phiShift_def]
    exact sub_nonneg.mpr (hφ.strictMonoOn.monotoneOn h0_cc ht ht.1)
  have hΦt_le1 : phiShift φ t ≤ 1 := by
    have hφ0 := (hφ_ran 0 h0_cc).1
    have hφt := (hφ_ran t ht).2
    rw [phiShift_def]
    linarith
  have hΦt_pow_nn : 0 ≤ (phiShift φ t) ^ (α - 1) := Real.rpow_nonneg hΦt_nn _
  have hΦt_pow_le1 : (phiShift φ t) ^ (α - 1) ≤ 1 := Real.rpow_le_one hΦt_nn hΦt_le1 (by linarith)
  rw [greensFun_eq_sum]
  have hsub1_nn :
      0 ≤ if s ≤ η then (phiShift φ t) ^ (α - 1) * (β * (φ η - φ s) ^ (α - 1)) else 0 := by
    split_ifs with hsη
    · have hηs_nn : 0 ≤ φ η - φ s :=
        sub_nonneg.mpr (hφ.strictMonoOn.monotoneOn hs hη_cc hsη)
      exact mul_nonneg hΦt_pow_nn (mul_nonneg hβ0 (Real.rpow_nonneg hηs_nn _))
    · exact le_rfl
  have hsub2_nn : 0 ≤ if s ≤ t then muConst φ α β η * (φ t - φ s) ^ (α - 1) else 0 := by
    split_ifs with hst
    · exact mul_nonneg hμ_pos.le
        (Real.rpow_nonneg (sub_nonneg.mpr (hφ.strictMonoOn.monotoneOn hs ht hst)) _)
    · exact le_rfl
  have hcoeff_nn : 0 ≤ (α - 1) * deriv φ 1 * (φ 1 - φ s) ^ (α - 2) := by
    refine mul_nonneg (mul_nonneg (by linarith) (hφ.deriv_pos 1 h1_cc).le) ?_
    exact Real.rpow_nonneg (sub_nonneg.mpr (hφ.strictMonoOn.monotoneOn hs h1_cc hs.2)) _
  have hnum_le : (phiShift φ t) ^ (α - 1) * ((α - 1) * deriv φ 1 * (φ 1 - φ s) ^ (α - 2)) -
      (if s ≤ η then (phiShift φ t) ^ (α - 1) * (β * (φ η - φ s) ^ (α - 1)) else 0) -
      (if s ≤ t then muConst φ α β η * (φ t - φ s) ^ (α - 1) else 0) ≤
      (α - 1) * deriv φ 1 * (φ 1 - φ s) ^ (α - 2) := by
    have hmul_le : (phiShift φ t) ^ (α - 1) * ((α - 1) * deriv φ 1 * (φ 1 - φ s) ^ (α - 2)) ≤
        (α - 1) * deriv φ 1 * (φ 1 - φ s) ^ (α - 2) :=
      mul_le_of_le_one_left hcoeff_nn hΦt_pow_le1
    linarith
  have hdiv : (1 / (muConst φ α β η * Real.Gamma α)) *
      ((phiShift φ t) ^ (α - 1) * ((α - 1) * deriv φ 1 * (φ 1 - φ s) ^ (α - 2)) -
        (if s ≤ η then (phiShift φ t) ^ (α - 1) * (β * (φ η - φ s) ^ (α - 1)) else 0) -
        (if s ≤ t then muConst φ α β η * (φ t - φ s) ^ (α - 1) else 0)) ≤
      (1 / (muConst φ α β η * Real.Gamma α)) *
        ((α - 1) * deriv φ 1 * (φ 1 - φ s) ^ (α - 2)) :=
    mul_le_mul_of_nonneg_left hnum_le (div_nonneg zero_le_one hden_pos.le)
  exact hdiv.trans_eq (by ring)

/-- Supremum upper bound for the Green's function over $t \in [0, 1]$: for any $2 < \alpha$,
$\eta \in (0, 1]$, `IsPsiScale φ 0 1` with $\varphi([0, 1]) \subseteq [0, 1]$,
$0 \le \beta < (\alpha - 1)\varphi'(1)\frac{[\Phi(1)]^{\alpha - 2}}{[\Phi(\eta)]^{\alpha - 1}}$,
and $s \in [0, 1]$, we have
$\sup_{t \in [0, 1]} \mathcal{G}(t, s) \le
\frac{(\alpha - 1)\varphi'(1)(\varphi(1) - \varphi(s))^{\alpha - 2}}{\mu \Gamma(\alpha)}$. -/
theorem lem1_4_sSup_le {φ : ℝ → ℝ} {α β η s : ℝ}
    (hφ : IsPsiScale φ 0 1) (hφ_ran : ∀ x ∈ Icc 0 1, φ x ∈ Icc 0 1)
    (hα_lo : 2 < α) (hη : η ∈ Ioc 0 1) (hβ0 : 0 ≤ β)
    (hβ_lt : β < (α - 1) * deriv φ 1 * (phiShift φ 1) ^ (α - 2) / (phiShift φ η) ^ (α - 1))
    (hs : s ∈ Icc 0 1) :
    sSup ((fun t ↦ greensFun φ α β η t s) '' Icc 0 1) ≤
      (α - 1) * deriv φ 1 * (φ 1 - φ s) ^ (α - 2) / (muConst φ α β η * Real.Gamma α) := by
  refine csSup_le ⟨greensFun φ α β η 0 s, 0, ⟨le_rfl, zero_le_one⟩, rfl⟩ ?_
  rintro _ ⟨t, ht, rfl⟩
  exact lem1_4_le hφ hφ_ran hα_lo hη hβ0 hβ_lt ht hs

end GreensFunction

end Papers.arxiv_2106_00045
