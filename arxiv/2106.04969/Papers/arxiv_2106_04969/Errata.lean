module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Stelios Louka, Christos Kourtellaris,
   Charalambos D. Charalambous, "Feedback Capacity Formulas of AGN Channels Driven by
   Nonstationary Autoregressive Moving Average Noise", arXiv:2106.04969 (v1),
   https://arxiv.org/abs/2106.04969. Original paper copyright (c) 2021 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2106_04969.ClosedFormCapacity
public import Papers.arxiv_2106_04969.NonFeedbackRate
public import Papers.arxiv_2106_04969.AsymptoticStationarity

import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-!
# Source Statement Discrepancies and Counterexamples

Compiling counterexamples on genuine model carriers and references to repaired theorems for the
three compiled statement discrepancies in `arXiv:2106.04969v1`
(`FB_Capacity_AGN_ARMA_Noise_2021-02-02.tex`):

1. **Theorem `\ref{thm_ric}` (1)–(2) (Section 2.2, lines 782–785)**:
   At the $K_Z^\infty = 0$ boundary with $|\Lambda^\infty - a| > 1$ and
   $\Lambda^\infty + c - a \neq 0$, the zero-initialized DRE converges to the non-stabilizing ARE
   solution $K^\infty = 0$ even though stabilizability fails, while a unique positive stabilizing
   ARE solution also exists.
2. **Theorem `\ref{thmf}` (Section 2.3, lines 813–829)**:
   The admissible strategy set ${\cal P}^\infty(\kappa)$ is already nonempty at $\kappa = 0$, and
   for $0 < \kappa \le \kappa_{\min}^*$ (with $|c| > 1$, $a \neq c$) the supremum over
   ${\cal P}^\infty(\kappa)$ is not attained by any maximum element inside
   ${\cal P}^\infty(\kappa)$.
3. **Theorem `\ref{theo:eva}` (`\ref{kmin}`, `\ref{reg.1}`–`\ref{reg.2}`, and line 860, Section 2.3,
   lines 838–860)**:
   The printed threshold $\kappa_{\min}$ has the opposite sign on $2ac - ac^3 - c^2$ (allowing
   $K_Z^{\infty,*} < 0$ inside printed Regime A); the parameter restrictions to Regimes A and B (and
   $c \neq \pm\sqrt{2}$) are unnecessary; and admissible feedback strategies strictly outperforming
   i.i.d. nonfeedback inputs exist outside Regimes A and B as well as for
   $0 < \kappa \le \kappa_{\min}^*$ whenever $a \neq c$ and $ac \neq 1$.

## Main declarations

- `Papers.arxiv_2106_04969.thm_ric_part1_counterexample`:
  concrete counterexample to the unguarded equivalence in Theorem `\ref{thm_ric}` (1).
- `Papers.arxiv_2106_04969.thm_ric_part2_counterexample`:
  concrete counterexample to the unguarded equivalence in Theorem `\ref{thm_ric}` (2).
- `Papers.arxiv_2106_04969.thmf_zero_power_nonempty_counterexample`,
  `Papers.arxiv_2106_04969.thmf_no_maximizer_counterexample`:
  concrete counterexamples to the $\kappa > 0$ and maximum-element assumptions in
  Theorem `\ref{thmf}`.
- `Papers.arxiv_2106_04969.theo_eva_outside_regimes_counterexample`,
  `Papers.arxiv_2106_04969.theo_eva_sqrt_two_counterexample`,
  `Papers.arxiv_2106_04969.theo_eva_complement_feedback_gain_counterexample`:
  concrete counterexamples to `\ref{reg.1}`–`\ref{reg.2}` and line 860 of Theorem `\ref{theo:eva}`
  (complementing `paperKappaMin_counterexample`).

## Source correspondence

- Section 2.2 (Theorem `\ref{thm_ric}` (1)–(2)) and Section 2.3 (Theorem `\ref{thmf}`,
  Theorem `\ref{theo:eva}`, `\ref{reg.1}`, `\ref{reg.2}`, `\ref{kmin}`, and line 860) of
  `FB_Capacity_AGN_ARMA_Noise_2021-02-02.tex`.
-/

public section

open scoped Topology

namespace Papers.arxiv_2106_04969

/-! ### 1. Counterexamples to Theorem `\ref{thm_ric}` (1)–(2) -/

section RiccatiErrata

/-- Counterexample to Theorem `\ref{thm_ric}` (1): for $(a, c, K_W, \Lambda^\infty, K_Z^\infty) =
(0, 1/2, 1, 2, 0)$, detectability and unit-circle controllability hold and stabilizability fails,
yet the zero-initialized DRE sequence vanishes identically and converges to the non-stabilizing
ARE solution $K^\infty = 0$. -/
theorem thm_ric_part1_counterexample :
    IsDetectable 0 (1 / 2) 2 ∧
      IsUnitCircleControllable 0 (1 / 2) 1 2 0 ∧
      ¬ IsStabilizable 0 (1 / 2) 1 2 0 ∧
      (∀ k : ℕ, tiDreSeq 0 (1 / 2) 1 0 2 0 k = 0) ∧
      Filter.Tendsto (tiDreSeq 0 (1 / 2) 1 0 2 0) Filter.atTop (𝓝 0) ∧
      isARESol 0 (1 / 2) 1 2 0 0 ∧
      ¬ isStabilizingARE 0 (1 / 2) 1 2 0 0 := by
  have hdet : IsDetectable 0 (1 / 2) 2 := by
    rw [isDetectable_iff]
    left
    rw [obsMatrixC_apply]
    norm_num
  have hucc : IsUnitCircleControllable 0 (1 / 2) 1 2 0 := by
    rw [isUnitCircleControllable_iff (by norm_num) le_rfl]
    right
    norm_num
  have hnstab : ¬ IsStabilizable 0 (1 / 2) 1 2 0 := by
    rw [isStabilizable_iff (by norm_num) le_rfl]
    norm_num
  have hseq : ∀ k : ℕ, tiDreSeq 0 (1 / 2) 1 0 2 0 k = 0 :=
    tiDreSeq_zero_kZ_zero (by norm_num)
  have htend : Filter.Tendsto (tiDreSeq 0 (1 / 2) 1 0 2 0) Filter.atTop (𝓝 0) :=
    tendsto_const_nhds.congr (fun k ↦ (hseq k).symm)
  have hare : isARESol 0 (1 / 2) 1 2 0 0 := isARESol_zero_kZ_zero (by norm_num)
  have hnstabARE : ¬ isStabilizingARE 0 (1 / 2) 1 2 0 0 := by
    rw [isStabilizingARE_zero_kZ_zero_iff (by norm_num)]
    norm_num
  exact ⟨hdet, hucc, hnstab, hseq, htend, hare, hnstabARE⟩

/-- Counterexample to Theorem `\ref{thm_ric}` (2): for $(a, c, K_W, \Lambda^\infty, K_Z^\infty) =
(0, 1/2, 1, 2, 0)$, detectability and unit-circle controllability hold and stabilizability fails,
yet there still exists a unique stabilizing nonnegative ARE solution $K^\infty = 12/25 > 0$. -/
theorem thm_ric_part2_counterexample :
    IsDetectable 0 (1 / 2) 2 ∧
      IsUnitCircleControllable 0 (1 / 2) 1 2 0 ∧
      ¬ IsStabilizable 0 (1 / 2) 1 2 0 ∧
      (∃! K : ℝ, isStabilizingARE 0 (1 / 2) 1 2 0 K) := by
  obtain ⟨hdet, hucc, hnstab, _, _, _, hnstab0⟩ := thm_ric_part1_counterexample
  obtain ⟨_, _, hstabPos, _, _⟩ :=
    exists_pos_isStabilizingARE_of_kZ_zero_of_one_lt_abs (a := 0) (c := 1 / 2) (kW := 1)
      (lam := 2) (by norm_num) hdet (by norm_num)
  refine ⟨hdet, hucc, hnstab, ⟨12 / 25, ?_, ?_⟩⟩
  · convert hstabPos using 1
    rw [obsMatrixC_apply]
    norm_num
  · intro K hK
    have hpoly := ((isARESol_iff_poly (by norm_num) le_rfl).mp hK.1).2
    rw [obsMatrixC_apply] at hpoly
    have hfac : K * (25 * K - 12) = 0 := by linarith
    rcases mul_eq_zero.mp hfac with rfl | hlin
    · exact absurd hK hnstab0
    · linarith

end RiccatiErrata

/-! ### 2. Counterexamples to Theorem `\ref{thmf}` -/

section TheoremFErrata

/-- Counterexample to the $\kappa > 0$ requirement in Theorem `\ref{thmf}`: even at $\kappa = 0$,
${\cal P}^\infty(0)$ is nonempty (containing $(a, 0)$) and every admissible strategy attains
`tiFeedbackCapacity = 0`. -/
theorem thmf_zero_power_nonempty_counterexample :
    (admissibleSetPower 0 2 1 0).Nonempty ∧
      ∀ p ∈ admissibleSetPower 0 2 1 0, tiRate 0 2 1 p = tiFeedbackCapacity 0 2 1 0 := by
  refine ⟨⟨(0, 0), a_zero_mem_admissibleSetPower (by norm_num) le_rfl⟩, ?_⟩
  intro p hp
  have hle := le_tiFeedbackCapacity (by norm_num) le_rfl hp
  have hge := tiRate_nonneg (by norm_num) hp.1
  rw [tiFeedbackCapacity_zero_power (by norm_num)] at hle ⊢
  linarith

private lemma are_poly_021 {lam kZ K : ℝ} (hkZ : 0 ≤ kZ)
    (hARE : isARESol 0 2 1 lam kZ K) :
    (lam + 2) ^ 2 * K ^ 2 - (lam ^ 2 - 1 + 3 * kZ) * K - kZ = 0 := by
  have hp := ((isARESol_iff_poly (by norm_num) hkZ).mp hARE).2
  rw [obsMatrixC_apply] at hp
  linarith

private lemma innovVar_021_eq (lam kZ K : ℝ) :
    innovVar 0 2 1 K lam kZ = (lam ^ 2 * K + kZ) + 4 * (lam + 1) * K + 1 := by
  rw [innovVar_apply]
  ring

private lemma exists_strictly_better_of_slack_021 {lam kZ : ℝ} (hkZ : 0 < kZ)
    (hp : (lam, kZ) ∈ admissibleSetPower 0 2 1 (1 / 6))
    (hslack : powerObj lam kZ (uniqueStabilizingARE 0 2 1 lam kZ) < 1 / 6) :
    ∃ q ∈ admissibleSetPower 0 2 1 (1 / 6), tiRate 0 2 1 (lam, kZ) < tiRate 0 2 1 q := by
  by_cases hlam0 : lam = 0
  · subst hlam0
    have hmem0 : (0, 1 / 6) ∈ admissibleSetPower 0 2 1 (1 / 6) :=
      (zero_kappa_mem_admissibleSetPower (a := 0) (c := 2) (kW := 1) (κ := 1 / 6)
        (by norm_num) (by norm_num) (Or.inl (by norm_num))).1
    have hlt : tiRate 0 2 1 (0, 1 / 6) < tiFeedbackCapacity 0 2 1 (1 / 6) :=
      tiRate_zero_lt_tiFeedbackCapacity_of_mul_ne_one (by norm_num) (by norm_num) (by norm_num)
        (by norm_num)
    rw [tiFeedbackCapacity_def] at hlt
    obtain ⟨_, ⟨q, hq, rfl⟩, hq_gt⟩ :=
      exists_lt_of_lt_csSup ((admissibleSetPower_nonempty (by norm_num) (by norm_num)).image _) hlt
    have hkZ_le : kZ ≤ 1 / 6 := by simpa [powerObj_apply] using hp.2
    have hmono : tiRate 0 2 1 (0, kZ) ≤ tiRate 0 2 1 (0, 1 / 6) := by
      have hK_le : uniqueStabilizingARE 0 2 1 0 kZ ≤ uniqueStabilizingARE 0 2 1 0 (1 / 6) := by
        have ht1 := uniqueStabilizingARE_tendsto (a := 0) (c := 2) (kW := 1) (lam := 0)
          (by norm_num) hkZ.le hp.1.2.1 hp.1.2.2 le_rfl
        have ht2 := uniqueStabilizingARE_tendsto (a := 0) (c := 2) (kW := 1) (lam := 0)
          (by norm_num) (by norm_num) hmem0.1.2.1 hmem0.1.2.2 le_rfl
        refine le_of_tendsto_of_tendsto ht1 ht2 (Filter.Eventually.of_forall fun n ↦ ?_)
        induction n with
        | zero => simp
        | succ n ih =>
            rw [tiDreSeq_succ, tiDreSeq_succ]
            have h1 := dreStep_mono (a := 0) (c := 2) (kW := 1) (lam := 0) (kZ := kZ)
              (by norm_num : (0 : ℝ) < 1) hkZ.le
              (tiDreSeq_nonneg (a := 0) (c := 2) (kW := 1) (K₀ := 0) (lam := 0) (kZ := kZ)
                (by norm_num) le_rfl hkZ.le n) ih
            have h2 : dreStep 0 2 1 (tiDreSeq 0 2 1 0 0 (1 / 6) n) 0 kZ ≤
                dreStep 0 2 1 (tiDreSeq 0 2 1 0 0 (1 / 6) n) 0 (1 / 6) := by
              have hKnn := tiDreSeq_nonneg (a := 0) (c := 2) (kW := 1) (K₀ := 0) (lam := 0)
                (kZ := 1 / 6) (by norm_num) (by norm_num) (by norm_num) n
              rw [dreStep_apply, dreStep_apply, innovVar_apply, innovVar_apply]
              have hnum_nn : 0 ≤ (1 + 2 * tiDreSeq 0 2 1 0 0 (1 / 6) n * (0 + 2 - 0)) ^ 2 :=
                sq_nonneg _
              have hden1 : 0 < (0 + 2 - 0) ^ 2 * tiDreSeq 0 2 1 0 0 (1 / 6) n + kZ + 1 := by
                positivity
              have hden_le : (0 + 2 - 0) ^ 2 * tiDreSeq 0 2 1 0 0 (1 / 6) n + kZ + 1 ≤
                  (0 + 2 - 0) ^ 2 * tiDreSeq 0 2 1 0 0 (1 / 6) n + 1 / 6 + 1 := by linarith
              exact sub_le_sub_left
                (div_le_div_of_nonneg_left hnum_nn hden1 hden_le) _
            exact h1.trans h2
      have hK1 := uniqueStabilizingARE_nonneg (a := 0) (c := 2) (kW := 1) (lam := 0) (kZ := kZ)
        (by norm_num) hkZ.le hp.1.2.1 hp.1.2.2
      have hI1 := innovVar_pos (a := 0) (c := 2) (kW := 1) (lam := 0) (kZ := kZ)
        (by norm_num) hK1 hkZ.le
      rw [tiRate_apply, tiRate_apply, infoObj_apply, infoObj_apply]
      refine mul_le_mul_of_nonneg_left (Real.log_le_log (div_pos hI1 (by norm_num)) ?_)
        (by norm_num)
      rw [innovVar_apply, innovVar_apply]
      have h4 : (0 : ℝ) ≤ (0 + 2 - 0) ^ 2 := by norm_num
      have hmul := mul_le_mul_of_nonneg_left hK_le h4
      linarith
    exact ⟨q, hq, lt_of_le_of_lt hmono hq_gt⟩
  · set K := uniqueStabilizingARE 0 2 1 lam kZ
    have hK_nn : 0 ≤ K := uniqueStabilizingARE_nonneg (by norm_num) hkZ.le hp.1.2.1 hp.1.2.2
    have hARE := uniqueStabilizingARE_aresol (by norm_num) hkZ.le hp.1.2.1 hp.1.2.2
    have hpoly := are_poly_021 hkZ.le hARE
    dsimp only at hpoly
    have hK : 0 < K := by
      rcases hK_nn.eq_or_lt with h0 | hpos
      · have hK0 : uniqueStabilizingARE 0 2 1 lam kZ = 0 := h0.symm
        rw [hK0] at hpoly; linarith
      · exact hpos
    have hlam2_ne : lam + 2 ≠ 0 := by
      intro h0
      have hlam_eq : lam = -2 := by linarith
      have hK2_nn : 0 ≤ uniqueStabilizingARE 0 2 1 (-2) kZ :=
        uniqueStabilizingARE_nonneg (by norm_num) hkZ.le
          (by rw [← hlam_eq]; exact hp.1.2.1) (by rw [← hlam_eq]; exact hp.1.2.2)
      rw [hlam_eq] at hpoly
      nlinarith
    have hlam2_pos : 0 < (lam + 2) ^ 2 := sq_pos_iff.mpr hlam2_ne
    have hslack' : lam ^ 2 * K + kZ < 1 / 6 := by simpa [powerObj_apply] using hslack
    set gap := 1 / 6 - (lam ^ 2 * K + kZ)
    have hgap : 0 < gap := sub_pos.mpr hslack'
    have hden_pos : 0 < (lam + 2) ^ 2 * (2 * K + 1) + |lam ^ 2 - 1| + lam ^ 2 + 1 := by
      positivity
    set ε := min (gap / ((lam + 2) ^ 2 * (2 * K + 1) + |lam ^ 2 - 1| + lam ^ 2 + 1)) 1
    have hε : 0 < ε := lt_min (div_pos hgap hden_pos) zero_lt_one
    set K' := K + ε
    have hK' : 0 < K' := by linarith
    set kZ' := ((lam + 2) ^ 2 * K' ^ 2 - (lam ^ 2 - 1) * K') / (3 * K' + 1)
    have hkZ_eq : (3 * K + 1) * kZ = (lam + 2) ^ 2 * K ^ 2 - (lam ^ 2 - 1) * K := by linarith
    have hkZ'_eq : (3 * K' + 1) * kZ' = (lam + 2) ^ 2 * K' ^ 2 - (lam ^ 2 - 1) * K' := by
      dsimp [kZ']
      field_simp [(by positivity : 3 * K' + 1 ≠ 0)]
    have hkZ'_diff : (3 * K' + 1) * (kZ' - kZ) =
        ε * ((lam + 2) ^ 2 * (K' + K) - (lam ^ 2 - 1) - 3 * kZ) := by
      have h1 : (3 * K' + 1) * (kZ' - kZ) =
          (3 * K' + 1) * kZ' - (3 * K + 1) * kZ - 3 * (K' - K) * kZ := by ring
      rw [h1, hkZ'_eq, hkZ_eq]
      dsimp [K']
      ring
    have hpos_fac : 0 < (lam + 2) ^ 2 * (K' + K) - (lam ^ 2 - 1) - 3 * kZ := by
      have h1 : 3 * K * kZ < (lam + 2) ^ 2 * K ^ 2 - (lam ^ 2 - 1) * K := by linarith
      have h2 : K * (3 * kZ) < K * ((lam + 2) ^ 2 * K - (lam ^ 2 - 1)) := by linarith
      have h3 : 3 * kZ < (lam + 2) ^ 2 * K - (lam ^ 2 - 1) := lt_of_mul_lt_mul_left h2 hK.le
      have h4 : 0 < (lam + 2) ^ 2 * K' := by positivity
      linarith
    have hkZ_lt : kZ < kZ' := by
      have hmul_pos : 0 < (3 * K' + 1) * (kZ' - kZ) := by
        rw [hkZ'_diff]
        exact mul_pos hε hpos_fac
      linarith [pos_of_mul_pos_right hmul_pos (by positivity : 0 ≤ 3 * K' + 1)]
    have hkZ'_pos : 0 < kZ' := lt_trans hkZ hkZ_lt
    have hkZ'_sub_le : kZ' - kZ ≤ ε * ((lam + 2) ^ 2 * (2 * K + 1) + |lam ^ 2 - 1|) := by
      have hsub : (lam + 2) ^ 2 * (K' + K) - (lam ^ 2 - 1) - 3 * kZ ≤
          (lam + 2) ^ 2 * (2 * K + 1) + |lam ^ 2 - 1| := by
        have hK'_le : K' + K ≤ 2 * K + 1 := by
          dsimp [K']
          linarith [min_le_right
            (gap / ((lam + 2) ^ 2 * (2 * K + 1) + |lam ^ 2 - 1| + lam ^ 2 + 1)) 1]
        have h1 : (lam + 2) ^ 2 * (K' + K) ≤ (lam + 2) ^ 2 * (2 * K + 1) :=
          mul_le_mul_of_nonneg_left hK'_le (sq_nonneg _)
        have h2 : -(lam ^ 2 - 1) ≤ |lam ^ 2 - 1| := neg_le_abs _
        linarith
      have hge1 : 1 ≤ 3 * K' + 1 := by linarith
      have hmul1 : kZ' - kZ ≤ (3 * K' + 1) * (kZ' - kZ) :=
        le_mul_of_one_le_left (sub_nonneg.mpr hkZ_lt.le) hge1
      rw [hkZ'_diff] at hmul1
      exact hmul1.trans (mul_le_mul_of_nonneg_left hsub hε.le)
    have hpow' : lam ^ 2 * K' + kZ' ≤ 1 / 6 := by
      have hbound : ε * ((lam + 2) ^ 2 * (2 * K + 1) + |lam ^ 2 - 1| + lam ^ 2 + 1) ≤ gap :=
        (le_div_iff₀ hden_pos).mp (min_le_left _ _)
      have hdist : ε * ((lam + 2) ^ 2 * (2 * K + 1) + |lam ^ 2 - 1|) + lam ^ 2 * ε + ε =
          ε * ((lam + 2) ^ 2 * (2 * K + 1) + |lam ^ 2 - 1| + lam ^ 2 + 1) := by ring
      have hdiff : (lam ^ 2 * K' + kZ') - (lam ^ 2 * K + kZ) =
          lam ^ 2 * ε + (kZ' - kZ) := by
        change (lam ^ 2 * (K + ε) + kZ') - (lam ^ 2 * K + kZ) = _
        ring
      have hlam_nn : 0 ≤ lam ^ 2 * ε := mul_nonneg (sq_nonneg lam) hε.le
      have hgap_eq : gap = 1 / 6 - (lam ^ 2 * K + kZ) := rfl
      linarith [hdiff, hdist, hbound, hkZ'_sub_le, hlam_nn, hgap_eq]
    have hARE' : isARESol 0 2 1 lam kZ' K' := by
      rw [isARESol_iff_poly (by norm_num) hkZ'_pos.le]
      refine ⟨hK'.le, ?_⟩
      rw [obsMatrixC_apply]
      linarith
    have hstab' : IsStabilizable 0 2 1 lam kZ' :=
      (isStabilizable_iff (by norm_num) hkZ'_pos.le).mpr (Or.inl hkZ'_pos)
    have hKeq' : uniqueStabilizingARE 0 2 1 lam kZ' = K' :=
      (uniqueStabilizingARE_unique (by norm_num) hkZ'_pos.le hp.1.2.1 hstab' hARE').symm
    have hmem' : (lam, kZ') ∈ admissibleSetPower 0 2 1 (1 / 6) :=
      ⟨⟨hkZ'_pos.le, hp.1.2.1, hstab'⟩, by rw [powerObj_apply, hKeq']; exact hpow'⟩
    refine ⟨(lam, kZ'), hmem', ?_⟩
    rw [tiRate_apply, tiRate_apply, infoObj_apply, infoObj_apply, hKeq',
      innovVar_apply, innovVar_apply]
    dsimp only
    change (1 / 2 : ℝ) * Real.log (((lam + 2 - 0) ^ 2 * K + kZ + 1) / 1) <
      (1 / 2 : ℝ) * Real.log (((lam + 2 - 0) ^ 2 * K' + kZ' + 1) / 1)
    have hI_pos : 0 < (lam + 2 - 0) ^ 2 * K + kZ + 1 := by positivity
    have hsq_pos : 0 < (lam + 2 - 0) ^ 2 := by
      have hsq_eq : (lam + 2 - 0) ^ 2 = (lam + 2) ^ 2 := by ring
      rw [hsq_eq]
      exact hlam2_pos
    have hstep : (lam + 2 - 0) ^ 2 * K + kZ + 1 <
        (lam + 2 - 0) ^ 2 * K' + kZ' + 1 := by
      have hm : (lam + 2 - 0) ^ 2 * K < (lam + 2 - 0) ^ 2 * K' :=
        mul_lt_mul_of_pos_left (by dsimp [K']; linarith) hsq_pos
      linarith
    exact mul_lt_mul_of_pos_left
      (Real.log_lt_log (div_pos hI_pos (by norm_num))
        ((div_lt_div_iff_of_pos_right (by norm_num)).mpr hstep))
      (by norm_num)

private lemma exists_strictly_better_of_tight_pos_021 {lam kZ K : ℝ} (hkZ : 0 < kZ)
    (hK_def : K = uniqueStabilizingARE 0 2 1 lam kZ)
    (hK : 0 < K)
    (hpow_eq : lam ^ 2 * K + kZ = 1 / 6)
    (hquad_K : 4 * (lam ^ 2 + lam + 1) * K ^ 2 + (1 / 2 : ℝ) * K - 1 / 6 = 0)
    (hlam_le : 0 < lam) :
    ∃ q ∈ admissibleSetPower 0 2 1 (1 / 6), tiRate 0 2 1 (lam, kZ) < tiRate 0 2 1 q := by
  have hK_lt_sixth : K < 1 / 6 := by nlinarith [sq_nonneg lam]
  have hnum_neg : K / 2 - 1 / 6 < 0 := by linarith
  have h8K_gt : 4 * ((lam + 1) * K) < 8 * K + 1 / 2 := by
    by_contra hle
    push Not at hle
    have hlamK_gt : (1 / 8 : ℝ) < lam * K := by linarith only [hle, hK]
    have hquad_sq : (2 * K + 1 / 4) ^ 2 ≤ 1 / 6 := by
      have h1 : (1 / 16 : ℝ) ≤ 4 * (lam * K) ^ 2 := by nlinarith only [hlamK_gt]
      have h2 : (1 / 2 : ℝ) * K ≤ 4 * (lam * K) * K := by
        have := mul_le_mul_of_nonneg_right hlamK_gt.le hK.le
        linarith only [this]
      have h3 : (2 * K + 1 / 4) ^ 2 =
          (1 / 16 : ℝ) + (1 / 2 : ℝ) * K + 4 * K ^ 2 + (1 / 2 : ℝ) * K := by ring
      linarith only [hquad_K, h1, h2, h3]
    have hK_lt12 : K < 1 / 12 := by
      have hsq_lt : (2 * K + 1 / 4) ^ 2 < (5 / 12 : ℝ) ^ 2 := by linarith only [hquad_sq]
      have habs : 2 * K + 1 / 4 < 5 / 12 := by nlinarith only [hsq_lt, hK]
      linarith only [habs]
    have hlam2K_lt : lam ^ 2 * K < 1 / 6 := by linarith only [hpow_eq, hkZ]
    have hprod_lt : (lam * K) ^ 2 < (1 / 6 : ℝ) * (1 / 12) := by
      have h1 : (lam * K) ^ 2 = (lam ^ 2 * K) * K := by ring
      rw [h1]
      exact mul_lt_mul'' hlam2K_lt hK_lt12 (mul_nonneg (sq_nonneg lam) hK.le) hK.le
    nlinarith only [hlamK_gt, hprod_lt]
  obtain ⟨M, hM_def⟩ : ∃ x, x = (2 * K ^ 2 + 3 * K) / (4 * K ^ 4) + 1 := ⟨_, rfl⟩
  have hM_pos : 0 < M := by rw [hM_def]; positivity
  obtain ⟨δ, hδ_def⟩ : ∃ x, x = min (K / 2)
    (min (kZ / (M * (2 * lam + 3) + 1))
      (min (1 / M) (((8 * K + 1 / 2) - 4 * ((lam + 1) * K)) / 8))) := ⟨_, rfl⟩
  have hδ : 0 < δ := by
    rw [hδ_def]
    refine lt_min (by linarith) (lt_min (div_pos hkZ (by positivity))
      (lt_min (div_pos zero_lt_one hM_pos) ?_))
    linarith only [h8K_gt]
  obtain ⟨K', hK'_def⟩ : ∃ x, x = K - δ := ⟨_, rfl⟩
  have hK' : 0 < K' := by
    have hle : δ ≤ K / 2 := by rw [hδ_def]; exact min_le_left _ _
    rw [hK'_def]; linarith
  have hK'_lt_K : K' < K := by rw [hK'_def]; linarith
  obtain ⟨cK, hcK_def⟩ : ∃ x, x = 1 + (K / 2 - 1 / 6) / (4 * K ^ 2) := ⟨_, rfl⟩
  obtain ⟨cK', hcK'_def⟩ : ∃ x, x = 1 + (K' / 2 - 1 / 6) / (4 * K' ^ 2) := ⟨_, rfl⟩
  have hcK_eq : cK = -(lam ^ 2 + lam) := by
    rw [hcK_def]
    field_simp [hK.ne']
    linarith
  have hcK'_lt : cK' < cK := by
    rw [hcK'_def, hcK_def]
    have h1 : (K' / 2 - 1 / 6) / (4 * K' ^ 2) < (K / 2 - 1 / 6) / (4 * K' ^ 2) :=
      div_lt_div_of_pos_right (by linarith) (by positivity)
    have h2 : (K / 2 - 1 / 6) / (4 * K' ^ 2) < (K / 2 - 1 / 6) / (4 * K ^ 2) := by
      rw [div_lt_div_iff₀ (by positivity) (by positivity)]
      have hsq : K' ^ 2 < K ^ 2 := pow_lt_pow_left₀ hK'_lt_K hK'.le (by norm_num)
      nlinarith
    linarith
  obtain ⟨D', hD'_def⟩ : ∃ x, x = 1 - 4 * cK' := ⟨_, rfl⟩
  have hD'_gt : (2 * lam + 1) ^ 2 < D' := by
    rw [hD'_def]
    linarith [hcK_eq, hcK'_lt]
  have hD'_pos : 0 < D' := lt_trans (sq_pos_of_pos (by linarith)) hD'_gt
  obtain ⟨lam', hlam'_def⟩ : ∃ x, x = (-1 + √D') / 2 := ⟨_, rfl⟩
  have hsqrt_gt : 2 * lam + 1 < √D' := by
    rw [← Real.sqrt_sq (by linarith : 0 ≤ 2 * lam + 1)]
    exact Real.sqrt_lt_sqrt (sq_nonneg _) hD'_gt
  have hlam_lt : lam < lam' := by rw [hlam'_def]; linarith
  have hlam'_pos : 0 < lam' := lt_trans hlam_le hlam_lt
  have hlam'_quad : lam' ^ 2 + lam' + cK' = 0 := by
    rw [hlam'_def]
    have hsq : √D' ^ 2 = D' := Real.sq_sqrt hD'_pos.le
    rw [hD'_def] at hsq ⊢
    linear_combination (1 / 4 : ℝ) * hsq
  have hquad_K' : 4 * (lam' ^ 2 + lam' + 1) * K' ^ 2 + (1 / 2 : ℝ) * K' - 1 / 6 = 0 := by
    have h1 : 4 * K' ^ 2 * (lam' ^ 2 + lam' + cK') = 0 := by rw [hlam'_quad, mul_zero]
    rw [hcK'_def] at h1
    field_simp [hK'.ne'] at h1
    linarith
  have hlam'_diff_lt : lam' - lam < M * δ := by
    have hdiff_id : (lam' - lam) * (lam' + lam + 1) = cK - cK' := by linarith [hcK_eq]
    have hsum_gt : 1 < lam' + lam + 1 := by linarith
    have hc_diff : cK - cK' < M * δ := by
      rw [hcK_def, hcK'_def]
      rw [add_sub_add_left_eq_sub, div_sub_div _ _ (by positivity) (by positivity)]
      rw [div_lt_iff₀ (by positivity)]
      have hnum_eq :
          (K / 2 - 1 / 6) * (4 * K' ^ 2) - 4 * K ^ 2 * (K' / 2 - 1 / 6) =
            δ * (-2 * K * K' + (2 / 3 : ℝ) * (K + K')) := by
        rw [hK'_def]; ring
      rw [hnum_eq]
      have hK'_ge : K / 2 ≤ K' := by
        have hle : δ ≤ K / 2 := by rw [hδ_def]; exact min_le_left _ _
        rw [hK'_def]; linarith only [hle]
      have hden_ge : 4 * K ^ 4 ≤ 16 * K ^ 2 * K' ^ 2 := by
        have hsq_ge : (K / 2) ^ 2 ≤ K' ^ 2 :=
          pow_le_pow_left₀ (by positivity) hK'_ge 2
        calc 4 * K ^ 4 = 16 * K ^ 2 * (K / 2) ^ 2 := by ring
          _ ≤ 16 * K ^ 2 * K' ^ 2 := mul_le_mul_of_nonneg_left hsq_ge (by positivity)
      have hnum_lt : -2 * K * K' + (2 / 3 : ℝ) * (K + K') < M * (4 * K ^ 4) := by
        have hM_mul : M * (4 * K ^ 4) = 2 * K ^ 2 + 3 * K + 4 * K ^ 4 := by
          rw [hM_def]; field_simp [hK.ne']
        rw [hM_mul]
        have hkk' : 0 < 2 * K * K' := by positivity
        have hk4 : 0 < 4 * K ^ 4 := by positivity
        have hk2 : 0 < 2 * K ^ 2 := by positivity
        linarith only [hK, hK'_lt_K, hkk', hk4, hk2]
      have hlt_rhs : -2 * K * K' + (2 / 3 : ℝ) * (K + K') < M * (16 * K ^ 2 * K' ^ 2) :=
        lt_of_lt_of_le hnum_lt (mul_le_mul_of_nonneg_left hden_ge hM_pos.le)
      calc δ * (-2 * K * K' + (2 / 3 : ℝ) * (K + K'))
          < δ * (M * (16 * K ^ 2 * K' ^ 2)) := mul_lt_mul_of_pos_left hlt_rhs hδ
        _ = M * δ * (4 * K ^ 2 * (4 * K' ^ 2)) := by ring
    have hmul : (lam' - lam) * 1 < (lam' - lam) * (lam' + lam + 1) :=
      mul_lt_mul_of_pos_left hsum_gt (sub_pos.mpr hlam_lt)
    linarith only [hmul, hdiff_id, hc_diff]
  obtain ⟨kZ', hkZ'_def⟩ : ∃ x, x = 1 / 6 - lam' ^ 2 * K' := ⟨_, rfl⟩
  have hkZ'_pos : 0 < kZ' := by
    rw [hkZ'_def]
    have hlam_lt2 : lam < 2 := by
      by_contra hge
      push Not at hge
      have hlam_sq : 4 ≤ lam ^ 2 := by nlinarith only [hge]
      have hcoeff_le : 4 * (lam ^ 2 + lam + 1) ≤ 8 * lam ^ 2 := by nlinarith only [hge]
      have hquad_le : 1 / 6 ≤ 8 * lam ^ 2 * K ^ 2 + (1 / 2 : ℝ) * K := by
        have h1 := mul_le_mul_of_nonneg_right hcoeff_le (sq_nonneg K)
        linarith only [hquad_K, h1]
      have hlam2K_lt : lam ^ 2 * K < 1 / 6 := by linarith only [hpow_eq, hkZ]
      have hK_lt24 : K < 1 / 24 := by
        have h4K : 4 * K ≤ lam ^ 2 * K := mul_le_mul_of_nonneg_right hlam_sq hK.le
        linarith only [h4K, hlam2K_lt]
      have hsq_term : 8 * lam ^ 2 * K ^ 2 < 1 / 18 := by
        have h1 : (lam ^ 2 * K) * K < (1 / 6 : ℝ) * (1 / 24) :=
          mul_lt_mul'' hlam2K_lt hK_lt24 (mul_nonneg (sq_nonneg lam) hK.le) hK.le
        linarith only [h1]
      linarith only [hquad_le, hsq_term, hK_lt24]
    have hlam'_lt : lam' < lam + 1 := by
      have hle : δ ≤ 1 / M := by
        rw [hδ_def]
        exact le_trans (min_le_right _ _) (le_trans (min_le_right _ _) (min_le_left _ _))
      have hMδ : M * δ ≤ 1 := by
        have h1 : δ * M ≤ 1 := (le_div_iff₀ hM_pos).mp hle
        linarith only [h1, mul_comm M δ]
      linarith only [hlam'_diff_lt, hMδ]
    have hdiff : lam' ^ 2 * K' - lam ^ 2 * K ≤ (2 * lam + 3) * (lam' - lam) * K := by
      have h1 : lam' ^ 2 * K' - lam ^ 2 * K ≤ lam' ^ 2 * K - lam ^ 2 * K :=
        sub_le_sub_right (mul_le_mul_of_nonneg_left hK'_lt_K.le (sq_nonneg _)) _
      have h2 : lam' ^ 2 - lam ^ 2 ≤ (2 * lam + 3) * (lam' - lam) := by
        have hfac : lam' ^ 2 - lam ^ 2 = (lam' + lam) * (lam' - lam) := by ring
        rw [hfac]
        exact mul_le_mul_of_nonneg_right (by linarith only [hlam'_lt]) (sub_nonneg.mpr hlam_lt.le)
      have h3 := mul_le_mul_of_nonneg_right h2 hK.le
      linarith only [h1, h3]
    have hδ_le : δ ≤ kZ / (M * (2 * lam + 3) + 1) := by
      rw [hδ_def]; exact le_trans (min_le_right _ _) (min_le_left _ _)
    have hbound : (2 * lam + 3) * (lam' - lam) * K < kZ := by
      have hmul1 : (2 * lam + 3) * (lam' - lam) < (2 * lam + 3) * (M * δ) :=
        mul_lt_mul_of_pos_left hlam'_diff_lt (by positivity)
      have hmul2 : δ * (M * (2 * lam + 3) + 1) ≤ kZ :=
        (le_div_iff₀ (by positivity)).mp hδ_le
      have h1 : (2 * lam + 3) * (lam' - lam) < kZ := by linarith only [hmul1, hmul2, hδ]
      have hK_lt1 : K < 1 := by linarith only [hK_lt_sixth]
      have h2 : (2 * lam + 3) * (lam' - lam) * K < kZ * 1 :=
        mul_lt_mul'' h1 hK_lt1 (by positivity) (by positivity)
      linarith only [h2]
    linarith only [hdiff, hbound, hpow_eq]
  have hdet' : IsDetectable 0 2 lam' := by
    rw [isDetectable_iff, obsMatrixC_apply]
    left
    linarith only [hlam'_pos]
  have hARE' : isARESol 0 2 1 lam' kZ' K' := by
    rw [isARESol_iff_poly (by norm_num) hkZ'_pos.le]
    refine ⟨hK'.le, ?_⟩
    rw [obsMatrixC_apply, hkZ'_def]
    linear_combination hquad_K'
  have hstab' : IsStabilizable 0 2 1 lam' kZ' :=
    (isStabilizable_iff (a := 0) (c := 2) (kW := 1) (lam := lam') (kZ := kZ')
      (by norm_num) hkZ'_pos.le).mpr (Or.inl hkZ'_pos)
  have hKeq' : uniqueStabilizingARE 0 2 1 lam' kZ' = K' :=
    (uniqueStabilizingARE_unique (a := 0) (c := 2) (kW := 1) (lam := lam') (kZ := kZ') (K := K')
      (by norm_num) hkZ'_pos.le hdet' hstab' hARE').symm
  have hmem' : (lam', kZ') ∈ admissibleSetPower 0 2 1 (1 / 6) := by
    refine ⟨⟨hkZ'_pos.le, hdet', hstab'⟩, ?_⟩
    rw [powerObj_apply, hKeq']
    have heq : lam' ^ 2 * K' + kZ' = 1 / 6 := by rw [hkZ'_def]; ring
    exact heq.le
  refine ⟨(lam', kZ'), hmem', ?_⟩
  have hI_lt : innovVar 0 2 1 K lam kZ < innovVar 0 2 1 K' lam' kZ' := by
    rw [innovVar_021_eq, innovVar_021_eq, hpow_eq]
    have hpow'_eq : lam' ^ 2 * K' + kZ' = 1 / 6 := by rw [hkZ'_def]; ring
    rw [hpow'_eq]
    suffices (lam + 1) * K < (lam' + 1) * K' by linarith only [this]
    have hfac_eq :
        4 * ((lam' + 1) * K' - (lam + 1) * K) * (lam' * K' + (lam + 1) * K) =
          δ * ((8 * K + 1 / 2) - 4 * ((lam + 1) * K) - 4 * δ) := by
      have hsub : 4 * (lam' ^ 2 + lam' + 1) * K' ^ 2 + (1 / 2 : ℝ) * K' -
          (4 * (lam ^ 2 + lam + 1) * K ^ 2 + (1 / 2 : ℝ) * K) = 0 := by
        linarith only [hquad_K, hquad_K']
      rw [hK'_def] at hsub ⊢
      linear_combination hsub
    have hδ_le8 : δ ≤ ((8 * K + 1 / 2) - 4 * ((lam + 1) * K)) / 8 := by
      rw [hδ_def]
      exact le_trans (min_le_right _ _) (le_trans (min_le_right _ _) (min_le_right _ _))
    have hpos_rhs : 0 < δ * ((8 * K + 1 / 2) - 4 * ((lam + 1) * K) - 4 * δ) := by
      have h1 : 4 * δ < (8 * K + 1 / 2) - 4 * ((lam + 1) * K) := by
        linarith only [h8K_gt, hδ_le8]
      exact mul_pos hδ (by linarith only [h1])
    have hprod_pos :
        0 < 4 * ((lam' + 1) * K' - (lam + 1) * K) * (lam' * K' + (lam + 1) * K) := by
      linarith only [hfac_eq, hpos_rhs]
    have hsum_pos : 0 < lam' * K' + (lam + 1) * K := by
      have h1 : 0 < lam' * K' := mul_pos hlam'_pos hK'
      have h2 : 0 < (lam + 1) * K := mul_pos (by linarith only [hlam_le]) hK
      linarith only [h1, h2]
    have hdiff_pos : 0 < 4 * ((lam' + 1) * K' - (lam + 1) * K) :=
      pos_of_mul_pos_left hprod_pos hsum_pos.le
    linarith only [hdiff_pos]
  have hI_pos := innovVar_pos (a := 0) (c := 2) (kW := 1) (lam := lam) (kZ := kZ)
    (by norm_num) hK.le hkZ.le
  rw [tiRate_apply, tiRate_apply, infoObj_apply, infoObj_apply, hKeq', ← hK_def]
  exact mul_lt_mul_of_pos_left
    (Real.log_lt_log (div_pos hI_pos (by norm_num))
      ((div_lt_div_iff_of_pos_right (by norm_num)).mpr hI_lt))
    (by norm_num)

private lemma exists_strictly_better_of_tight_021 {lam kZ : ℝ} (hkZ : 0 < kZ)
    (hp : (lam, kZ) ∈ admissibleSetPower 0 2 1 (1 / 6))
    (htight : powerObj lam kZ (uniqueStabilizingARE 0 2 1 lam kZ) = 1 / 6) :
    ∃ q ∈ admissibleSetPower 0 2 1 (1 / 6), tiRate 0 2 1 (lam, kZ) < tiRate 0 2 1 q := by
  obtain ⟨K, hK_def⟩ : ∃ x, x = uniqueStabilizingARE 0 2 1 lam kZ := ⟨_, rfl⟩
  have hK_nn : 0 ≤ K := by
    rw [hK_def]; exact uniqueStabilizingARE_nonneg (by norm_num) hkZ.le hp.1.2.1 hp.1.2.2
  have hARE : isARESol 0 2 1 lam kZ K := by
    rw [hK_def]; exact uniqueStabilizingARE_aresol (by norm_num) hkZ.le hp.1.2.1 hp.1.2.2
  have hpoly := are_poly_021 hkZ.le hARE
  have hK : 0 < K := by
    rcases hK_nn.eq_or_lt with h0 | hpos
    · rw [← h0] at hpoly; linarith
    · exact hpos
  have hpow_eq : lam ^ 2 * K + kZ = 1 / 6 := by
    rw [hK_def]; simpa [powerObj_apply] using htight
  have hquad_K : 4 * (lam ^ 2 + lam + 1) * K ^ 2 + (1 / 2 : ℝ) * K - 1 / 6 = 0 := by
    linear_combination hpoly + (3 * K + 1) * hpow_eq
  by_cases hlam_le : lam ≤ 0
  · by_cases hlam0 : lam = 0
    · rw [hlam0, zero_pow (by norm_num), zero_mul, zero_add] at hpow_eq
      rw [hlam0, hpow_eq]
      have hlt : tiRate 0 2 1 (0, 1 / 6) < tiFeedbackCapacity 0 2 1 (1 / 6) :=
        tiRate_zero_lt_tiFeedbackCapacity_of_mul_ne_one (by norm_num) (by norm_num) (by norm_num)
          (by norm_num)
      rw [tiFeedbackCapacity_def] at hlt
      obtain ⟨_, ⟨q, hq, rfl⟩, hq_gt⟩ :=
        exists_lt_of_lt_csSup ((admissibleSetPower_nonempty (by norm_num) (by norm_num)).image _)
          hlt
      exact ⟨q, hq, hq_gt⟩
    · have hlam_neg : lam < 0 := lt_of_le_of_ne hlam_le hlam0
      have hmem0 : (0, 1 / 6) ∈ admissibleSetPower 0 2 1 (1 / 6) :=
        (zero_kappa_mem_admissibleSetPower (a := 0) (c := 2) (kW := 1) (κ := 1 / 6)
          (by norm_num) (by norm_num) (Or.inl (by norm_num))).1
      set K₀ := uniqueStabilizingARE 0 2 1 0 (1 / 6)
      have hK₀_nn : 0 ≤ K₀ :=
        uniqueStabilizingARE_nonneg (by norm_num) (by norm_num) hmem0.1.2.1 hmem0.1.2.2
      have hARE₀ := uniqueStabilizingARE_aresol (by norm_num) (by norm_num) hmem0.1.2.1 hmem0.1.2.2
      have hpoly₀ := are_poly_021 (by norm_num) hARE₀
      have hquad_K₀ : 4 * K₀ ^ 2 + (1 / 2 : ℝ) * K₀ - 1 / 6 = 0 := by linarith
      have hK₀ : 0 < K₀ := by
        rcases hK₀_nn.eq_or_lt with h0 | hpos
        · rw [← h0] at hquad_K₀; norm_num at hquad_K₀
        · exact hpos
      refine ⟨(0, 1 / 6), hmem0, ?_⟩
      have hI_lt : innovVar 0 2 1 K lam kZ < innovVar 0 2 1 K₀ 0 (1 / 6) := by
        rw [innovVar_021_eq, innovVar_021_eq, hpow_eq]
        have hlt_K : (lam + 1) * K < K₀ := by
          by_cases hlam1 : lam + 1 ≤ 0
          · have h1 : (lam + 1) * K ≤ 0 := mul_nonpos_of_nonpos_of_nonneg hlam1 hK.le
            linarith
          · push Not at hlam1
            set y := (lam + 1) * K
            have hy : 0 < y := mul_pos hlam1 hK
            have hy_quad :
                4 * (lam ^ 2 + lam + 1) * y ^ 2 + (1 / 2 : ℝ) * (lam + 1) * y -
                  (1 / 6 : ℝ) * (lam + 1) ^ 2 = 0 := by
              dsimp [y]
              linear_combination (lam + 1) ^ 2 * hquad_K
            have h1_lt : (lam + 1) ^ 2 < 1 := by nlinarith
            have hcoeff_gt : (lam + 1) ^ 2 < lam ^ 2 + lam + 1 := by linarith
            have hy_neg : 4 * y ^ 2 + (1 / 2 : ℝ) * y - 1 / 6 < 0 := by
              have hpos1 : 0 < 4 * (lam ^ 2 + lam + 1 - (lam + 1) ^ 2) * y ^ 2 := by
                have hd : 0 < lam ^ 2 + lam + 1 - (lam + 1) ^ 2 := sub_pos.mpr hcoeff_gt
                positivity
              have hpos2 : 0 < (1 / 2 : ℝ) * ((lam + 1) - (lam + 1) ^ 2) * y := by
                have hd : 0 < (lam + 1) - (lam + 1) ^ 2 := by nlinarith
                positivity
              have hmul_neg : (lam + 1) ^ 2 * (4 * y ^ 2 + (1 / 2 : ℝ) * y - 1 / 6) < 0 := by
                linarith
              exact neg_of_mul_neg_right hmul_neg (sq_nonneg (lam + 1))
            have hfac : (y - K₀) * (4 * (y + K₀) + 1 / 2) < 0 := by linarith
            have hsum_pos : 0 < 4 * (y + K₀) + 1 / 2 := by positivity
            linarith [neg_of_mul_neg_left hfac hsum_pos.le]
        linarith
      have hI_pos := innovVar_pos (a := 0) (c := 2) (kW := 1) (lam := lam) (kZ := kZ)
        (by norm_num) hK.le hkZ.le
      rw [tiRate_apply, tiRate_apply, infoObj_apply, infoObj_apply, ← hK_def]
      exact mul_lt_mul_of_pos_left
        (Real.log_lt_log (div_pos hI_pos (by norm_num))
          ((div_lt_div_iff_of_pos_right (by norm_num)).mpr hI_lt))
        (by norm_num)
  · push Not at hlam_le
    exact exists_strictly_better_of_tight_pos_021 hkZ hK_def hK hpow_eq hquad_K hlam_le

/-- Counterexample to maximum-element attainment in Theorem `\ref{thmf}`: for
$(a, c, K_W, \kappa) = (0, 2, 1, 1/6)$, we have $\kappa > 0$ and ${\cal P}^\infty(\kappa)$ is
nonempty, yet no element of ${\cal P}^\infty(\kappa)$ achieves the supremum `tiFeedbackCapacity`. -/
theorem thmf_no_maximizer_counterexample :
    0 < (1 / 6 : ℝ) ∧
      (admissibleSetPower 0 2 1 (1 / 6)).Nonempty ∧
      ¬ ∃ p ∈ admissibleSetPower 0 2 1 (1 / 6),
        ∀ q ∈ admissibleSetPower 0 2 1 (1 / 6), tiRate 0 2 1 q ≤ tiRate 0 2 1 p := by
  refine ⟨by norm_num, admissibleSetPower_nonempty (by norm_num) (by norm_num), ?_⟩
  rintro ⟨⟨lam, kZ⟩, hp, hmax⟩
  rcases hp.1.1.eq_or_lt with rfl | hkZ
  · have hlam : |lam - 0| < 1 :=
      ((isStabilizable_iff (by norm_num) le_rfl).mp hp.1.2.2).resolve_left (lt_irrefl _)
    have hK0 : uniqueStabilizingARE 0 2 1 lam 0 = 0 :=
      (uniqueStabilizingARE_unique (by norm_num) le_rfl hp.1.2.1 hp.1.2.2
        (isARESol_zero_kZ_zero (by norm_num))).symm
    have hrate0 : tiRate 0 2 1 (lam, 0) = 0 := by
      rw [tiRate_apply, infoObj_apply, hK0, innovVar_apply]
      norm_num
    have hq0 : (0, 1 / 6) ∈ admissibleSetPower 0 2 1 (1 / 6) :=
      (zero_kappa_mem_admissibleSetPower (a := 0) (c := 2) (kW := 1) (κ := 1 / 6)
        (by norm_num) (by norm_num) (Or.inl (by norm_num))).1
    have hpos : 0 < tiRate 0 2 1 (0, 1 / 6) := by
      rw [← nonFeedbackRate_eq_tiRate]
      exact nonFeedbackRate_pos (by norm_num) (by norm_num)
    linarith [hmax (0, 1 / 6) hq0]
  · rcases hp.2.lt_or_eq with hslack | htight
    · obtain ⟨q, hq, hgt⟩ := exists_strictly_better_of_slack_021 hkZ hp hslack
      linarith [hmax q hq]
    · obtain ⟨q, hq, hgt⟩ := exists_strictly_better_of_tight_021 hkZ hp htight
      linarith [hmax q hq]

end TheoremFErrata

/-! ### 3. Counterexamples to Theorem `\ref{theo:eva}` (`\ref{reg.1}`–`\ref{reg.2}` and line 860) -/

section TheoremEvaErrata

/-- Counterexample to the parameter-region restrictions `\ref{reg.1}`–`\ref{reg.2}` in
Theorem `\ref{theo:eva}`: at $(a, c, K_W, \kappa) = (1, 2, 1, 1)$, the pair $(a, c)$ lies outside
both printed Regimes A and B (since $1 > 1/2$), yet $\kappa > \kappa_{\min}^*$ and the closed-form
tuple $(\Lambda^{\infty,*}, K_Z^{\infty,*})$ is admissible and attains `evaCapacityFormula`. -/
theorem theo_eva_outside_regimes_counterexample :
    ¬ InPaperRegimeA 1 2 ∧
      ¬ InPaperRegimeB 1 2 ∧
      trueKappaMin 1 2 1 < 1 ∧
      (optLambda 1 2 1 1, optKZ 1 2 1 1) ∈ admissibleSetPower 1 2 1 1 ∧
      tiFeedbackCapacity 1 2 1 1 = evaCapacityFormula 1 2 1 1 := by
  have hnA : ¬ InPaperRegimeA 1 2 := by
    rw [inPaperRegimeA_iff]
    norm_num
  have hnB : ¬ InPaperRegimeB 1 2 := by
    rw [inPaperRegimeB_iff]
    norm_num
  have hkmin : trueKappaMin 1 2 1 < 1 := by
    rw [trueKappaMin_apply]
    have hrad_lt : √(evaRadicand 1 2) < 11 := by
      rw [← Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 11)]
      refine Real.sqrt_lt_sqrt (by rw [evaRadicand_apply]; norm_num) ?_
      rw [evaRadicand_apply]
      norm_num
    have habs : |(1 : ℝ) - 1 * 2| = 1 := by norm_num
    rw [habs]
    linarith
  obtain ⟨hmem, _, _, _, _, hcap⟩ :=
    theo_eva_repaired (a := 1) (c := 2) (kW := 1) (κ := 1) (by norm_num) (by norm_num)
      (by norm_num) hkmin
  exact ⟨hnA, hnB, hkmin, hmem, hcap⟩

/-- Counterexample to the exclusion of $c = \sqrt{2}$ in `\ref{reg.1}` of Theorem `\ref{theo:eva}`:
at $(a, c, K_W, \kappa) = (0, \sqrt{2}, 1, 2)$, $c = \sqrt{2}$ is excluded from printed Regime A,
yet $\kappa > \kappa_{\min}^*$ and `theo_eva_repaired` holds. -/
theorem theo_eva_sqrt_two_counterexample :
    ¬ InPaperRegimeA 0 (√2) ∧
      trueKappaMin 0 (√2) 1 < 2 ∧
      (optLambda 0 (√2) 1 2, optKZ 0 (√2) 1 2) ∈ admissibleSetPower 0 (√2) 1 2 ∧
      tiFeedbackCapacity 0 (√2) 1 2 = evaCapacityFormula 0 (√2) 1 2 := by
  have hnA : ¬ InPaperRegimeA 0 (√2) := by
    rw [inPaperRegimeA_iff]
    intro h
    exact h.1.2 rfl
  have hc_gt1 : 1 < |√2| := by
    have hpos : 0 < √2 := Real.sqrt_pos.mpr (by norm_num)
    rw [abs_of_pos hpos, ← Real.sqrt_one]
    exact Real.sqrt_lt_sqrt zero_le_one (by norm_num)
  have hc_ne0 : √2 ≠ 0 := (Real.sqrt_pos.mpr (by norm_num)).ne'
  have hsq2 : √2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  have hkmin : trueKappaMin 0 (√2) 1 < 2 := by
    rw [trueKappaMin_apply]
    have hrad_val : evaRadicand 0 (√2) = 20 := by
      rw [evaRadicand_apply]
      calc (√2) ^ 2 * (0 ^ 2 * (√2) ^ 4 - 6 * 0 * (√2) ^ 3 + 4 * 0 * √2 + 4 * (√2) ^ 4 -
          3 * (√2) ^ 2) = 4 * ((√2) ^ 2) ^ 3 - 3 * ((√2) ^ 2) ^ 2 := by ring
        _ = 20 := by rw [hsq2]; ring
    have hrad_lt : √(evaRadicand 0 (√2)) < 5 := by
      rw [hrad_val, ← Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 5)]
      exact Real.sqrt_lt_sqrt (by norm_num) (by norm_num)
    have hden : 2 * (√2) ^ 2 * ((√2) ^ 2 - 1) ^ 2 = 4 := by rw [hsq2]; norm_num
    have habs : |(1 : ℝ) - 0 * √2| = 1 := by norm_num
    rw [habs, hden, hsq2]
    linarith
  obtain ⟨hmem, _, _, _, _, hcap⟩ :=
    theo_eva_repaired (a := 0) (c := √2) (kW := 1) (κ := 2) (by norm_num) hc_gt1 hc_ne0.symm
      hkmin
  exact ⟨hnA, hkmin, hmem, hcap⟩

/-- Counterexample to the claim at line 860 of `arXiv:2106.04969v1` that no feedback strategy
exists outside Regimes A and B or for $\kappa \le \kappa_{\min}$: both in the stable regime
$(a, c, K_W, \kappa) = (0, 1/2, 1, 1)$ and in the sub-threshold regime
$(a, c, K_W, \kappa) = (0, 2, 1, 1/6)$, admissible feedback strategies exist and strictly exceed
the i.i.d. nonfeedback rate `tiRate a c kW (0, κ)`. -/
theorem theo_eva_complement_feedback_gain_counterexample :
    (¬ InPaperRegimeA 0 (1 / 2) ∧ ¬ InPaperRegimeB 0 (1 / 2) ∧
        tiRate 0 (1 / 2) 1 (0, 1) < tiFeedbackCapacity 0 (1 / 2) 1 1) ∧
      ((1 / 6 : ℝ) ≤ trueKappaMin 0 2 1 ∧
        tiRate 0 2 1 (0, 1 / 6) < tiFeedbackCapacity 0 2 1 (1 / 6)) := by
  refine ⟨⟨?_, ?_, ?_⟩, ⟨?_, ?_⟩⟩
  · rw [inPaperRegimeA_iff]; norm_num
  · rw [inPaperRegimeB_iff]; norm_num
  · exact tiRate_zero_lt_tiFeedbackCapacity_of_mul_ne_one (by norm_num) (by norm_num)
      (by norm_num) (by norm_num)
  · exact le_of_lt paperKappaMin_counterexample.2.2.1
  · exact tiRate_zero_lt_tiFeedbackCapacity_of_mul_ne_one (by norm_num) (by norm_num)
      (by norm_num) (by norm_num)

end TheoremEvaErrata

end Papers.arxiv_2106_04969
