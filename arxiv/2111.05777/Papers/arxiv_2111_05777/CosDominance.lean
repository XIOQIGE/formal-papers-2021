module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ellen Cardinaels, Sem Borst, Johan S. H.
   van Leeuwaarden, "Power-of-two sampling in redundancy systems: the impact of assignment
   constraints", arXiv:2111.05777, https://arxiv.org/abs/2111.05777. Original paper copyright
   (c) 2021 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2111_05777.FourServerCos

/-!
# Four-Server Redundancy Cancel-on-Start Stochastic Dominance

This module formalizes the exact geometric upper-tail formulas and strict first-order stochastic
dominance $Q^{*,\mathrm{c.o.s.}}_4 \le_{\mathrm{st}} Q^{\mathrm{hom,c.o.s.}}_4$ between the
four-server uniform complete graph and homogeneous ring policies under redundancy cancel-on-start
across the entire stability region $0 < \lambda < \mu$ (`arXiv:2111.05777v2`), verified under
standard Lean axioms.

## Main declarations

* `cosQueueMeasure_uniformPolicy_four_Ici_toReal`, `cosQueueMeasure_homRingPolicy_four_Ici_toReal`:
  closed-form upper-tail probabilities $\mathbb{P}\{Q \ge q\}$ ($q \ge 1$) for four-server uniform
  complete graph and homogeneous ring c.o.s. systems.
* `cosQueueMeasure_uniformPolicy_four_Ici_toReal_lt`: strict upper-tail inequality across every
  threshold $q \ge 1$ and every load $\rho = \lambda / \mu \in (0, 1)$.
* `isStochasticallyDominated_cos_uniform_homRing_four`,
  `cosQueueMeasure_uniformPolicy_four_ne_homRingPolicy_four`: first-order stochastic dominance on
  `Measure ℕ` via `ProbabilityTheory.IsStochasticallyDominated` and strict measure inequality.

## Source correspondence

Source file: `redundancy_systems_light_traffic_arxiv.tex`
(`arXiv:2111.05777v2`):

* Subsection 4.2 stochastic dominance comparison (`\label{fig:dominance_cos}`, line 485, Figure
  3a): `cosQueueMeasure_uniformPolicy_four_Ici_toReal`,
  `cosQueueMeasure_homRingPolicy_four_Ici_toReal`,
  `cosQueueMeasure_uniformPolicy_four_Ici_toReal_lt`,
  `isStochasticallyDominated_cos_uniform_homRing_four`,
  `cosQueueMeasure_uniformPolicy_four_ne_homRingPolicy_four`.

## Formalization Notes

None.
-/

public section

open MeasureTheory ProbabilityTheory Set
open scoped ENNReal BigOperators

namespace Papers.arxiv_2111_05777

private lemma hasSum_three_geom_tail {q : ℕ} {a b c r₁ r₂ r₃ : ℝ}
    (hr₁ : 0 ≤ r₁) (hr₁' : r₁ < 1) (hr₂ : 0 ≤ r₂) (hr₂' : r₂ < 1)
    (hr₃ : 0 ≤ r₃) (hr₃' : r₃ < 1) :
    HasSum (fun k : ℕ ↦ a * r₁ ^ (q + k) + b * r₂ ^ (q + k) - c * r₃ ^ (q + k))
      (a * r₁ ^ q / (1 - r₁) + b * r₂ ^ q / (1 - r₂) - c * r₃ ^ q / (1 - r₃)) := by
  have hg₁ : HasSum (fun k : ℕ ↦ a * r₁ ^ (q + k)) (a * r₁ ^ q / (1 - r₁)) := by
    simpa only [pow_add, ← mul_assoc, div_eq_mul_inv] using
      (hasSum_geometric_of_lt_one hr₁ hr₁').mul_left (a * r₁ ^ q)
  have hg₂ : HasSum (fun k : ℕ ↦ b * r₂ ^ (q + k)) (b * r₂ ^ q / (1 - r₂)) := by
    simpa only [pow_add, ← mul_assoc, div_eq_mul_inv] using
      (hasSum_geometric_of_lt_one hr₂ hr₂').mul_left (b * r₂ ^ q)
  have hg₃ : HasSum (fun k : ℕ ↦ c * r₃ ^ (q + k)) (c * r₃ ^ q / (1 - r₃)) := by
    simpa only [pow_add, ← mul_assoc, div_eq_mul_inv] using
      (hasSum_geometric_of_lt_one hr₃ hr₃').mul_left (c * r₃ ^ q)
  exact (hg₁.add hg₂).sub hg₃

/-- Exact upper-tail probability $\mathbb{P}\{Q^{*,\mathrm{c.o.s.}}_4 \ge q\}$ ($q \ge 1$) for the
four-server uniform complete graph under redundancy c.o.s. -/
theorem cosQueueMeasure_uniformPolicy_four_Ici_toReal {lam mu : ℝ} (hlam : 0 < lam)
    (hlt : lam < mu) {q : ℕ} (hq : 1 ≤ q) :
    (cosQueueMeasure 4 lam mu (uniformPolicy 4) (isProbDist_uniformPolicy (by decide))
      (isCocStable_uniformPolicy_four hlam hlt)
      (hasIncidentSupport_uniformPolicy (by decide)) (Set.Ici q)).toReal =
      (lam / mu) ^ q *
        (20 * (3 - lam / mu) * (3 - 2 * (lam / mu)) +
          36 * (1 - lam / mu) * (3 - 2 * (lam / mu)) * (1 / 3 : ℝ) ^ q -
          90 * (1 - lam / mu) * (3 - lam / mu) * (2 / 3 : ℝ) ^ q) /
        ((1 + lam / mu) * (3 + lam / mu) * (3 + 2 * (lam / mu))) := by
  have hmu : 0 < mu := hlam.trans hlt
  have hρ0 : 0 < lam / mu := div_pos hlam hmu
  have hρ1 : lam / mu < 1 := (div_lt_one hmu).mpr hlt
  rw [cosQueueMeasure_def, pmf_toMeasure_Ici_toReal]
  have hgeom := (hasSum_three_geom_tail (q := q) (a := 20) (b := 12) (c := 30)
    (r₁ := lam / mu) (r₂ := (lam / mu) / 3) (r₃ := 2 * (lam / mu) / 3)
    hρ0.le hρ1 (by linarith) (by linarith) (by linarith) (by linarith)).mul_left
    (cosCompleteFourConst (lam / mu))
  have hcongr : HasSum (fun k : ℕ ↦
      (cosQueuePMF 4 lam mu (uniformPolicy 4) (isProbDist_uniformPolicy (by decide))
        (isCocStable_uniformPolicy_four hlam hlt)
        (hasIncidentSupport_uniformPolicy (by decide)) (q + k)).toReal)
      (cosCompleteFourConst (lam / mu) *
        (20 * (lam / mu) ^ q / (1 - lam / mu) +
          12 * ((lam / mu) / 3) ^ q / (1 - (lam / mu) / 3) -
          30 * (2 * (lam / mu) / 3) ^ q / (1 - 2 * (lam / mu) / 3))) := by
    refine hgeom.congr_fun fun k ↦ ?_
    rw [cosQueuePMF_uniformPolicy_four_toReal hlam hlt (by omega),
      show lam / (3 * mu) = (lam / mu) / 3 by ring,
      show 2 * lam / (3 * mu) = 2 * (lam / mu) / 3 by ring]
  rw [hcongr.tsum_eq, cosCompleteFourConst_def]
  generalize lam / mu = ρ at hρ0 hρ1 ⊢
  rw [show 1 - ρ / 3 = (3 - ρ) / 3 by ring, show 1 - 2 * ρ / 3 = (3 - 2 * ρ) / 3 by ring,
    show (ρ / 3) ^ q = ρ ^ q * (1 / 3 : ℝ) ^ q by rw [← mul_pow]; ring_nf,
    show (2 * ρ / 3) ^ q = ρ ^ q * (2 / 3 : ℝ) ^ q by rw [← mul_pow]; ring_nf]
  have h1 : 1 - ρ ≠ 0 := by linarith
  have h2 : 3 - ρ ≠ 0 := by linarith
  have h3 : 3 - ρ * 2 ≠ 0 := by linarith
  have h4 : 1 + ρ ≠ 0 := by linarith
  have h5 : 3 + ρ ≠ 0 := by linarith
  have h6 : 3 + ρ * 2 ≠ 0 := by linarith
  simp only [div_mul_eq_div_div]; field_simp; ring

/-- Exact upper-tail probability $\mathbb{P}\{Q^{\mathrm{hom,c.o.s.}}_4 \ge q\}$ ($q \ge 1$) for the
four-server homogeneous ring under redundancy c.o.s. -/
theorem cosQueueMeasure_homRingPolicy_four_Ici_toReal {lam mu : ℝ} (hlam : 0 < lam)
    (hlt : lam < mu) {q : ℕ} (hq : 1 ≤ q) :
    (cosQueueMeasure 4 lam mu (homRingPolicy 4) (isProbDist_homRingPolicy (by decide))
      (isCocStable_homRingPolicy_four hlam hlt)
      (hasIncidentSupport_homRingPolicy (by decide)) (Set.Ici q)).toReal =
      (lam / mu) ^ q *
        (240 * (2 - lam / mu) * (3 - 2 * (lam / mu)) +
          512 * (1 - lam / mu) * (3 - 2 * (lam / mu)) * (1 / 2 : ℝ) ^ q -
          1458 * (1 - lam / mu) * (2 - lam / mu) * (2 / 3 : ℝ) ^ q) /
        (-2 * (lam / mu) ^ 3 + 55 * (lam / mu) ^ 2 + 121 * (lam / mu) + 66) := by
  have hmu : 0 < mu := hlam.trans hlt
  have hρ0 : 0 < lam / mu := div_pos hlam hmu
  have hρ1 : lam / mu < 1 := (div_lt_one hmu).mpr hlt
  rw [cosQueueMeasure_def, pmf_toMeasure_Ici_toReal]
  have hgeom := (hasSum_three_geom_tail (q := q) (a := 5) (b := 16 / 3) (c := 81 / 8)
    (r₁ := lam / mu) (r₂ := (lam / mu) / 2) (r₃ := 2 * (lam / mu) / 3)
    hρ0.le hρ1 (by linarith) (by linarith) (by linarith) (by linarith)).mul_left
    (cosHomRingFourConst (lam / mu))
  have hcongr : HasSum (fun k : ℕ ↦
      (cosQueuePMF 4 lam mu (homRingPolicy 4) (isProbDist_homRingPolicy (by decide))
        (isCocStable_homRingPolicy_four hlam hlt)
        (hasIncidentSupport_homRingPolicy (by decide)) (q + k)).toReal)
      (cosHomRingFourConst (lam / mu) *
        (5 * (lam / mu) ^ q / (1 - lam / mu) +
          (16 / 3 : ℝ) * ((lam / mu) / 2) ^ q / (1 - (lam / mu) / 2) -
          (81 / 8 : ℝ) * (2 * (lam / mu) / 3) ^ q / (1 - 2 * (lam / mu) / 3))) := by
    refine hgeom.congr_fun fun k ↦ ?_
    rw [cosQueuePMF_homRingPolicy_four_toReal hlam hlt (by omega),
      show lam / (2 * mu) = (lam / mu) / 2 by ring,
      show 2 * lam / (3 * mu) = 2 * (lam / mu) / 3 by ring]
  rw [hcongr.tsum_eq, cosHomRingFourConst_def]
  generalize lam / mu = ρ at hρ0 hρ1 ⊢
  rw [show 1 - ρ / 2 = (2 - ρ) / 2 by ring, show 1 - 2 * ρ / 3 = (3 - 2 * ρ) / 3 by ring,
    show (ρ / 2) ^ q = ρ ^ q * (1 / 2 : ℝ) ^ q by rw [← mul_pow]; ring_nf,
    show (2 * ρ / 3) ^ q = ρ ^ q * (2 / 3 : ℝ) ^ q by rw [← mul_pow]; ring_nf]
  have h1 : 1 - ρ ≠ 0 := by linarith
  have h2 : 2 - ρ ≠ 0 := by linarith
  have h3 : 3 - ρ * 2 ≠ 0 := by linarith
  have hpow : ρ ^ 3 ≤ 1 := pow_le_one₀ hρ0.le hρ1.le
  have hden : -2 * ρ ^ 3 + 55 * ρ ^ 2 + 121 * ρ + 66 ≠ 0 := by nlinarith [sq_nonneg ρ]
  field_simp; ring

/-- Strict upper-tail inequality $\mathbb{P}\{Q^{*,\mathrm{c.o.s.}}_4 \ge q\} <
\mathbb{P}\{Q^{\mathrm{hom,c.o.s.}}_4 \ge q\}$ for every $q \ge 1$ and $0 < \lambda < \mu$. -/
theorem cosQueueMeasure_uniformPolicy_four_Ici_toReal_lt {lam mu : ℝ} (hlam : 0 < lam)
    (hlt : lam < mu) {q : ℕ} (hq : 1 ≤ q) :
    (cosQueueMeasure 4 lam mu (uniformPolicy 4) (isProbDist_uniformPolicy (by decide))
      (isCocStable_uniformPolicy_four hlam hlt)
      (hasIncidentSupport_uniformPolicy (by decide)) (Set.Ici q)).toReal <
    (cosQueueMeasure 4 lam mu (homRingPolicy 4) (isProbDist_homRingPolicy (by decide))
      (isCocStable_homRingPolicy_four hlam hlt)
      (hasIncidentSupport_homRingPolicy (by decide)) (Set.Ici q)).toReal := by
  have hmu : 0 < mu := hlam.trans hlt
  rw [cosQueueMeasure_uniformPolicy_four_Ici_toReal hlam hlt hq,
    cosQueueMeasure_homRingPolicy_four_Ici_toReal hlam hlt hq]
  set ρ : ℝ := lam / mu
  have hρ0 : 0 < ρ := div_pos hlam hmu
  have hρ1 : ρ < 1 := (div_lt_one hmu).mpr hlt
  have hρ2_pos : 0 < ρ ^ 2 := pow_pos hρ0 2
  have hρ2_lt : ρ ^ 2 < 1 := pow_lt_one₀ hρ0.le hρ1 (by decide)
  have hρ3_lt : ρ ^ 3 < 1 := pow_lt_one₀ hρ0.le hρ1 (by decide)
  let Dstar : ℝ := (1 + ρ) * (3 + ρ) * (3 + 2 * ρ)
  let Dhom : ℝ := -2 * ρ ^ 3 + 55 * ρ ^ 2 + 121 * ρ + 66
  have hDs : 0 < Dstar := mul_pos (mul_pos (by linarith) (by linarith)) (by linarith)
  have hDh : 0 < Dhom := by dsimp only [Dhom]; nlinarith
  let Astar : ℝ := 20 * (3 - ρ) * (3 - 2 * ρ) +
    36 * (1 - ρ) * (3 - 2 * ρ) * (1 / 3 : ℝ) ^ q - 90 * (1 - ρ) * (3 - ρ) * (2 / 3 : ℝ) ^ q
  let Ahom : ℝ := 240 * (2 - ρ) * (3 - 2 * ρ) +
    512 * (1 - ρ) * (3 - 2 * ρ) * (1 / 2 : ℝ) ^ q - 1458 * (1 - ρ) * (2 - ρ) * (2 / 3 : ℝ) ^ q
  change ρ ^ q * Astar / Dstar < ρ ^ q * Ahom / Dhom
  rw [div_lt_div_iff₀ hDs hDh]
  have hfactor : ρ ^ q * Ahom * Dstar - ρ ^ q * Astar * Dhom =
      ρ ^ q * (1 - ρ) *
        ((-1040 * ρ ^ 4 - 400 * ρ ^ 3 + 1140 * ρ ^ 2 + 1980 * ρ + 1080) +
          (-144 * ρ ^ 4 + 4176 * ρ ^ 3 + 2772 * ρ ^ 2 - 8316 * ρ - 7128) * (1 / 3 : ℝ) ^ q +
          (-2048 * ρ ^ 4 - 8192 * ρ ^ 3 - 1536 * ρ ^ 2 + 18432 * ρ + 13824) * (1 / 2 : ℝ) ^ q +
          (3096 * ρ ^ 4 + 4716 * ρ ^ 3 - 1872 * ρ ^ 2 - 12636 * ρ - 8424) * (2 / 3 : ℝ) ^ q) := by
    dsimp only [Astar, Ahom, Dstar, Dhom]; ring
  suffices hpos : 0 < ρ ^ q * Ahom * Dstar - ρ ^ q * Astar * Dhom by linarith
  rw [hfactor]
  refine mul_pos (mul_pos (pow_pos hρ0 q) (sub_pos.mpr hρ1)) ?_
  have hsq : ρ ^ 4 = ρ ^ 2 * ρ ^ 2 := by ring
  have hcub : ρ ^ 3 = ρ ^ 2 * ρ := by ring
  rcases eq_or_ne q 1 with rfl | hq1
  · norm_num; rw [hsq, hcub]; nlinarith
  rcases eq_or_ne q 2 with rfl | hq2
  · norm_num; rw [hsq, hcub]; nlinarith
  rcases eq_or_ne q 3 with rfl | hq3
  · norm_num; rw [hsq, hcub]; nlinarith
  rcases eq_or_ne q 4 with rfl | hq4
  · norm_num; rw [hsq, hcub]; nlinarith
  rcases eq_or_ne q 5 with rfl | hq5
  · norm_num; rw [hsq, hcub]; nlinarith
  · have hq6 : 6 ≤ q := by omega
    have hcHalf : 0 ≤ (-2048 * ρ ^ 4 - 8192 * ρ ^ 3 - 1536 * ρ ^ 2 + 18432 * ρ + 13824) *
        (1 / 2 : ℝ) ^ q := by
      have hf : -2048 * ρ ^ 4 - 8192 * ρ ^ 3 - 1536 * ρ ^ 2 + 18432 * ρ + 13824 =
          512 * (3 - 2 * ρ) * Dstar := by dsimp only [Dstar]; ring
      rw [hf]; exact mul_nonneg (mul_nonneg (by linarith) hDs.le) (by positivity)
    have hcThird_neg : -144 * ρ ^ 4 + 4176 * ρ ^ 3 + 2772 * ρ ^ 2 - 8316 * ρ - 7128 ≤ 0 := by
      have hf : -144 * ρ ^ 4 + 4176 * ρ ^ 3 + 2772 * ρ ^ 2 - 8316 * ρ - 7128 =
          -36 * (3 - 2 * ρ) * Dhom := by dsimp only [Dhom]; ring
      rw [hf]; nlinarith
    have hcTwoThird_neg : 3096 * ρ ^ 4 + 4716 * ρ ^ 3 - 1872 * ρ ^ 2 - 12636 * ρ - 8424 ≤ 0 := by
      rw [hsq, hcub]; nlinarith
    have hp3 : (1 / 3 : ℝ) ^ q ≤ (1 / 3 : ℝ) ^ 6 :=
      pow_le_pow_of_le_one (by norm_num) (by norm_num) hq6
    have hp23 : (2 / 3 : ℝ) ^ q ≤ (2 / 3 : ℝ) ^ 6 :=
      pow_le_pow_of_le_one (by norm_num) (by norm_num) hq6
    have hb1 : (-144 * ρ ^ 4 + 4176 * ρ ^ 3 + 2772 * ρ ^ 2 - 8316 * ρ - 7128) * (1 / 3 : ℝ) ^ 6 ≤
        (-144 * ρ ^ 4 + 4176 * ρ ^ 3 + 2772 * ρ ^ 2 - 8316 * ρ - 7128) * (1 / 3 : ℝ) ^ q :=
      mul_le_mul_of_nonpos_left hp3 hcThird_neg
    have hb2 : (3096 * ρ ^ 4 + 4716 * ρ ^ 3 - 1872 * ρ ^ 2 - 12636 * ρ - 8424) * (2 / 3 : ℝ) ^ 6 ≤
        (3096 * ρ ^ 4 + 4716 * ρ ^ 3 - 1872 * ρ ^ 2 - 12636 * ρ - 8424) * (2 / 3 : ℝ) ^ q :=
      mul_le_mul_of_nonpos_left hp23 hcTwoThird_neg
    have hbase : 0 < (-1040 * ρ ^ 4 - 400 * ρ ^ 3 + 1140 * ρ ^ 2 + 1980 * ρ + 1080) +
        (-144 * ρ ^ 4 + 4176 * ρ ^ 3 + 2772 * ρ ^ 2 - 8316 * ρ - 7128) * (1 / 3 : ℝ) ^ 6 +
        (3096 * ρ ^ 4 + 4716 * ρ ^ 3 - 1872 * ρ ^ 2 - 12636 * ρ - 8424) * (2 / 3 : ℝ) ^ 6 := by
      norm_num; rw [hsq, hcub]; nlinarith
    linarith

/-- First-order stochastic dominance $Q^{*,\mathrm{c.o.s.}}_4 \le_{\mathrm{st}}
Q^{\mathrm{hom,c.o.s.}}_4$ between the four-server uniform complete graph and homogeneous ring
under redundancy c.o.s. across the entire stability region $0 < \lambda < \mu$. -/
theorem isStochasticallyDominated_cos_uniform_homRing_four {lam mu : ℝ} (hlam : 0 < lam)
    (hlt : lam < mu) :
    IsStochasticallyDominated
      (cosQueueMeasure 4 lam mu (uniformPolicy 4) (isProbDist_uniformPolicy (by decide))
        (isCocStable_uniformPolicy_four hlam hlt)
        (hasIncidentSupport_uniformPolicy (by decide)))
      (cosQueueMeasure 4 lam mu (homRingPolicy 4) (isProbDist_homRingPolicy (by decide))
        (isCocStable_homRingPolicy_four hlam hlt)
        (hasIncidentSupport_homRingPolicy (by decide))) := by
  rw [cosQueueMeasure_def, cosQueueMeasure_def, isStochasticallyDominated_pmf_nat_iff_one_le]
  intro q hq
  rw [← cosQueueMeasure_def, ← cosQueueMeasure_def]
  exact (cosQueueMeasure_uniformPolicy_four_Ici_toReal_lt hlam hlt hq).le

/-- Strict inequality of stationary queue-length laws between the four-server uniform complete
graph and homogeneous ring under redundancy c.o.s. for all $0 < \lambda < \mu$. -/
theorem cosQueueMeasure_uniformPolicy_four_ne_homRingPolicy_four {lam mu : ℝ} (hlam : 0 < lam)
    (hlt : lam < mu) :
    cosQueueMeasure 4 lam mu (uniformPolicy 4) (isProbDist_uniformPolicy (by decide))
      (isCocStable_uniformPolicy_four hlam hlt)
      (hasIncidentSupport_uniformPolicy (by decide)) ≠
    cosQueueMeasure 4 lam mu (homRingPolicy 4) (isProbDist_homRingPolicy (by decide))
      (isCocStable_homRingPolicy_four hlam hlt)
      (hasIncidentSupport_homRingPolicy (by decide)) := by
  intro heq
  have hstrict := cosQueueMeasure_uniformPolicy_four_Ici_toReal_lt hlam hlt le_rfl
  rw [heq] at hstrict
  exact lt_irrefl _ hstrict

end Papers.arxiv_2111_05777
