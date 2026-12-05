module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: R B Paris, "Asymptotics of some integrals
   involving modified Bessel and hyper-Bessel functions", arXiv:2102.02663,
   https://arxiv.org/abs/2102.02663. Original paper copyright (c) 2021 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2102_02663.HyperBesselIntegral

import PaperLib.Analysis.SpecialFunctions.Bessel
import Mathlib.Analysis.Real.Pi.Bounds

/-!
# Section 4 Errata Witnesses and Table 4 First-Zero Bounds

This module formalizes the Section 4 errata witnesses and Table 4 first-zero enclosure of
R. B. Paris, *Asymptotics of some integrals involving modified Bessel and hyper-Bessel functions*
(`arXiv:2102.02663`, `main.tex:360–401`):

- `erratum_L360_interval_exceeds_firstZero`: `x < p (j_{σ,1})^{1/p}` vs `x < j_{σ,1}` at
  `m = 1, σ = ![-1/2]`.
- `hyperBesselRepairedA_sub_printedA3` and `erratum_L372_A3_discrepancy`: omitted
  `\gamma_2 (...) / 48` block in `A_3` (`\ref{e22c}`).
- `erratum_L384_critical_points_disjoint`: distinct critical points of `\mathcal{J}` and `J`
  and logarithmic breakdown prior to `\pi` at `m = 1, σ = ![-1/2]`.
- `table4_hyperBesselFirstZero_bounds`: enclosure
  `4.5079 < hyperBesselFirstZero ![1/2, 3/4] < 4.5080`.

All results are proved under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).
-/

public section

noncomputable section

namespace Papers.arxiv_2102_02663

open Filter MeasureTheory Set
open scoped BigOperators Nat Topology

/-! ### 4. Section 4 Errata Witnesses and Table 4 First-Zero Bounds -/

/-- Erratum witness (`main.tex:360`): the printed domain `x < p j_{\vec\sigma, 1}^{1/p}`
exceeds the first zero `j_{\vec\sigma, 1}` at `m = 1, \sigma = ![-1 / 2]`, reaching `x = 2` where
`\mathcal{J}_{\vec\sigma}(2) < 0` and `\psi(x) = -\log \mathcal{J}` fails. -/
theorem erratum_L360_interval_exceeds_firstZero : let σ : Fin 1 → ℝ := ![(-1 / 2 : ℝ)]
    (∀ j : Fin 1, -1 < σ j) ∧ Hypergeometric.hyperBesselFirstZero σ <
        ((1 : ℝ) + 1) * (Hypergeometric.hyperBesselFirstZero σ) ^ ((1 : ℝ) / ((1 : ℝ) + 1)) ∧
      ∃ x : ℝ, Hypergeometric.hyperBesselFirstZero σ < x ∧ x < ((1 : ℝ) + 1) *
          (Hypergeometric.hyperBesselFirstZero σ) ^ ((1 : ℝ) / ((1 : ℝ) + 1)) ∧
        Hypergeometric.normHyperBessel σ x < 0 := by
  intro σ; have hj := Hypergeometric.hyperBesselFirstZero_neg_one_half.1
  have hlt2 : Hypergeometric.hyperBesselFirstZero σ < 2 := hj ▸ by linarith [Real.pi_lt_four]
  have h2lt : (2 : ℝ) < ((1 : ℝ) + 1) *
      (Hypergeometric.hyperBesselFirstZero σ) ^ ((1 : ℝ) / ((1 : ℝ) + 1)) := hj ▸ by
    linarith [show (1 : ℝ) < (Real.pi / 2) ^ ((1 : ℝ) / ((1 : ℝ) + 1)) by
      simpa using Real.rpow_lt_rpow zero_le_one (by linarith [Real.pi_gt_three]) (by norm_num)]
  refine ⟨Fin.forall_fin_one.mpr (by norm_num [σ]), hlt2.trans h2lt, 2, hlt2, h2lt,
    Hypergeometric.normHyperBessel_neg_one_half_eq_cos 2 ▸ Real.cos_neg_of_pi_div_two_lt_of_lt
      (by linarith [Real.pi_lt_four]) (by linarith [Real.pi_gt_three])⟩

/-- Exact algebraic discrepancy between `hyperBesselRepairedA σ 3` and the printed coefficient
`hyperBesselPrintedA3 σ` (`\ref{e22c}`, `main.tex:372`). -/
theorem hyperBesselRepairedA_sub_printedA3 {m : ℕ} (σ : Fin m → ℝ) : let p : ℝ := (m : ℝ) + 1
    hyperBesselRepairedA σ 3 - hyperBesselPrintedA3 σ = -hyperBesselGammaParam σ 2 *
        ((1 + 9 * p + 20 * p ^ 2) * hyperBesselGammaParam σ 2 ^ 2 -
          4 * p * (4 * p + 1) * hyperBesselGammaParam σ 2 * hyperBesselGammaParam σ 3 +
          2 * p ^ 2 * hyperBesselGammaParam σ 3 * hyperBesselGammaParam σ 4) / 48 := by
  dsimp only; rw [hyperBesselRepairedA_apply, hyperBesselPrintedA3_apply]; field_simp; ring

/-- Erratum witness (`main.tex:372`, `\ref{e22c}`): `hyperBesselPrintedA3` differs from the true
`hyperBesselRepairedA σ 3` at `m = 1, \sigma = ![0]` and `m = 2, \sigma = ![1/2, 3/4]`, and
substituting `hyperBesselPrintedA3` into `(\ref{e23})` makes the remainder fail to be
`O(n^{-(4 + 1/2)})` as `n \to \infty`. -/
theorem erratum_L372_A3_discrepancy :
    let σ₁ : Fin 1 → ℝ := ![(0 : ℝ)]; let σ₂ : Fin 2 → ℝ := ![(1 / 2 : ℝ), 3 / 4]
    let printedTerm : ℕ → ℝ → ℝ := fun k n ↦ if k = 3 then
        ((2 : ℝ) / (n * Hypergeometric.hyperBesselMu σ₁ 1) ^ (1 / (2 : ℝ))) *
          ((-1 : ℝ) ^ 3 * hyperBesselPrintedA3 σ₁ / (n * 2) ^ 3) *
          Real.Gamma (3 + 1 / (2 : ℝ) + 1) else mathcalJAsympTerm σ₁ n k
    (∀ j : Fin 1, -1 < σ₁ j) ∧ hyperBesselRepairedA σ₁ 3 - hyperBesselPrintedA3 σ₁ =
        -(161 : ℝ) / 1152 ∧ hyperBesselRepairedA σ₁ 3 ≠ hyperBesselPrintedA3 σ₁ ∧
      (∀ j : Fin 2, -1 < σ₂ j) ∧ hyperBesselRepairedA σ₂ 3 ≠ hyperBesselPrintedA3 σ₂ ∧
      ¬ ((fun n : ℝ ↦ mathcalJ σ₁ n - ∑ k ∈ Finset.range 5, printedTerm k n) =O[atTop]
          (fun n ↦ n ^ (-(4 + 1 / (2 : ℝ))))) := by
  intro σ₁ σ₂ printedTerm
  have hσ₁ : ∀ j : Fin 1, -1 < σ₁ j := Fin.forall_fin_one.mpr (by norm_num [σ₁])
  have hdiff₁ : hyperBesselRepairedA σ₁ 3 - hyperBesselPrintedA3 σ₁ = -(161 : ℝ) / 1152 := by
    rw [hyperBesselRepairedA_sub_printedA3]; simp [σ₁, hyperBesselGammaParam_apply]; norm_num
  refine ⟨hσ₁, hdiff₁, fun h ↦ by linarith [sub_eq_zero.mpr h],
    Fin.forall_fin_two.mpr (by norm_num [σ₂]), fun heq ↦ by
      have hsub := sub_eq_zero.mpr heq; rw [hyperBesselRepairedA_sub_printedA3] at hsub
      simp [Fin.prod_univ_two, σ₂, hyperBesselGammaParam_apply] at hsub
      norm_num at hsub, fun hFalse ↦ ?_⟩
  let c : ℝ := -(1 / 4 : ℝ) * (-(161 : ℝ) / 1152) * Real.Gamma (9 / 2)
  have hc : c ≠ 0 := mul_ne_zero (by norm_num) (Real.Gamma_pos_of_pos (by norm_num)).ne'
  have ho : (fun n : ℝ ↦ c * n ^ (-(3 + 1 / (2 : ℝ)))) =o[atTop] (· ^ (-(3 + 1 / (2 : ℝ)))) := by
    refine ((hFalse.trans_isLittleO (isLittleO_rpow_neg_of_lt (by norm_num))).sub
      ((theorem2_mathcalJ_explicit (by norm_num : 0 < 1) hσ₁).trans_isLittleO
        (isLittleO_rpow_neg_of_lt (by norm_num)))).congr' ?_ EventuallyEq.rfl
    filter_upwards [eventually_gt_atTop (0 : ℝ)] with n (hn : 0 < n)
    rw [sub_sub_sub_cancel_left, ← Finset.sum_sub_distrib, Finset.sum_eq_single 3
      (fun k _ hk ↦ by simp [printedTerm, hk]) (fun h ↦ absurd (by norm_num) h)]
    simp only [printedTerm, ↓reduceIte, mathcalJAsympTerm_apply, Nat.cast_one,
      show Hypergeometric.hyperBesselMu σ₁ 1 = 1 by simp [σ₁], mul_one,
      show (1 : ℝ) / ((1 : ℝ) + 1) = 1 / 2 by norm_num,
      show (3 : ℝ) + 1 / 2 + 1 = 9 / 2 by norm_num, mul_pow,
      show -(3 + 1 / (2 : ℝ)) = -(1 / 2) + -((3 : ℕ) : ℝ) by norm_num, Real.rpow_add hn,
      Real.rpow_neg hn.le, Real.rpow_natCast,
      show hyperBesselPrintedA3 σ₁ = hyperBesselRepairedA σ₁ 3 + 161 / 1152 by linarith [hdiff₁]]
    dsimp only [c]; field_simp [hn.ne']; ring
  obtain ⟨n, hn, hle⟩ := ((eventually_gt_atTop (0 : ℝ)).and
    (Asymptotics.isLittleO_iff.mp ho (half_pos (abs_pos.mpr hc)))).exists
  rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_mul] at hle
  linarith [le_of_mul_le_mul_right hle (abs_pos.mpr (Real.rpow_pos_of_pos hn _).ne'),
    abs_pos.mpr hc]

/-- Erratum witness (`main.tex:384`): at `m = 1, \sigma = ![-1 / 2]`, the positive critical
points of `\mathcal{J}_{\vec\sigma}` (`\sin x = 0`) are disjoint from those of the unnormalized
hyper-Bessel function `J_{\vec\sigma}` (`2 x \sin x + \cos x = 0`), and `\psi` already fails at
`j_{\vec\sigma, 1} = \pi / 2 < \pi` where `\mathcal{J}(\pi) = -1 < 0`. -/
theorem erratum_L384_critical_points_disjoint : let σ : Fin 1 → ℝ := ![(-1 / 2 : ℝ)]
    (∀ x : ℝ, 0 < x → (deriv (Hypergeometric.normHyperBessel σ) x = 0 ↔ Real.sin x = 0)) ∧
      (∀ x : ℝ, 0 < x → (deriv (Hypergeometric.hyperBessel σ) x = 0 ↔
        2 * x * Real.sin x + Real.cos x = 0)) ∧
      (∀ x : ℝ, 0 < x → ¬ (deriv (Hypergeometric.normHyperBessel σ) x = 0 ∧
        deriv (Hypergeometric.hyperBessel σ) x = 0)) ∧
      Hypergeometric.hyperBesselFirstZero σ < Real.pi ∧
      Hypergeometric.normHyperBessel σ Real.pi = -1 := by
  intro σ
  have h1 (x : ℝ) (_ : 0 < x) :
      deriv (Hypergeometric.normHyperBessel σ) x = 0 ↔ Real.sin x = 0 := by
    rw [show Hypergeometric.normHyperBessel σ = Real.cos from
        funext Hypergeometric.normHyperBessel_neg_one_half_eq_cos,
      (Real.hasDerivAt_cos x).deriv, neg_eq_zero]
  have h2 (x : ℝ) (hx : 0 < x) :
      deriv (Hypergeometric.hyperBessel σ) x = 0 ↔ 2 * x * Real.sin x + Real.cos x = 0 := by
    have hs : 0 < Real.sqrt (2 / (Real.pi * x)) / (2 * x) :=
      div_pos (Real.sqrt_pos.mpr (div_pos zero_lt_two (mul_pos Real.pi_pos hx))) (by positivity)
    rw [show Hypergeometric.hyperBessel σ = Real.besselJ (-1 / 2 : ℝ) from
        funext (hyperBessel_finOne_eq_besselJ (by norm_num)), Real.deriv_besselJ (-1 / 2) hx,
      show (-1 / 2 : ℝ) + 1 = 1 / 2 by norm_num, Real.besselJ_neg_one_half hx,
      Real.besselJ_one_half hx, show (-1 / 2 : ℝ) / x * (Real.sqrt (2 / (Real.pi * x)) *
        Real.cos x) - Real.sqrt (2 / (Real.pi * x)) * Real.sin x = -(Real.sqrt (2 / (Real.pi * x))
        / (2 * x)) * (2 * x * Real.sin x + Real.cos x) by field_simp [hx.ne']; ring,
      mul_eq_zero, or_iff_right_of_imp fun h ↦ absurd h (neg_ne_zero.mpr hs.ne')]
  refine ⟨h1, h2, fun x hx ⟨ha, hb⟩ ↦ by nlinarith [Real.sin_sq_add_cos_sq x, (h1 x hx).mp ha,
      (by simpa [(h1 x hx).mp ha] using (h2 x hx).mp hb : Real.cos x = 0)],
    Hypergeometric.hyperBesselFirstZero_neg_one_half.1 ▸ half_lt_self Real.pi_pos,
    by rw [Hypergeometric.normHyperBessel_neg_one_half_eq_cos, Real.cos_pi]⟩

/-- Table 4 sanity check (`main.tex:401`): for `m = 2, \sigma = ![1 / 2, 3 / 4]`, the first zero
satisfies `4.5079 < j_{\vec\sigma, 1} < 4.5080`. -/
theorem table4_hyperBesselFirstZero_bounds : let σ : Fin 2 → ℝ := ![(1 / 2 : ℝ), 3 / 4]
    (45079 / 10000 : ℝ) < Hypergeometric.hyperBesselFirstZero σ ∧
      Hypergeometric.hyperBesselFirstZero σ < (45080 / 10000 : ℝ) := by
  intro σ; have hσ : ∀ j : Fin 2, -1 < σ j := Fin.forall_fin_two.mpr (by norm_num [σ])
  have hmu (k : ℕ) : Hypergeometric.hyperBesselMu σ k = ((1 / 2 + (k : ℝ)) * (3 / 4 + k))⁻¹ := by
    rw [Hypergeometric.hyperBesselMu_apply, Fin.prod_univ_two, mul_inv]; simp [σ]
  let b : ℝ → ℕ → ℝ := fun u k ↦ (∏ i ∈ Finset.Icc 1 (k + 1), Hypergeometric.hyperBesselMu σ i) *
    u ^ (k + 1) / ((k + 1)! : ℝ)
  have hb_step (u : ℝ) (k : ℕ) : b u (k + 1) =
      (Hypergeometric.hyperBesselMu σ (k + 2) * u / ((k : ℝ) + 2)) * b u k := by
    dsimp only [b]; rw [Finset.prod_Icc_succ_top (by omega), pow_succ u (k + 1),
      Nat.factorial_succ (k + 1), Nat.cast_mul]; push_cast
    simp only [div_eq_mul_inv, mul_inv]; ring
  have hb_anti {u : ℝ} (hu : u ∈ Set.Icc (0 : ℝ) 4) : Antitone (b u) :=
    antitone_nat_of_succ_le fun k ↦ by
      rw [hb_step]; refine mul_le_of_le_one_left (div_nonneg (mul_nonneg (Finset.prod_nonneg
        fun _ hi ↦ (Hypergeometric.hyperBesselMu_pos hσ (Finset.mem_Icc.mp hi).1).le)
        (pow_nonneg hu.1 _)) (by positivity)) ((div_le_one (by positivity)).mpr ?_)
      exact (mul_le_mul ((Hypergeometric.hyperBesselMu_antitoneOn hσ (by norm_num : 1 ≤ 2)
        (by norm_num : 1 ≤ k + 2) (by omega)).trans_eq
        (by rw [hmu 2]; norm_num : Hypergeometric.hyperBesselMu σ 2 = 8 / 55))
        hu.2 hu.1 (by norm_num)).trans (by linarith [k.cast_nonneg (α := ℝ)])
  have hsum_tend (u : ℝ) : Tendsto (fun n ↦ ∑ i ∈ Finset.range n, (-1 : ℝ) ^ i * b u i)
      atTop (nhds (1 - Hypergeometric.hyperBesselSeries σ u)) := by
    have hsh := ((hasSum_nat_add_iff' 1).mpr (Hypergeometric.hasSum_hyperBesselSeries σ u)).neg
    simp only [Finset.sum_range_one, pow_zero, Finset.Icc_eq_empty_of_lt (by norm_num : 0 < 1),
      Finset.prod_empty, Nat.factorial_zero, Nat.cast_one, mul_one, div_one, neg_sub] at hsh
    exact (hsh.congr_fun fun k ↦ by dsimp [b]; rw [pow_succ (-1 : ℝ) k]; ring).tendsto_sum_nat
  let P4 : ℝ → ℝ := fun u ↦ 1 - (8 / 21) * u + (32 / 1155) * u ^ 2 -
    (256 / 363825) * u ^ 3 + (512 / 62214075) * u ^ 4
  let P5 : ℝ → ℝ := fun u ↦ P4 u - (4096 / 78700804875) * u ^ 5
  have hb0 (u) : b u 0 = 8 / 21 * u := by
    dsimp [b]; rw [Finset.Icc_self, Finset.prod_singleton, hmu 1]; norm_num
  have hP_bds {u} (hu : u ∈ Set.Icc (0 : ℝ) 4) : P5 u ≤ Hypergeometric.hyperBesselSeries σ u ∧
      Hypergeometric.hyperBesselSeries σ u ≤ P4 u := by
    have h₁ := (hb_anti hu).tendsto_le_alternating_series (hsum_tend _) 2
    have h₂ := (hb_anti hu).alternating_series_le_tendsto (hsum_tend _) 2
    simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, zero_add,
      hb_step, hb0, hmu] at h₁ h₂
    dsimp only [P5, P4] at *; ring_nf at h₁ h₂ ⊢; exact ⟨by linarith, by linarith⟩
  have hP5_le {u v : ℝ} (hu : 0 ≤ u) (huv : u ≤ v) (hv : v ≤ 4) : P5 v ≤ P5 u := by
    have : u ^ 2 ≤ 16 ∧ v ^ 2 ≤ 16 := ⟨by nlinarith, by nlinarith⟩
    dsimp only [P5, P4]; linarith [show v ^ 2 - u ^ 2 ≤ 8 * (v - u) by nlinarith,
      show v ^ 4 - u ^ 4 ≤ 256 * (v - u) from (show (v ^ 2 + u ^ 2) * (v + u) * (v - u) =
        v ^ 4 - u ^ 4 by ring) ▸ mul_le_mul_of_nonneg_right (by nlinarith) (sub_nonneg.mpr huv),
      show u ^ 3 ≤ v ^ 3 by gcongr, show u ^ 5 ≤ v ^ 5 by gcongr]
  let a₀ : ℝ := 95 / 28; let b₀ : ℝ := 777 / 229
  let u₁ := Hypergeometric.hyperBesselSeriesFirstZero σ
  have hu₁_pos : 0 < u₁ := Hypergeometric.hyperBesselSeriesFirstZero_pos (by norm_num) hσ
  have ha₀_lt : a₀ < u₁ := by_contra fun hle ↦
    ((by dsimp [P5, P4, a₀]; norm_num : 0 < P5 a₀).trans_le ((hP5_le hu₁_pos.le (not_lt.mp hle)
      (by norm_num [a₀])).trans (hP_bds ⟨hu₁_pos.le,
        (not_lt.mp hle).trans (by norm_num [a₀])⟩).1)).ne'
      (Hypergeometric.hyperBesselSeries_firstZero (by norm_num) hσ)
  have hlt_b₀ : u₁ < b₀ := by_contra fun hle ↦ by
    linarith [(hP_bds ⟨by norm_num [b₀], by norm_num [b₀]⟩).2.trans_lt
      (by dsimp [P4, b₀]; norm_num : P4 b₀ < 0), (not_lt.mp hle).lt_or_eq.elim
        (fun h ↦ (Hypergeometric.hyperBesselSeries_pos_of_lt_firstZero (by norm_num [b₀]) h).le)
        (fun h ↦ h ▸ (Hypergeometric.hyperBesselSeries_firstZero (by norm_num) hσ).symm.le)]
  rw [Hypergeometric.hyperBesselFirstZero_eq_mul_rpow (by norm_num : 0 < 2) hσ,
    show ((2 : ℕ) : ℝ) + 1 = 3 by norm_num]
  have h3 : (u₁ ^ (1 / (3 : ℝ))) ^ 3 = u₁ := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul hu₁_pos.le]; norm_num
  exact ⟨by
      linarith [lt_of_pow_lt_pow_left₀ 3 (by positivity) (h3.symm ▸ (by norm_num [a₀] :
        (45079 / 30000 : ℝ) ^ 3 < a₀).trans ha₀_lt)],
    by
      linarith [lt_of_pow_lt_pow_left₀ 3 (by positivity) (h3.symm ▸ hlt_b₀.trans
        (by norm_num [b₀] : b₀ < (45080 / 30000 : ℝ) ^ 3))]⟩

end Papers.arxiv_2102_02663

end
