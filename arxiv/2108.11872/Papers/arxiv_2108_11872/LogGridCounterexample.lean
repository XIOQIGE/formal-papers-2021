module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Dominic Richards, Edgar Dobriban, Patrick
   Rebeschini, "Comparing Classes of Estimators: When does Gradient Descent Beat Ridge
   Regression in Linear Models?", arXiv:2108.11872, https://arxiv.org/abs/2108.11872. Public
   domain dedication under CC0 1.0 (https://creativecommons.org/publicdomain/zero/1.0/),
   provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   README.md.
-/

public import Papers.arxiv_2108_11872.FastDecayExpSpectrum
public import Papers.arxiv_2108_11872.LogGridComparison

import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.SumIntegralComparisons

/-!
# Counterexample to a Uniform Slow-Decay Lower Bound Constant in `thm:log-ridgeVsGD`

Concrete diagonal Gaussian counterexample showing that the slow power-law lower bound against
logarithmic-grid ridge regression in Theorem `thm:log-ridgeVsGD` cannot hold with a constant
independent of the gradient descent iteration fractional part $\kappa = (\eta \lambda_{\star})^{-1}
- \lfloor (\eta \lambda_{\star})^{-1} \rfloor$, i.e., retaining $\min\{1 - \kappa, \kappa\}^2$ is
necessary.

## Main declarations

- `Papers.arxiv_2108_11872.log_grid_uniform_lower_counterexample`: diagonal Gaussian
  counterexample with $s_i = i^{-1/2}$ showing that for any $C, r_{\mathrm{bound}} > 0$, there
  exist model and grid parameters satisfying all `thm:log-ridgeVsGD` hypotheses (including
  $r \ge r_{\mathrm{bound}}$ and $r \ge r_{\alpha, \lambda_{\star}, k, \lambda_{\min}, \kappa}$)
  where the relative sub-optimality drops strictly below $(C / (\mathrm{Dist}_{\delta}
  (\log \lambda_{\star}, \log \Gamma)^2 \log^2(n / (d \sigma_{\min}^2)))) (\sigma /
  \sigma_{\min})^4$.

## Source correspondence

- Logarithmic-grid comparison theorem (`thm:log-ridgeVsGD`): Appendix A.2
  (`Sections_app_tex/Additional_Results_Discussion.tex`, lines 45–55) and Appendix B.9
  (`Sections_app_tex/log_grid.tex`).

## Formalization Notes

- For `thm:log-ridgeVsGD`, the lower bound prefactor depends on the fractional part
  $\kappa = (\eta \lambda_{\star})^{-1} - \lfloor (\eta \lambda_{\star})^{-1} \rfloor$ through
  $\min\{1 - \kappa, \kappa\}^2$, which cannot be absorbed into a constant independent of
  $d, n, \sigma, k$ (`log_grid_uniform_lower_counterexample`).
-/

public section

noncomputable section

open MeasureTheory
open scoped Matrix

namespace Papers.arxiv_2108_11872

private lemma abs_rpow_sub_rpow_le {b u v : ℝ} (hb0 : 0 < b) (hb1 : b ≤ 1)
    (hu0 : 0 ≤ u) (hv0 : 0 ≤ v) :
    |b ^ u - b ^ v| ≤ |u - v| * (-Real.log b) := by
  have hordered : ∀ a₁ a₂ : ℝ, 0 ≤ a₁ → a₁ ≤ a₂ →
      b ^ a₁ - b ^ a₂ ≤ (a₂ - a₁) * (-Real.log b) := by
    intro a₁ a₂ ha₁ hle
    have hd : 0 ≤ a₂ - a₁ := sub_nonneg.mpr hle
    have hsplit : b ^ a₂ = b ^ a₁ * b ^ (a₂ - a₁) := by
      rw [← Real.rpow_add hb0, add_sub_cancel]
    have ha1_le : b ^ a₁ ≤ 1 := Real.rpow_le_one hb0.le hb1 ha₁
    have hexp : 1 + (a₂ - a₁) * Real.log b ≤ b ^ (a₂ - a₁) := by
      rw [Real.rpow_def_of_pos hb0, mul_comm (Real.log b)]
      linarith [Real.add_one_le_exp ((a₂ - a₁) * Real.log b)]
    have ha12_le : b ^ (a₂ - a₁) ≤ 1 := Real.rpow_le_one hb0.le hb1 hd
    calc b ^ a₁ - b ^ a₂ = b ^ a₁ * (1 - b ^ (a₂ - a₁)) := by rw [hsplit]; ring
      _ ≤ 1 * (1 - b ^ (a₂ - a₁)) := mul_le_mul_of_nonneg_right ha1_le (sub_nonneg.mpr ha12_le)
      _ ≤ (a₂ - a₁) * (-Real.log b) := by linarith
  rcases le_or_gt u v with huv | hvu
  · have hpos : b ^ v ≤ b ^ u := Real.rpow_le_rpow_of_exponent_ge hb0 hb1 huv
    rw [abs_of_nonneg (sub_nonneg.mpr hpos), abs_sub_comm, abs_of_nonneg (sub_nonneg.mpr huv)]
    exact hordered u v hu0 huv
  · have hpos : b ^ u ≤ b ^ v := Real.rpow_le_rpow_of_exponent_ge hb0 hb1 hvu.le
    rw [abs_sub_comm, abs_of_nonneg (sub_nonneg.mpr hpos), abs_of_nonneg (sub_nonneg.mpr hvu.le)]
    exact hordered v u hv0 hvu.le

private lemma neg_log_one_sub_le_two_mul {x : ℝ} (hx0 : 0 ≤ x) (hx_half : x ≤ 1 / 2) :
    -Real.log (1 - x) ≤ 2 * x := by
  have h1x_pos : 0 < 1 - x := by linarith
  have h1 := Real.one_sub_inv_le_log_of_pos h1x_pos
  have h2 : (1 - x)⁻¹ - 1 = x / (1 - x) := by field_simp; ring
  have h3 : x / (1 - x) ≤ 2 * x := by rw [div_le_iff₀ h1x_pos]; nlinarith
  linarith

private lemma sum_rpow_neg_le_one_add_integral {d : ℕ} (hd : 1 ≤ d) {p : ℝ} (hp : p ≤ 0) :
    ∑ i : Fin d, ((i : ℕ) + 1 : ℝ) ^ p ≤ 1 + ∫ x in (1 : ℝ)..(d : ℝ), x ^ p := by
  rw [Fin.sum_univ_eq_sum_range (fun i : ℕ => ((i : ℝ) + 1) ^ p)]
  have hshift1 : ∑ i ∈ Finset.range d, ((i : ℝ) + 1) ^ p =
      ∑ j ∈ Finset.Ico 1 (d + 1), (j : ℝ) ^ p := by
    have h := Finset.sum_Ico_add (fun j : ℕ => (j : ℝ) ^ p) 0 d 1
    rw [Nat.Ico_zero_eq_range] at h
    simpa only [zero_add, add_comm 1, Nat.cast_add, Nat.cast_one] using h
  have hsplit : ∑ j ∈ Finset.Ico 1 (d + 1), (j : ℝ) ^ p =
      (1 : ℝ) ^ p + ∑ j ∈ Finset.Ico 2 (d + 1), (j : ℝ) ^ p := by
    simpa only [Nat.cast_one] using
      Finset.sum_eq_sum_Ico_succ_bot (by omega : 1 < d + 1) (fun j : ℕ => (j : ℝ) ^ p)
  have hshift2 : ∑ j ∈ Finset.Ico 2 (d + 1), (j : ℝ) ^ p =
      ∑ j ∈ Finset.Ico 1 d, ((j + 1 : ℕ) : ℝ) ^ p := by
    have h := Finset.sum_Ico_add (fun j : ℕ => (j : ℝ) ^ p) 1 d 1
    simpa only [add_comm 1] using h.symm
  have hanti : AntitoneOn (fun x : ℝ => x ^ p) (Set.Icc ((1 : ℕ) : ℝ) (d : ℝ)) := by
    intro x hx y _ hxy
    exact Real.rpow_le_rpow_of_nonpos (lt_of_lt_of_le zero_lt_one (by simpa using hx.1)) hxy hp
  have hint := hanti.sum_le_integral_Ico hd
  rw [hshift1, hsplit, Real.one_rpow, hshift2]
  have hint' : ∑ j ∈ Finset.Ico 1 d, ((j + 1 : ℕ) : ℝ) ^ p ≤ ∫ x in (1 : ℝ)..(d : ℝ), x ^ p := by
    simpa only [Nat.cast_one] using hint
  linarith

private lemma sum_inv_sqrt_le (d : ℕ) :
    ∑ i : Fin d, ((i : ℕ) + 1 : ℝ) ^ (-(1 / 2 : ℝ)) ≤ 2 * (d : ℝ) ^ (1 / 2 : ℝ) := by
  rcases Nat.eq_zero_or_pos d with rfl | hd
  · simp
  · have h1 := sum_rpow_neg_le_one_add_integral hd (by norm_num : -(1 / 2 : ℝ) ≤ 0)
    have hint : ∫ x in (1 : ℝ)..(d : ℝ), x ^ (-(1 / 2 : ℝ)) =
        ((d : ℝ) ^ (1 / 2 : ℝ) - 1) / (1 / 2 : ℝ) := by
      rw [integral_rpow (Or.inr ⟨by norm_num, fun hmem => by
        rw [Set.uIcc_of_le (by exact_mod_cast hd : (1 : ℝ) ≤ d)] at hmem
        linarith [hmem.1]⟩)]
      norm_num
    linarith

private lemma sum_inv_three_halves_le (d : ℕ) :
    ∑ i : Fin d, (((i : ℕ) + 1 : ℝ) ^ (-(1 / 2 : ℝ))) ^ 3 ≤ 3 := by
  have hpow : ∀ i : Fin d,
      (((i : ℕ) + 1 : ℝ) ^ (-(1 / 2 : ℝ))) ^ 3 = ((i : ℕ) + 1 : ℝ) ^ (-(3 / 2 : ℝ)) := by
    intro i
    rw [← Real.rpow_natCast _ 3, ← Real.rpow_mul (by positivity)]
    congr 1; norm_num
  simp_rw [hpow]
  rcases Nat.eq_zero_or_pos d with rfl | hd
  · norm_num
  · have h1 := sum_rpow_neg_le_one_add_integral hd (by norm_num : -(3 / 2 : ℝ) ≤ 0)
    have hint : ∫ x in (1 : ℝ)..(d : ℝ), x ^ (-(3 / 2 : ℝ)) =
        ((d : ℝ) ^ (-(1 / 2 : ℝ)) - 1) / (-(1 / 2 : ℝ)) := by
      rw [integral_rpow (Or.inr ⟨by norm_num, fun hmem => by
        rw [Set.uIcc_of_le (by exact_mod_cast hd : (1 : ℝ) ≤ d)] at hmem
        linarith [hmem.1]⟩)]
      norm_num
    have hnn : 0 ≤ (d : ℝ) ^ (-(1 / 2 : ℝ)) := by positivity
    linarith

private lemma log_256_bounds : (5 : ℝ) < Real.log 256 ∧ Real.log 256 < 6 := by
  have hexp5 : Real.exp 5 < 256 := by
    have h1 : Real.exp 1 < 2.72 := by linarith [Real.exp_one_lt_d9]
    have hpow : Real.exp 5 = Real.exp 1 ^ 5 := by
      simpa only [Nat.cast_ofNat, mul_one] using Real.exp_nat_mul 1 5
    rw [hpow]
    exact (pow_lt_pow_left₀ h1 (Real.exp_pos 1).le (by norm_num)).trans (by norm_num)
  have hexp6 : (256 : ℝ) < Real.exp 6 := by
    have h1 : (2.7 : ℝ) < Real.exp 1 := by linarith [Real.exp_one_gt_d9]
    have hpow : Real.exp 6 = Real.exp 1 ^ 6 := by
      simpa only [Nat.cast_ofNat, mul_one] using Real.exp_nat_mul 1 6
    rw [hpow]
    exact (by norm_num : (256 : ℝ) < 2.7 ^ 6).trans
      (pow_lt_pow_left₀ h1 (by norm_num) (by norm_num))
  exact ⟨(Real.lt_log_iff_exp_lt (by norm_num)).mpr hexp5,
    (Real.log_lt_iff_lt_exp (by norm_num)).mpr hexp6⟩

private lemma pigeonhole_log_grid_dist_ge :
    let lamMin : ℝ := 1 / 256
    let k : ℕ := 1000
    let δ : ℝ := Real.log (1 / lamMin) / (k - 1 : ℝ)
    let Γ : Finset ℝ := (Finset.range k).image fun m : ℕ => Real.exp (-((m : ℝ) * δ))
    ∃ ℓ : ℕ, (ℓ = 250 ∨ ℓ = 251) ∧
      ∀ b ∈ Γ.image Real.log, δ / 12 ≤ |Real.log ((k : ℝ) / (256 * (ℓ : ℝ))) - b| := by
  intro lamMin k δ Γ
  have hlog256 := log_256_bounds
  have hδ_eq : δ = Real.log 256 / 999 := by
    dsimp [δ, lamMin, k]
    norm_num
  have hδ_lo : 5 / 999 < δ := by rw [hδ_eq]; linarith
  have hδ_hi : δ < 6 / 999 := by rw [hδ_eq]; linarith
  have hδ_pos : 0 < δ := by linarith
  set z₀ : ℝ := Real.log ((k : ℝ) / (256 * ((250 : ℕ) : ℝ)))
  set z₁ : ℝ := Real.log ((k : ℝ) / (256 * ((251 : ℕ) : ℝ)))
  have hz_diff : z₀ - z₁ = Real.log (251 / 250) := by
    dsimp [z₀, z₁, k]
    rw [← Real.log_div (by positivity) (by positivity)]
    congr 1; norm_num
  have hdiff_lo : 1 / 251 ≤ z₀ - z₁ := by
    rw [hz_diff]
    have h1 := Real.one_sub_inv_le_log_of_pos (by norm_num : (0 : ℝ) < 251 / 250)
    linarith
  have hdiff_ub : z₀ - z₁ ≤ 1 / 250 := by
    rw [hz_diff]
    have h1 := Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 251 / 250)
    linarith
  have hdiff_gt_δ6 : δ / 6 < z₀ - z₁ := by linarith
  have hdiff_lt_56δ : z₀ - z₁ < (5 / 6 : ℝ) * δ := by linarith
  by_cases hnear : ∃ b ∈ Γ.image Real.log, |z₀ - b| < δ / 12
  · obtain ⟨b₁, hb₁_mem, hb₁_lt⟩ := hnear
    obtain ⟨y₁, hy₁_mem, hy₁_eq⟩ := Finset.mem_image.mp hb₁_mem
    obtain ⟨m₁, _, hy₁_val⟩ := Finset.mem_image.mp hy₁_mem
    have hb₁_eq : b₁ = -((m₁ : ℝ) * δ) := by
      rw [← hy₁_eq, ← hy₁_val, Real.log_exp]
    refine ⟨251, Or.inr rfl, fun b₂ hb₂_mem => ?_⟩
    change δ / 12 ≤ |z₁ - b₂|
    by_contra hlt
    push Not at hlt
    obtain ⟨y₂, hy₂_mem, hy₂_eq⟩ := Finset.mem_image.mp hb₂_mem
    obtain ⟨m₂, _, hy₂_val⟩ := Finset.mem_image.mp hy₂_mem
    have hb₂_eq : b₂ = -((m₂ : ℝ) * δ) := by
      rw [← hy₂_eq, ← hy₂_val, Real.log_exp]
    rcases eq_or_ne m₁ m₂ with rfl | hne
    · have hb_eq : b₁ = b₂ := by rw [hb₁_eq, hb₂_eq]
      have h1 : |z₀ - z₁| ≤ |z₀ - b₁| + |z₁ - b₂| := by
        rw [hb_eq]
        calc |z₀ - z₁| = |(z₀ - b₂) - (z₁ - b₂)| := by ring_nf
          _ ≤ |z₀ - b₂| + |z₁ - b₂| := abs_sub _ _
      have h2 : |z₀ - z₁| < δ / 6 := by linarith
      linarith [le_abs_self (z₀ - z₁)]
    · have hm_diff : (1 : ℝ) ≤ |(m₁ : ℝ) - (m₂ : ℝ)| := by
        rcases lt_or_gt_of_ne hne with hlt_m | hgt_m
        · have : (m₁ : ℝ) + 1 ≤ m₂ := by exact_mod_cast hlt_m
          rw [abs_of_neg (by linarith)]; linarith
        · have : (m₂ : ℝ) + 1 ≤ m₁ := by exact_mod_cast hgt_m
          rw [abs_of_pos (by linarith)]; linarith
      have hb_sep : δ ≤ |b₁ - b₂| := by
        rw [hb₁_eq, hb₂_eq, show -((m₁ : ℝ) * δ) - -((m₂ : ℝ) * δ) =
          -((m₁ : ℝ) - (m₂ : ℝ)) * δ by ring, abs_mul, abs_neg, abs_of_pos hδ_pos]
        exact le_mul_of_one_le_left hδ_pos.le hm_diff
      have htri : |b₁ - b₂| ≤ |z₀ - b₁| + |z₀ - z₁| + |z₁ - b₂| := by
        have h1 : |b₁ - b₂| ≤ |b₁ - z₀| + |z₀ - b₂| := abs_sub_le _ _ _
        have h2 : |z₀ - b₂| ≤ |z₀ - z₁| + |z₁ - b₂| := abs_sub_le _ _ _
        rw [abs_sub_comm b₁ z₀] at h1
        linarith
      rw [abs_of_nonneg (by linarith : 0 ≤ z₀ - z₁)] at htri
      linarith
  · push Not at hnear
    exact ⟨250, Or.inl rfl, hnear⟩

private lemma scaledDist_logGrid_eq {lamMin a eps δ : ℝ} {k j : ℕ} {Γ : Finset ℝ}
    (hk : 2 ≤ k) (hlam0 : 0 < lamMin) (hlam1 : lamMin < 1) (hj : j ≤ k - 2)
    (heps0 : 0 ≤ eps) (heps1 : eps ≤ 1) (hδ : δ = Real.log (1 / lamMin) / (k - 1 : ℝ))
    (ha : Real.log a = -((j + eps) * δ))
    (hΓ : Γ = (Finset.range k).image fun m : ℕ => Real.exp (-((m : ℝ) * δ))) :
    scaledDist δ (Real.log a) (Γ.image Real.log) = min eps (1 - eps) := by
  have hΓ' : Γ = (Finset.range k).image fun m : ℕ =>
      Real.exp (-((m : ℝ) * Real.log (1 / lamMin) / (k - 1 : ℝ))) := by
    rw [hΓ, hδ]; exact Finset.image_congr fun m _ => by rw [mul_div_assoc]
  rw [hΓ', hδ, min_comm]
  exact scaledDist_logGrid hk hlam0 hlam1 hj heps0 heps1 (hδ ▸ ha)

private lemma log_grid_counterexample_gd_ub
    {d ℓ : ℕ} [NeZero d] {Ω : Type*} [MeasurableSpace Ω]
    (M : LinearRegressionModel d d Ω)
    {lamMin η κ C_num : ℝ}
    (hd : 4225 ≤ d) (hℓ_lt_k : ℓ < 1000)
    (hlamMin : lamMin = 1 / 256) (hη : η = ((1000 : ℕ) * lamMin)⁻¹)
    (hκ0 : 0 < κ) (hκ1 : κ < 1)
    (hopt_gt : 1 / 65 < M.optLam) (hopt_lt : M.optLam < 1 / 64)
    (hinv_eq : (η * M.optLam)⁻¹ = (ℓ : ℝ) + κ)
    (hrank : M.sampleCov.rank = d)
    (heig : ∀ i : Fin M.sampleCov.rank,
      M.posEigenvalues i = ((i : ℕ) + 1 : ℝ) ^ (-(1 / 2 : ℝ)))
    (hψ : M.ψ = 1) (hC_num : C_num = (12 * 33280 ^ 2 + 549250) / 64) :
    M.excessRisk (M.spectralShrinker (gdShrinker η ℓ)) ≤
      (1 / 8 : ℝ) * κ ^ 2 * (d : ℝ) ^ (-(1 / 2 : ℝ)) + C_num / (d : ℝ) := by
  have hd_pos : (0 : ℝ) < d := Nat.cast_pos.mpr (NeZero.pos d)
  have hη_eq : η = 256 / 1000 := by rw [hη, hlamMin]; norm_num
  have hη_pos : 0 < η := by rw [hη_eq]; norm_num
  have hη_le_half : η ≤ 1 / 2 := by rw [hη_eq]; norm_num
  have hlam0 : 0 < M.optLam := M.optLam_pos
  rw [excessRisk_gdShrinker, hψ, one_mul]
  have hterm_le : ∀ i : Fin M.sampleCov.rank,
      (M.optLam⁻¹ + (M.posEigenvalues i)⁻¹) *
          ((1 - η * M.posEigenvalues i) ^ ℓ - M.optLam / (M.optLam + M.posEigenvalues i)) ^ 2 ≤
        4 * κ ^ 2 * ((i : ℕ) + 1 : ℝ) ^ (-(1 / 2 : ℝ)) +
          4 * 33280 ^ 2 * (((i : ℕ) + 1 : ℝ) ^ (-(1 / 2 : ℝ))) ^ 3 +
          if M.optLam < ((i : ℕ) + 1 : ℝ) ^ (-(1 / 2 : ℝ)) then 130 else 0 := by
    intro i
    set si : ℝ := ((i : ℕ) + 1 : ℝ) ^ (-(1 / 2 : ℝ))
    rw [heig i]; change (M.optLam⁻¹ + si⁻¹) * _ ≤ _
    have hsi_pos : 0 < si := by dsimp [si]; positivity
    have hsi_le1 : si ≤ 1 := Real.rpow_le_one_of_one_le_of_nonpos
      (by norm_cast; omega) (by norm_num)
    have hηsi_nn : 0 ≤ η * si := by positivity
    have hηsi_le : η * si ≤ 1 / 2 := by nlinarith
    have h1msi_pos : 0 < 1 - η * si := by linarith
    have h1msi_le1 : 1 - η * si ≤ 1 := by linarith
    rcases le_or_gt si M.optLam with hsi_le_opt | hopt_lt_si
    · rw [ite_eq_right_iff.mpr (fun h => absurd h (not_lt.mpr hsi_le_opt)), add_zero]
      have hηsi_lt1 : η * si < 1 := by linarith
      have hsi_lt_inv : si < η⁻¹ := by rw [← one_div, lt_div_iff₀ hη_pos]; linarith
      have hmatch := rpow_optIterCount_eq hlam0 hη_pos hsi_pos hηsi_lt1
      rw [← Real.rpow_natCast (1 - η * si) ℓ]
      have ht_le_inv := optIterCount_le_inv hlam0 hη_pos hsi_pos.le hsi_lt_inv
      have ht_sub_le := optIterCount_sub_le hlam0 hη_pos hsi_pos.le hsi_le_opt hηsi_lt1
      have hinv_le_k : (η * M.optLam)⁻¹ ≤ 1000 := by
        have hℓ1 : (ℓ : ℝ) + 1 ≤ 1000 := by exact_mod_cast hℓ_lt_k
        rw [hinv_eq]; linarith
      have hsub_bound : (si / M.optLam) * (1 + (2 * η * M.optLam)⁻¹) ≤ 65000 * si := by
        have h1 : 1 + (2 * η * M.optLam)⁻¹ ≤ 1000 := by
          have : (2 * η * M.optLam)⁻¹ = (η * M.optLam)⁻¹ / 2 := by ring
          linarith
        have h2 : M.optLam⁻¹ ≤ 65 := (inv_lt_comm₀ hlam0 (by norm_num)).mpr (by linarith) |>.le
        calc (si / M.optLam) * (1 + (2 * η * M.optLam)⁻¹)
            ≤ (65 * si) * 1000 := by
              rw [div_eq_mul_inv, mul_comm si M.optLam⁻¹]
              exact mul_le_mul (mul_le_mul_of_nonneg_right h2 hsi_pos.le) h1
                (by positivity) (by positivity)
          _ = 65000 * si := by ring
      have hdiff_t : |(ℓ : ℝ) - optIterCount M.optLam η si| ≤ κ + 65000 * si := by
        rw [abs_le]; refine ⟨?_, ?_⟩ <;> linarith
      have ht_nn : 0 ≤ optIterCount M.optLam η si := by
        by_contra hneg; push Not at hneg
        have hpow_gt1 : 1 < (1 - η * si) ^ optIterCount M.optLam η si := by
          rw [Real.rpow_def_of_pos h1msi_pos, Real.one_lt_exp_iff]
          exact mul_pos_of_neg_of_neg
            (Real.log_neg h1msi_pos (by linarith [mul_pos hη_pos hsi_pos])) hneg
        rw [hmatch] at hpow_gt1
        linarith [div_le_one_of_le₀ (by linarith : M.optLam ≤ M.optLam + si) (by positivity)]
      have hpow_diff : |(1 - η * si) ^ (ℓ : ℝ) - M.optLam / (M.optLam + si)| ≤
          (κ + 65000 * si) * (2 * η * si) := by
        rw [← hmatch]
        exact (abs_rpow_sub_rpow_le h1msi_pos h1msi_le1 (Nat.cast_nonneg ℓ) ht_nn).trans
          (mul_le_mul hdiff_t (mul_assoc 2 η si ▸ neg_log_one_sub_le_two_mul hηsi_nn hηsi_le)
            (neg_nonneg.mpr (Real.log_nonpos h1msi_pos.le h1msi_le1)) (by positivity))
      have hprod_le : (κ + 65000 * si) * (2 * η * si) ≤ κ * si + 33280 * si ^ 2 := by
        rw [hη_eq]
        have hid : (κ + 65000 * si) * (2 * (256 / 1000) * si) =
            (512 / 1000 : ℝ) * (κ * si) + 33280 * si ^ 2 := by ring
        rw [hid]
        nlinarith [mul_nonneg hκ0.le hsi_pos.le]
      have hsq_le : ((1 - η * si) ^ (ℓ : ℝ) - M.optLam / (M.optLam + si)) ^ 2 ≤
          2 * κ ^ 2 * si ^ 2 + 2 * 33280 ^ 2 * si ^ 4 := by
        have h1 : ((1 - η * si) ^ (ℓ : ℝ) - M.optLam / (M.optLam + si)) ^ 2 ≤
            (κ * si + 33280 * si ^ 2) ^ 2 := by
          rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) (hpow_diff.trans hprod_le) 2
        have hid : 2 * κ ^ 2 * si ^ 2 + 2 * 33280 ^ 2 * si ^ 4 - (κ * si + 33280 * si ^ 2) ^ 2 =
            (κ * si - 33280 * si ^ 2) ^ 2 := by ring
        linarith [sq_nonneg (κ * si - 33280 * si ^ 2)]
      have hinv_sum : M.optLam⁻¹ + si⁻¹ ≤ 2 * si⁻¹ := by
        have := inv_anti₀ hsi_pos hsi_le_opt; linarith
      calc (M.optLam⁻¹ + si⁻¹) *
            ((1 - η * si) ^ (ℓ : ℝ) - M.optLam / (M.optLam + si)) ^ 2
          ≤ (2 * si⁻¹) * (2 * κ ^ 2 * si ^ 2 + 2 * 33280 ^ 2 * si ^ 4) :=
            mul_le_mul hinv_sum hsq_le (sq_nonneg _) (by positivity)
        _ = 4 * κ ^ 2 * si + 4 * 33280 ^ 2 * si ^ 3 := by field_simp; ring
    · rw [ite_eq_left_iff.mpr (fun h => absurd hopt_lt_si h)]
      have hinv_sum : M.optLam⁻¹ + si⁻¹ ≤ 130 := by
        have h1 : M.optLam⁻¹ ≤ 65 := (inv_lt_comm₀ hlam0 (by norm_num)).mpr (by linarith) |>.le
        linarith [inv_anti₀ hlam0 hopt_lt_si.le]
      have hsq_le1 : ((1 - η * si) ^ ℓ - M.optLam / (M.optLam + si)) ^ 2 ≤ 1 := by
        have hp1 : 0 ≤ (1 - η * si) ^ ℓ := pow_nonneg h1msi_pos.le ℓ
        have hp2 : (1 - η * si) ^ ℓ ≤ 1 := pow_le_one₀ h1msi_pos.le h1msi_le1
        have hb1 : 0 ≤ M.optLam / (M.optLam + si) := by positivity
        have hb2 : M.optLam / (M.optLam + si) ≤ 1 :=
          div_le_one_of_le₀ (by linarith) (by positivity)
        have habs : |(1 - η * si) ^ ℓ - M.optLam / (M.optLam + si)| ≤ 1 :=
          abs_le.mpr ⟨by linarith, by linarith⟩
        calc ((1 - η * si) ^ ℓ - M.optLam / (M.optLam + si)) ^ 2
            = |(1 - η * si) ^ ℓ - M.optLam / (M.optLam + si)| ^ 2 := (sq_abs _).symm
          _ ≤ 1 ^ 2 := by gcongr
          _ = 1 := one_pow 2
      have h130 : (M.optLam⁻¹ + si⁻¹) *
          ((1 - η * si) ^ ℓ - M.optLam / (M.optLam + si)) ^ 2 ≤ 130 := by
        calc (M.optLam⁻¹ + si⁻¹) * ((1 - η * si) ^ ℓ - M.optLam / (M.optLam + si)) ^ 2
            ≤ 130 * 1 := mul_le_mul hinv_sum hsq_le1 (sq_nonneg _) (by norm_num)
          _ = 130 := mul_one 130
      linarith [h130, show 0 ≤ 4 * κ ^ 2 * si + 4 * 33280 ^ 2 * si ^ 3 by positivity]
  have hsum_big_le :
      (∑ i : Fin M.sampleCov.rank, if M.optLam < ((i : ℕ) + 1 : ℝ) ^ (-(1 / 2 : ℝ))
          then (130 : ℝ) else 0) ≤ 549250 := by
    have hterm_4225 : ∀ i : Fin M.sampleCov.rank,
        (if M.optLam < ((i : ℕ) + 1 : ℝ) ^ (-(1 / 2 : ℝ)) then (130 : ℝ) else 0) ≤
          if (i : ℕ) < 4225 then (130 : ℝ) else 0 := by
      intro i; split_ifs with hgt hlt
      · exact le_rfl
      · exfalso
        have hi4225 : (4225 : ℝ) ≤ (i : ℕ) + 1 := by exact_mod_cast (by omega : 4225 ≤ (i : ℕ) + 1)
        have hle65 : ((i : ℕ) + 1 : ℝ) ^ (-(1 / 2 : ℝ)) ≤ 1 / 65 := by
          have h1 := Real.rpow_le_rpow_of_nonpos (by norm_num : (0 : ℝ) < 4225) hi4225
            (by norm_num : -(1 / 2 : ℝ) ≤ 0)
          have h4225_eq : (4225 : ℝ) ^ (-(1 / 2 : ℝ)) = 1 / 65 := by
            rw [show (4225 : ℝ) = 65 ^ (2 : ℝ) by norm_num, ← Real.rpow_mul (by norm_num)]
            norm_num
          linarith
        linarith
      · norm_num
      · exact le_rfl
    calc _ ≤ ∑ i : Fin M.sampleCov.rank, (if (i : ℕ) < 4225 then (130 : ℝ) else 0) :=
          Finset.sum_le_sum fun i _ => hterm_4225 i
      _ = ∑ i ∈ Finset.range M.sampleCov.rank, (if i < 4225 then (130 : ℝ) else 0) :=
          Fin.sum_univ_eq_sum_range (fun i : ℕ => if i < 4225 then (130 : ℝ) else 0) _
      _ = ∑ i ∈ Finset.range 4225, (if i < 4225 then (130 : ℝ) else 0) := by
          rw [hrank]
          exact (Finset.sum_subset (Finset.range_mono (by omega : 4225 ≤ d))
            fun i _ hi => ite_eq_right (by simpa [Finset.mem_range] using hi)).symm
      _ = ∑ _i ∈ Finset.range 4225, (130 : ℝ) :=
          Finset.sum_congr rfl fun i hi => ite_eq_left (Finset.mem_range.mp hi)
      _ = 549250 := by rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]; norm_num
  have hsum1 : ∑ i : Fin M.sampleCov.rank, ((i : ℕ) + 1 : ℝ) ^ (-(1 / 2 : ℝ)) ≤
      2 * (d : ℝ) ^ (1 / 2 : ℝ) := by
    rw [Fin.sum_univ_eq_sum_range (fun i : ℕ => ((i : ℝ) + 1) ^ (-(1 / 2 : ℝ))), hrank,
      ← Fin.sum_univ_eq_sum_range (fun i : ℕ => ((i : ℝ) + 1) ^ (-(1 / 2 : ℝ)))]
    exact sum_inv_sqrt_le d
  have hsum3 : ∑ i : Fin M.sampleCov.rank, (((i : ℕ) + 1 : ℝ) ^ (-(1 / 2 : ℝ))) ^ 3 ≤ 3 := by
    rw [Fin.sum_univ_eq_sum_range (fun i : ℕ => (((i : ℝ) + 1) ^ (-(1 / 2 : ℝ))) ^ 3), hrank,
      ← Fin.sum_univ_eq_sum_range (fun i : ℕ => (((i : ℝ) + 1) ^ (-(1 / 2 : ℝ))) ^ 3)]
    exact sum_inv_three_halves_le d
  have hsum_all : ∑ i : Fin M.sampleCov.rank,
      (M.optLam⁻¹ + (M.posEigenvalues i)⁻¹) *
        ((1 - η * M.posEigenvalues i) ^ ℓ - M.optLam / (M.optLam + M.posEigenvalues i)) ^ 2 ≤
      4 * κ ^ 2 * (2 * (d : ℝ) ^ (1 / 2 : ℝ)) + 4 * 33280 ^ 2 * 3 + 549250 := by
    calc _ ≤ ∑ i : Fin M.sampleCov.rank,
          (4 * κ ^ 2 * ((i : ℕ) + 1 : ℝ) ^ (-(1 / 2 : ℝ)) +
            4 * 33280 ^ 2 * (((i : ℕ) + 1 : ℝ) ^ (-(1 / 2 : ℝ))) ^ 3 +
            if M.optLam < ((i : ℕ) + 1 : ℝ) ^ (-(1 / 2 : ℝ)) then 130 else 0) :=
          Finset.sum_le_sum fun i _ => hterm_le i
      _ = 4 * κ ^ 2 * ∑ i : Fin M.sampleCov.rank, ((i : ℕ) + 1 : ℝ) ^ (-(1 / 2 : ℝ)) +
          4 * 33280 ^ 2 * ∑ i : Fin M.sampleCov.rank,
            (((i : ℕ) + 1 : ℝ) ^ (-(1 / 2 : ℝ))) ^ 3 +
          ∑ i : Fin M.sampleCov.rank,
            if M.optLam < ((i : ℕ) + 1 : ℝ) ^ (-(1 / 2 : ℝ)) then (130 : ℝ) else 0 := by
          simp_rw [Finset.sum_add_distrib, ← Finset.mul_sum]
      _ ≤ _ := by gcongr
  have hpre : M.optLam / d ≤ 1 / (64 * (d : ℝ)) :=
    (div_le_div_of_nonneg_right hopt_lt.le hd_pos.le).trans_eq (div_div 1 64 (d : ℝ))
  have hsum_nn : 0 ≤ ∑ i : Fin M.sampleCov.rank,
      (M.optLam⁻¹ + (M.posEigenvalues i)⁻¹) *
        ((1 - η * M.posEigenvalues i) ^ ℓ - M.optLam / (M.optLam + M.posEigenvalues i)) ^ 2 :=
    Finset.sum_nonneg fun i _ => by
      have hsi := M.posEigenvalues_pos i; positivity
  have h1 := mul_le_mul hpre hsum_all hsum_nn (by positivity)
  have hrpow_id : (d : ℝ) ^ (1 / 2 : ℝ) / (d : ℝ) = (d : ℝ) ^ (-(1 / 2 : ℝ)) := by
    rw [div_eq_mul_inv, ← Real.rpow_neg_one, ← Real.rpow_add hd_pos]; congr 1; norm_num
  refine h1.trans_eq ?_
  rw [show (1 / (64 * (d : ℝ))) *
        (4 * κ ^ 2 * (2 * (d : ℝ) ^ (1 / 2 : ℝ)) + 4 * 33280 ^ 2 * 3 + 549250) =
      (1 / 8 : ℝ) * κ ^ 2 * ((d : ℝ) ^ (1 / 2 : ℝ) / (d : ℝ)) + C_num / (d : ℝ) by
    rw [hC_num]; ring, hrpow_id]

private lemma log_grid_counterexample_ridge_lb
    {d j : ℕ} [NeZero d] {Ω : Type*} [MeasurableSpace Ω]
    (M : LinearRegressionModel d d Ω) {lamMin δ eps : ℝ}
    (hd : 17424 ≤ d) (hlamMin : lamMin = 1 / 256)
    (hδ : δ = Real.log (1 / lamMin) / ((1000 : ℕ) - 1 : ℝ))
    (hopt_gt : 1 / 65 < M.optLam)
    (hrank : M.sampleCov.rank = d)
    (heig : ∀ i : Fin M.sampleCov.rank,
      M.posEigenvalues i = ((i : ℕ) + 1 : ℝ) ^ (-(1 / 2 : ℝ)))
    (hψ : M.ψ = 1) (hj : j ≤ 1000 - 2) (heps0 : 0 < eps) (heps1 : eps < 1)
    (hopt_exp : M.optLam =
      Real.exp (-(((j : ℝ) + eps) * (Real.log (1 / lamMin) / ((1000 : ℕ) - 1 : ℝ))))) :
    (min eps (1 - eps) ^ 2 * δ ^ 2 / (288 * M.optLam)) * (d : ℝ) ^ (-(1 / 2 : ℝ)) ≤
      M.classExcessRisk (logRidgeGrid lamMin 1000) := by
  have hd_pos : (0 : ℝ) < d := Nat.cast_pos.mpr (NeZero.pos d)
  have hlam0 : 0 < M.optLam := M.optLam_pos
  have hk_log : 1 + 3 * Real.log (1 / lamMin) ≤ ((1000 : ℕ) : ℝ) := by
    rw [hlamMin, show (1 : ℝ) / (1 / 256) = 256 by norm_num]
    norm_num; linarith [log_256_bounds.2]
  have hrb := (log_ridge_discretization_bounds_two_le M (by norm_num : 2 ≤ 1000)
    (by rw [hlamMin]; norm_num) (by rw [hlamMin]; norm_num) hj heps0 heps1
    hopt_exp hk_log hψ).1
  have hsqrt_tele : (d : ℝ) ^ (1 / 2 : ℝ) ≤
      ∑ i ∈ Finset.Ico 4225 d, ((i : ℝ) + 1) ^ (-(1 / 2 : ℝ)) := by
    have hpt : ∀ i : ℕ, 2 * (Real.sqrt ((i : ℝ) + 2) - Real.sqrt ((i : ℝ) + 1)) ≤
        ((i : ℝ) + 1) ^ (-(1 / 2 : ℝ)) := by
      intro i
      set a : ℝ := Real.sqrt ((i : ℝ) + 1); set b : ℝ := Real.sqrt ((i : ℝ) + 2)
      have ha_pos : 0 < a := Real.sqrt_pos.mpr (by positivity)
      have hab : a ≤ b := Real.sqrt_le_sqrt (by linarith)
      have hdiff_sq : (b - a) * (b + a) = 1 := by
        have ha2 : a ^ 2 = (i : ℝ) + 1 := Real.sq_sqrt (by positivity)
        have hb2 : b ^ 2 = (i : ℝ) + 2 := Real.sq_sqrt (by positivity)
        linarith [show (b - a) * (b + a) = b ^ 2 - a ^ 2 by ring]
      have h2a : 2 * (b - a) * a ≤ 1 := by nlinarith [sub_nonneg.mpr hab]
      have hinv : 2 * (b - a) ≤ a⁻¹ := by rw [← one_div, le_div_iff₀ ha_pos]; exact h2a
      exact hinv.trans_eq (by dsimp [a]; rw [Real.sqrt_eq_rpow, ← Real.rpow_neg (by positivity)])
    have htele : ∀ m : ℕ, 4225 ≤ m →
        ∑ i ∈ Finset.Ico 4225 m, (Real.sqrt ((i : ℝ) + 2) - Real.sqrt ((i : ℝ) + 1)) =
          Real.sqrt ((m : ℝ) + 1) - Real.sqrt 4226 := by
      intro m hm
      induction m, hm using Nat.le_induction with
      | base => norm_num
      | succ m hm ih =>
        rw [Finset.sum_Ico_succ_top hm, ih, Nat.cast_add, Nat.cast_one]
        ring_nf
    have hsum_tele : ∑ i ∈ Finset.Ico 4225 d,
        2 * (Real.sqrt ((i : ℝ) + 2) - Real.sqrt ((i : ℝ) + 1)) =
        2 * (Real.sqrt ((d : ℝ) + 1) - Real.sqrt 4226) := by
      rw [← Finset.mul_sum, htele d (by omega)]
    have h4226 : Real.sqrt 4226 ≤ 66 := Real.sqrt_le_iff.mpr ⟨by norm_num, by norm_num⟩
    have hd132 : (132 : ℝ) ≤ Real.sqrt (d : ℝ) :=
      Real.le_sqrt_of_sq_le (by exact_mod_cast (by omega : 132 ^ 2 ≤ d))
    have hd_succ : Real.sqrt (d : ℝ) ≤ Real.sqrt ((d : ℝ) + 1) := Real.sqrt_le_sqrt (by linarith)
    calc (d : ℝ) ^ (1 / 2 : ℝ) = Real.sqrt (d : ℝ) := (Real.sqrt_eq_rpow (d : ℝ)).symm
      _ ≤ 2 * (Real.sqrt ((d : ℝ) + 1) - Real.sqrt 4226) := by linarith
      _ = ∑ i ∈ Finset.Ico 4225 d,
            2 * (Real.sqrt ((i : ℝ) + 2) - Real.sqrt ((i : ℝ) + 1)) := hsum_tele.symm
      _ ≤ ∑ i ∈ Finset.Ico 4225 d, ((i : ℝ) + 1) ^ (-(1 / 2 : ℝ)) :=
            Finset.sum_le_sum fun i _ => hpt i
  have hint_lb : (δ ^ 2 / (8 * M.optLam ^ 2)) * (d : ℝ) ^ (-(1 / 2 : ℝ)) ≤
      ∫ s, logRidgeErrorFun lamMin M.optLam 1000 s ∂(M.spectralMeasure : Measure ℝ) := by
    rw [M.integral_spectralMeasure_of_zero_eq_zero (logRidgeErrorFun_zero lamMin M.optLam 1000)]
    have hsum_ge : (δ ^ 2 / (8 * M.optLam ^ 2)) * (d : ℝ) ^ (1 / 2 : ℝ) ≤
        ∑ i : Fin M.sampleCov.rank, logRidgeErrorFun lamMin M.optLam 1000 (M.posEigenvalues i) := by
      have hterm : ∀ i : Fin M.sampleCov.rank,
          (if 4225 ≤ (i : ℕ) then
            (δ ^ 2 / (8 * M.optLam ^ 2)) * (((i : ℕ) + 1 : ℝ) ^ (-(1 / 2 : ℝ))) else 0) ≤
            logRidgeErrorFun lamMin M.optLam 1000 (M.posEigenvalues i) := by
        intro i; split_ifs with h4225
        · rw [heig i, logRidgeErrorFun_apply, ← hδ]
          set si : ℝ := ((i : ℕ) + 1 : ℝ) ^ (-(1 / 2 : ℝ))
          have hsi_pos : 0 < si := by dsimp [si]; positivity
          have hsi_le : si ≤ 1 / 65 := by
            have h4225r : (4225 : ℝ) ≤ (i : ℕ) + 1 := by
              exact_mod_cast (by omega : 4225 ≤ (i : ℕ) + 1)
            have h1 := Real.rpow_le_rpow_of_nonpos (by norm_num : (0 : ℝ) < 4225) h4225r
              (by norm_num : -(1 / 2 : ℝ) ≤ 0)
            have h4225_eq : (4225 : ℝ) ^ (-(1 / 2 : ℝ)) = 1 / 65 := by
              rw [show (4225 : ℝ) = 65 ^ (2 : ℝ) by norm_num, ← Real.rpow_mul (by norm_num)]
              norm_num
            linarith
          have hsum_le : (M.optLam + si) ^ 3 ≤ 8 * M.optLam ^ 3 :=
            (by gcongr; linarith : (M.optLam + si) ^ 3 ≤ (2 * M.optLam) ^ 3).trans_eq (by ring)
          have hquot : si / (8 * M.optLam ^ 2) ≤ (si * M.optLam) / (M.optLam + si) ^ 3 := by
            have hid : si / (8 * M.optLam ^ 2) = (si * M.optLam) / (8 * M.optLam ^ 3) := by
              have : M.optLam ≠ 0 := hlam0.ne'
              field_simp
            rw [hid]
            exact div_le_div_of_nonneg_left (by positivity) (by positivity) hsum_le
          calc (δ ^ 2 / (8 * M.optLam ^ 2)) * si
              = δ ^ 2 * (si / (8 * M.optLam ^ 2)) := by ring
            _ ≤ δ ^ 2 * ((si * M.optLam) / (M.optLam + si) ^ 3) :=
                mul_le_mul_of_nonneg_left hquot (sq_nonneg δ)
        · rw [logRidgeErrorFun_apply]; have hsi0 := M.posEigenvalues_pos i; positivity
      have hsub_sum :
          (∑ i ∈ Finset.Ico 4225 d,
              (δ ^ 2 / (8 * M.optLam ^ 2)) * ((i : ℝ) + 1) ^ (-(1 / 2 : ℝ))) =
            ∑ i : Fin M.sampleCov.rank,
              if 4225 ≤ (i : ℕ) then
                (δ ^ 2 / (8 * M.optLam ^ 2)) * (((i : ℕ) + 1 : ℝ) ^ (-(1 / 2 : ℝ)))
              else 0 := by
        have hcongr : (∑ i : Fin M.sampleCov.rank,
            if 4225 ≤ (i : ℕ) then
              (δ ^ 2 / (8 * M.optLam ^ 2)) * (((i : ℕ) + 1 : ℝ) ^ (-(1 / 2 : ℝ)))
            else 0) =
            ∑ i : Fin d,
              if 4225 ≤ (i : ℕ) then
                (δ ^ 2 / (8 * M.optLam ^ 2)) * (((i : ℕ) + 1 : ℝ) ^ (-(1 / 2 : ℝ)))
              else 0 := by
          refine Finset.sum_equiv (Fin.castOrderIso hrank).toEquiv
            (fun _ => by simp) (fun _ _ => rfl)
        rw [hcongr, Fin.sum_univ_eq_sum_range (fun i : ℕ =>
          if 4225 ≤ i then (δ ^ 2 / (8 * M.optLam ^ 2)) * ((i : ℝ) + 1) ^ (-(1 / 2 : ℝ)) else 0),
          ← Finset.sum_filter,
          show (Finset.range d).filter (fun i => 4225 ≤ i) = Finset.Ico 4225 d by
            ext i; simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_Ico]; omega]
      calc (δ ^ 2 / (8 * M.optLam ^ 2)) * (d : ℝ) ^ (1 / 2 : ℝ)
          ≤ (δ ^ 2 / (8 * M.optLam ^ 2)) *
              ∑ i ∈ Finset.Ico 4225 d, ((i : ℝ) + 1) ^ (-(1 / 2 : ℝ)) :=
            mul_le_mul_of_nonneg_left hsqrt_tele (by positivity)
        _ = ∑ i ∈ Finset.Ico 4225 d,
              (δ ^ 2 / (8 * M.optLam ^ 2)) * ((i : ℝ) + 1) ^ (-(1 / 2 : ℝ)) := Finset.mul_sum _ _ _
        _ = ∑ i : Fin M.sampleCov.rank,
              if 4225 ≤ (i : ℕ) then
                (δ ^ 2 / (8 * M.optLam ^ 2)) * (((i : ℕ) + 1 : ℝ) ^ (-(1 / 2 : ℝ)))
              else 0 := hsub_sum
        _ ≤ ∑ i : Fin M.sampleCov.rank,
              logRidgeErrorFun lamMin M.optLam 1000 (M.posEigenvalues i) :=
            Finset.sum_le_sum fun i _ => hterm i
    have hrpow_id : (d : ℝ)⁻¹ * (d : ℝ) ^ (1 / 2 : ℝ) = (d : ℝ) ^ (-(1 / 2 : ℝ)) := by
      rw [← Real.rpow_neg_one, ← Real.rpow_add hd_pos]; congr 1; norm_num
    calc (δ ^ 2 / (8 * M.optLam ^ 2)) * (d : ℝ) ^ (-(1 / 2 : ℝ))
        = (d : ℝ)⁻¹ * ((δ ^ 2 / (8 * M.optLam ^ 2)) * (d : ℝ) ^ (1 / 2 : ℝ)) := by
          rw [← hrpow_id]; ring
      _ ≤ (d : ℝ)⁻¹ * ∑ i : Fin M.sampleCov.rank,
            logRidgeErrorFun lamMin M.optLam 1000 (M.posEigenvalues i) :=
          mul_le_mul_of_nonneg_left hsum_ge (by positivity)
  have hmul := mul_le_mul_of_nonneg_left hint_lb
    (by positivity : 0 ≤ (1 / 36 : ℝ) * min eps (1 - eps) ^ 2 * M.optLam)
  refine le_trans ?_ (hmul.trans hrb)
  have hlam_ne : M.optLam ≠ 0 := hlam0.ne'
  have hid : M.optLam / M.optLam ^ 2 = M.optLam⁻¹ := by field_simp
  exact le_of_eq (by
    calc min eps (1 - eps) ^ 2 * δ ^ 2 / (288 * M.optLam) * (d : ℝ) ^ (-(1 / 2 : ℝ))
        = (min eps (1 - eps) ^ 2 * δ ^ 2 / 36) * (M.optLam⁻¹ / 8) *
            (d : ℝ) ^ (-(1 / 2 : ℝ)) := by ring
      _ = (min eps (1 - eps) ^ 2 * δ ^ 2 / 36) * ((M.optLam / M.optLam ^ 2) / 8) *
            (d : ℝ) ^ (-(1 / 2 : ℝ)) := by rw [hid]
      _ = (1 / 36 : ℝ) * min eps (1 - eps) ^ 2 * M.optLam *
            ((δ ^ 2 / (8 * M.optLam ^ 2)) * (d : ℝ) ^ (-(1 / 2 : ℝ))) := by ring)

private lemma log_grid_counterexample_risk_bound
    {d ℓ j : ℕ} [NeZero d] {Ω : Type*} [MeasurableSpace Ω]
    (M : LinearRegressionModel d d Ω)
    {lamMin δ η κ eps C_num : ℝ}
    (hd : 17424 ≤ d) (hℓ_ge1 : 1 ≤ ℓ) (hℓ_lt_k : ℓ < 1000)
    (hlamMin : lamMin = 1 / 256)
    (hδ : δ = Real.log (1 / lamMin) / ((1000 : ℕ) - 1 : ℝ))
    (hη : η = ((1000 : ℕ) * lamMin)⁻¹) (hκ0 : 0 < κ) (hκ1 : κ < 1)
    (hopt_gt : 1 / 65 < M.optLam) (hopt_lt : M.optLam < 1 / 64)
    (hinv_eq : (η * M.optLam)⁻¹ = (ℓ : ℝ) + κ)
    (hrank : M.sampleCov.rank = d)
    (heig : ∀ i : Fin M.sampleCov.rank,
      M.posEigenvalues i = ((i : ℕ) + 1 : ℝ) ^ (-(1 / 2 : ℝ)))
    (hψ : M.ψ = 1) (hj : j ≤ 1000 - 2) (heps0 : 0 < eps) (heps1 : eps < 1)
    (hopt_exp : M.optLam =
      Real.exp (-(((j : ℝ) + eps) * (Real.log (1 / lamMin) / ((1000 : ℕ) - 1 : ℝ)))))
    (hC_num : C_num = (12 * 33280 ^ 2 + 549250) / 64) :
    M.relSuboptimality (gdGrid η 1000) (logRidgeGrid lamMin 1000) ≤
      (1 / (min eps (1 - eps) ^ 2 * (999 * δ) ^ 2)) * (65536 * M.optLam ^ 2) *
        (300000 * ((1 / 8 : ℝ) * κ ^ 2 + C_num / (d : ℝ) ^ (1 / 2 : ℝ))) := by
  have hd_pos : (0 : ℝ) < d := Nat.cast_pos.mpr (NeZero.pos d)
  have hlam0 : 0 < M.optLam := M.optLam_pos
  have hδ_pos : 0 < δ := by
    rw [hδ, hlamMin, show (1 : ℝ) / (1 / 256) = 256 by norm_num]
    have := log_256_bounds.1
    positivity
  have hgd_mem : gdShrinker η ℓ ∈ gdGrid η 1000 := by
    change gdShrinker η ℓ ∈ @Finset.image ℕ (ℝ → ℝ) (Classical.decEq _)
      (fun m : ℕ => gdShrinker η (m + 1)) (Finset.range 1000)
    rw [@Finset.mem_image ℕ (ℝ → ℝ) (Classical.decEq _)]
    exact ⟨ℓ - 1, Finset.mem_range.mpr (by omega), by rw [Nat.sub_add_cancel hℓ_ge1]⟩
  have hgd_class_le : M.classExcessRisk (gdGrid η 1000) ≤
      M.excessRisk (M.spectralShrinker (gdShrinker η ℓ)) := by
    rw [M.classExcessRisk_eq_min' (gdGrid η 1000) (gdGrid_nonempty η (by omega))]
    exact Finset.min'_le _ _ (Finset.mem_image_of_mem _ hgd_mem)
  have hgd_ub := log_grid_counterexample_gd_ub M (by omega) hℓ_lt_k hlamMin hη hκ0 hκ1
    hopt_gt hopt_lt hinv_eq hrank heig hψ hC_num
  have hridge_lb := log_grid_counterexample_ridge_lb M hd hlamMin hδ hopt_gt hrank heig hψ
    hj heps0 heps1 hopt_exp
  have hmin_pos : 0 < min eps (1 - eps) ^ 2 := sq_pos_of_pos (lt_min heps0 (sub_pos.mpr heps1))
  have hridge_pos :
      0 < (min eps (1 - eps) ^ 2 * δ ^ 2 / (288 * M.optLam)) *
        (d : ℝ) ^ (-(1 / 2 : ℝ)) := by positivity
  have hgd_total : M.classExcessRisk (gdGrid η 1000) ≤
      ((1 / 8 : ℝ) * κ ^ 2 + C_num / (d : ℝ) ^ (1 / 2 : ℝ)) * (d : ℝ) ^ (-(1 / 2 : ℝ)) := by
    refine hgd_class_le.trans (hgd_ub.trans_eq ?_)
    have hd_rpow : (d : ℝ)⁻¹ = (d : ℝ) ^ (-(1 / 2 : ℝ)) / (d : ℝ) ^ (1 / 2 : ℝ) := by
      rw [← Real.rpow_sub hd_pos, ← Real.rpow_neg_one (d : ℝ)]
      congr 1; norm_num
    rw [div_eq_mul_inv C_num (d : ℝ), hd_rpow]; ring
  have hgd_nn : 0 ≤ M.classExcessRisk (gdGrid η 1000) :=
    (M.le_classExcessRisk_iff (gdGrid η 1000) (gdGrid_nonempty η (by omega)) 0).mpr fun _ _ =>
      M.excessRisk_spectralShrinker_nonneg _
  have hratio_le :
      M.relSuboptimality (gdGrid η 1000) (logRidgeGrid lamMin 1000) ≤
        (((1 / 8 : ℝ) * κ ^ 2 + C_num / (d : ℝ) ^ (1 / 2 : ℝ)) * (d : ℝ) ^ (-(1 / 2 : ℝ))) /
          ((min eps (1 - eps) ^ 2 * δ ^ 2 / (288 * M.optLam)) *
            (d : ℝ) ^ (-(1 / 2 : ℝ))) := by
    rw [LinearRegressionModel.relSuboptimality_apply]
    exact div_le_div₀ (hgd_nn.trans hgd_total) hgd_total hridge_pos hridge_lb
  have hrpow_ne : (d : ℝ) ^ (-(1 / 2 : ℝ)) ≠ 0 := (Real.rpow_pos_of_pos hd_pos _).ne'
  have hlam_ne : M.optLam ≠ 0 := hlam0.ne'
  have hδ_ne : δ ≠ 0 := hδ_pos.ne'
  have hmin_ne : min eps (1 - eps) ^ 2 ≠ 0 := hmin_pos.ne'
  have hratio_eq :
      (((1 / 8 : ℝ) * κ ^ 2 + C_num / (d : ℝ) ^ (1 / 2 : ℝ)) * (d : ℝ) ^ (-(1 / 2 : ℝ))) /
          ((min eps (1 - eps) ^ 2 * δ ^ 2 / (288 * M.optLam)) *
            (d : ℝ) ^ (-(1 / 2 : ℝ))) =
        (1 / (min eps (1 - eps) ^ 2 * (999 * δ) ^ 2)) * (65536 * M.optLam ^ 2) *
          ((288 * 999 ^ 2 / (65536 * M.optLam)) *
            ((1 / 8 : ℝ) * κ ^ 2 + C_num / (d : ℝ) ^ (1 / 2 : ℝ))) := by
    rw [mul_div_mul_right _ _ hrpow_ne]
    field_simp
  have hpref_le : 288 * 999 ^ 2 / (65536 * M.optLam) ≤ 300000 := by
    rw [div_le_iff₀ (by positivity)]
    have h65 : (288 * 999 ^ 2 : ℝ) < 300000 * 65536 * (1 / 65) := by norm_num
    nlinarith
  have hterm_nn : 0 ≤ (1 / 8 : ℝ) * κ ^ 2 + C_num / (d : ℝ) ^ (1 / 2 : ℝ) := by
    rw [hC_num]; positivity
  refine hratio_le.trans (hratio_eq ▸ ?_)
  exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hpref_le hterm_nn) (by positivity)

/-- Diagonal Gaussian counterexample showing that NO constant `C > 0` independent of `d, n, σ, k`
can replace the `min (1 - κ) κ ^ 2` fractional-part factor in the slow power-law lower bound against
logarithmic-grid ridge regression in Theorem `thm:log-ridgeVsGD`. -/
theorem log_grid_uniform_lower_counterexample :
    ∀ (C : ℝ) (r_bound : ℝ → ℝ → ℕ → ℝ → ℝ), 0 < C →
    ∃ (n d : ℕ) (_ : NeZero n) (_ : NeZero d)
      (M : LinearRegressionModel n d ((Fin n → ℝ) × (Fin d → ℝ)))
      (σMin lamMin δ η : ℝ) (k : ℕ) (Γ : Finset ℝ),
      0 < σMin ∧ σMin < M.σ / Real.sqrt 2 ∧
      lamMin = σMin ^ 2 * (d : ℝ) / (n : ℝ) ∧ M.ψ = 1 ∧ M.optLam ≤ 1 ∧
      2 ≤ k ∧ 3 / lamMin ≤ (k : ℝ) ∧
      δ = Real.log (1 / lamMin) / (k - 1 : ℝ) ∧ η = (k * lamMin)⁻¹ ∧
      Γ = (Finset.range k).image (fun m : ℕ => Real.exp (-((m : ℝ) * δ))) ∧
      M.optLam ∉ Γ ∧
      (∀ m : ℕ, m < k → (η * M.optLam)⁻¹ ≠ (m : ℝ)) ∧
      (∀ i : Fin M.sampleCov.rank, M.posEigenvalues i = ((i : ℕ) + 1 : ℝ) ^ (-(1 / 2 : ℝ))) ∧
      r_bound (1 / 2) M.optLam k lamMin ≤ M.sampleCov.rank ∧
      (∃ ℓ : ℕ, ∃ κ ∈ Set.Ioo (0 : ℝ) 1,
        (η * M.optLam)⁻¹ = (ℓ : ℝ) + κ ∧
        slowDecayLogGridRankThreshold (1 / 2) M.optLam k lamMin κ ≤ M.sampleCov.rank) ∧
      M.relSuboptimality (gdGrid η k) (logRidgeGrid lamMin k) <
        (C / (scaledDist δ (Real.log M.optLam) (Γ.image Real.log) ^ 2 *
          Real.log ((n : ℝ) / ((d : ℝ) * σMin ^ 2)) ^ 2)) * (M.σ ^ 4 / σMin ^ 4) := by
  intro C r_bound hC
  let σMin : ℝ := 1 / 16
  let lamMin : ℝ := 1 / 256
  let k : ℕ := 1000
  let δ : ℝ := Real.log (1 / lamMin) / (k - 1 : ℝ)
  let η : ℝ := (k * lamMin)⁻¹
  let Γ : Finset ℝ := (Finset.range k).image fun m : ℕ => Real.exp (-((m : ℝ) * δ))
  have hk2 : 2 ≤ k := by norm_num [k]
  have hk_3lam : 3 / lamMin ≤ (k : ℝ) := by dsimp [lamMin, k]; norm_num
  have hlog256 := log_256_bounds
  have hδ_eq : δ = Real.log 256 / 999 := by
    dsimp [δ, lamMin, k]; norm_num
  have hδ_lo : 5 / 999 < δ := by rw [hδ_eq]; linarith
  have hδ_pos : 0 < δ := by linarith
  have hη_eq : η = 256 / 1000 := by dsimp [η, lamMin, k]; norm_num
  obtain ⟨ℓ, hℓ_mem, hdist_x⟩ := pigeonhole_log_grid_dist_ge
  have hℓ_lo : 250 ≤ ℓ := by rcases hℓ_mem with rfl | rfl <;> norm_num
  have hℓ_hi : ℓ ≤ 251 := by rcases hℓ_mem with rfl | rfl <;> norm_num
  have hℓ_ge1 : 1 ≤ ℓ := by omega
  have hℓ_lt_k : ℓ < k := by dsimp [k]; omega
  let κ : ℝ := min (1 / 40) (Real.sqrt (C / 100000))
  have hκ_pos : 0 < κ := lt_min (by norm_num) (Real.sqrt_pos.mpr (by positivity))
  have hκ_le40 : κ ≤ 1 / 40 := min_le_left _ _
  have hκ_lt1 : κ < 1 := by linarith
  have hκ_sq : 300000 * ((1 / 8 : ℝ) * κ ^ 2) ≤ (3 / 8 : ℝ) * C := by
    have h1 : κ ≤ Real.sqrt (C / 100000) := min_le_right _ _
    have h2 : κ ^ 2 ≤ C / 100000 := by
      have hsq := pow_le_pow_left₀ hκ_pos.le h1 2
      rwa [Real.sq_sqrt (by positivity)] at hsq
    linarith
  let lamStar : ℝ := (k : ℝ) / (256 * ((ℓ : ℝ) + κ))
  have hlamStar_pos : 0 < lamStar := by dsimp [lamStar, k]; positivity
  have hℓ_r_lo : (250 : ℝ) ≤ ℓ := by exact_mod_cast hℓ_lo
  have hℓ_r_hi : (ℓ : ℝ) ≤ 251 := by exact_mod_cast hℓ_hi
  have hlamStar_gt : 1 / 65 < lamStar := by
    dsimp [lamStar, k]; rw [div_lt_div_iff₀ (by norm_num) (by positivity)]; linarith
  have hlamStar_lt : lamStar < 1 / 64 := by
    dsimp [lamStar, k]; rw [div_lt_div_iff₀ (by positivity) (by norm_num)]; linarith
  have hshift_lt : Real.log ((k : ℝ) / (256 * (ℓ : ℝ))) - Real.log lamStar < δ / 48 := by
    have hdiff_eq :
        Real.log ((k : ℝ) / (256 * (ℓ : ℝ))) - Real.log lamStar =
          Real.log (1 + κ / (ℓ : ℝ)) := by
      rw [← Real.log_div (by positivity) hlamStar_pos.ne']
      congr 1; dsimp [lamStar, k]; field_simp
    have hlog_le : Real.log (1 + κ / (ℓ : ℝ)) ≤ κ / (ℓ : ℝ) := by
      have := Real.log_le_sub_one_of_pos (by positivity : 0 < 1 + κ / (ℓ : ℝ))
      linarith
    have hκ_div_le : κ / (ℓ : ℝ) ≤ 1 / 10000 := by
      rw [div_le_div_iff₀ (by positivity) (by norm_num)]
      nlinarith
    have h10000_lt : (1 / 10000 : ℝ) < δ / 48 := by linarith
    linarith
  have hdist_log : ∀ b ∈ Γ.image Real.log, δ / 16 < |Real.log lamStar - b| := by
    intro b hb
    have h1 : δ / 12 ≤ |Real.log ((k : ℝ) / (256 * (ℓ : ℝ))) - b| := hdist_x b hb
    have htri : |Real.log ((k : ℝ) / (256 * (ℓ : ℝ))) - b| ≤
        |Real.log lamStar - b| +
          |Real.log ((k : ℝ) / (256 * (ℓ : ℝ))) - Real.log lamStar| := by
      calc |Real.log ((k : ℝ) / (256 * (ℓ : ℝ))) - b|
          = |(Real.log lamStar - b) +
              (Real.log ((k : ℝ) / (256 * (ℓ : ℝ))) - Real.log lamStar)| := by ring_nf
        _ ≤ _ := abs_add_le _ _
    have hpos_diff : 0 ≤ Real.log ((k : ℝ) / (256 * (ℓ : ℝ))) - Real.log lamStar := by
      rw [sub_nonneg]
      refine Real.log_le_log hlamStar_pos ?_
      dsimp [lamStar, k]
      exact div_le_div_of_nonneg_left (by norm_num) (by positivity) (by nlinarith)
    rw [abs_of_nonneg hpos_diff] at htri
    linarith
  have hnot_mem : lamStar ∉ Γ := by
    intro hmem
    have h0 := hdist_log (Real.log lamStar) (Finset.mem_image_of_mem _ hmem)
    rw [sub_self, abs_zero] at h0
    linarith
  let C_num : ℝ := (12 * 33280 ^ 2 + 549250) / 64
  let thr : ℝ := slowDecayLogGridRankThreshold (1 / 2) lamStar k lamMin κ
  let rb : ℝ := r_bound (1 / 2) lamStar k lamMin
  let d : ℕ := max 17424 (max (Nat.ceil rb)
    (max (Nat.ceil thr) (Nat.ceil ((600000 * C_num / C) ^ 2) + 1)))
  have hd_ge17424 : 17424 ≤ d := le_max_left _ _
  have : NeZero d := ⟨by omega⟩
  have hd_pos : (0 : ℝ) < d := Nat.cast_pos.mpr (NeZero.pos d)
  have hd_r_bound : rb ≤ (d : ℝ) :=
    (Nat.le_ceil rb).trans (by exact_mod_cast (le_max_left _ _).trans (le_max_right 17424 _))
  have hd_thr : thr ≤ (d : ℝ) :=
    (Nat.le_ceil thr).trans (by
      exact_mod_cast (le_max_left _ _).trans ((le_max_right _ _).trans (le_max_right 17424 _)))
  have hd_C : (600000 * C_num / C) ^ 2 < (d : ℝ) := by
    have h1 : Nat.ceil ((600000 * C_num / C) ^ 2) + 1 ≤ d :=
      (le_max_right _ _).trans ((le_max_right _ _).trans (le_max_right 17424 _))
    have h2 : (600000 * C_num / C) ^ 2 ≤ Nat.ceil ((600000 * C_num / C) ^ 2) := Nat.le_ceil _
    have h3 : (Nat.ceil ((600000 * C_num / C) ^ 2) : ℝ) < d := by
      exact_mod_cast (by omega : Nat.ceil ((600000 * C_num / C) ^ 2) < d)
    exact h2.trans_lt h3
  let s : Fin d → ℝ := fun i => ((i : ℕ) + 1 : ℝ) ^ (-(1 / 2 : ℝ))
  have hs_pos : ∀ i : Fin d, 0 < s i := fun i => by dsimp [s]; positivity
  have hs_anti : Antitone s := fun i j hij =>
    Real.rpow_le_rpow_of_nonpos (by positivity)
      (by linarith [show (i : ℝ) ≤ j from Nat.cast_le.mpr hij]) (by norm_num)
  let σ : ℝ := Real.sqrt lamStar
  have hσ_pos : 0 < σ := Real.sqrt_pos.mpr hlamStar_pos
  let X : Matrix (Fin d) (Fin d) ℝ := Matrix.diagonal fun i => Real.sqrt ((d : ℝ) * s i)
  let M := gaussianLinearModel d d X σ 1 hσ_pos one_pos
  have hrank : M.sampleCov.rank = d := diag_gaussian_rank d s hs_pos σ hσ_pos
  have heig : ∀ i : Fin M.sampleCov.rank,
      M.posEigenvalues i = ((i : ℕ) + 1 : ℝ) ^ (-(1 / 2 : ℝ)) :=
    fun i => diag_gaussian_posEigenvalues d s hs_pos hs_anti σ hσ_pos i
  have hopt_eq : M.optLam = lamStar := by
    change σ ^ 2 * ((d : ℕ) : ℝ) / (1 * ((d : ℕ) : ℝ)) = lamStar
    rw [one_mul, mul_div_cancel_right₀ _ hd_pos.ne']
    exact Real.sq_sqrt hlamStar_pos.le
  have hσ_sq : M.σ ^ 2 = lamStar := by change σ ^ 2 = lamStar; exact Real.sq_sqrt hlamStar_pos.le
  have hψ_eq : M.ψ = 1 := rfl
  have hmain_abstract : ∀ (M' : LinearRegressionModel d d ((Fin d → ℝ) × (Fin d → ℝ))),
      M'.sampleCov.rank = d →
      (∀ i : Fin M'.sampleCov.rank,
        M'.posEigenvalues i = ((i : ℕ) + 1 : ℝ) ^ (-(1 / 2 : ℝ))) →
      M'.optLam = lamStar → M'.σ ^ 2 = lamStar → M'.ψ = 1 →
      0 < σMin ∧ σMin < M'.σ / Real.sqrt 2 ∧
      lamMin = σMin ^ 2 * (d : ℝ) / (d : ℝ) ∧ M'.ψ = 1 ∧ M'.optLam ≤ 1 ∧
      2 ≤ k ∧ 3 / lamMin ≤ (k : ℝ) ∧
      δ = Real.log (1 / lamMin) / (k - 1 : ℝ) ∧ η = (k * lamMin)⁻¹ ∧
      Γ = (Finset.range k).image (fun m : ℕ => Real.exp (-((m : ℝ) * δ))) ∧
      M'.optLam ∉ Γ ∧
      (∀ m : ℕ, m < k → (η * M'.optLam)⁻¹ ≠ (m : ℝ)) ∧
      (∀ i : Fin M'.sampleCov.rank,
        M'.posEigenvalues i = ((i : ℕ) + 1 : ℝ) ^ (-(1 / 2 : ℝ))) ∧
      r_bound (1 / 2) M'.optLam k lamMin ≤ M'.sampleCov.rank ∧
      (∃ ℓ' : ℕ, ∃ κ' ∈ Set.Ioo (0 : ℝ) 1,
        (η * M'.optLam)⁻¹ = (ℓ' : ℝ) + κ' ∧
        slowDecayLogGridRankThreshold (1 / 2) M'.optLam k lamMin κ' ≤ M'.sampleCov.rank) ∧
      M'.relSuboptimality (gdGrid η k) (logRidgeGrid lamMin k) <
        (C / (scaledDist δ (Real.log M'.optLam) (Γ.image Real.log) ^ 2 *
          Real.log ((d : ℝ) / ((d : ℝ) * σMin ^ 2)) ^ 2)) * (M'.σ ^ 4 / σMin ^ 4) := by
    intro M' hrank' heig' hopt' hσ_sq' hψ'
    have hσMin_lt : σMin < M'.σ / Real.sqrt 2 := by
      have h1 : σMin ^ 2 < (M'.σ / Real.sqrt 2) ^ 2 := by
        conv_rhs => rw [div_pow, Real.sq_sqrt (by norm_num)]
        rw [hσ_sq']; dsimp [σMin]; linarith
      rw [← Real.sqrt_sq (by dsimp [σMin]; norm_num : 0 ≤ σMin),
        ← Real.sqrt_sq (div_nonneg M'.hσ.le (Real.sqrt_nonneg 2))]
      exact Real.sqrt_lt_sqrt (sq_nonneg σMin) h1
    have hlamMin_eq : lamMin = σMin ^ 2 * (d : ℝ) / (d : ℝ) := by
      rw [mul_div_cancel_right₀ _ hd_pos.ne']; dsimp [lamMin, σMin]; norm_num
    have hinv_eq : (η * M'.optLam)⁻¹ = (ℓ : ℝ) + κ := by
      rw [hopt', hη_eq]; dsimp [lamStar, k]
      have hℓ_ne : (ℓ : ℝ) + κ ≠ 0 := by positivity
      field_simp
    have hnot_nat : ∀ m : ℕ, m < k → (η * M'.optLam)⁻¹ ≠ (m : ℝ) := by
      intro m _ hEq
      rw [hinv_eq] at hEq
      have hm_int : (ℓ : ℝ) + κ = ((m : ℤ) : ℝ) := by simpa using hEq
      rcases lt_or_ge (m : ℤ) (ℓ : ℤ) with hlt_m | hge_m
      · have : ((m : ℤ) : ℝ) + 1 ≤ (ℓ : ℝ) := by exact_mod_cast hlt_m
        linarith
      · rcases eq_or_lt_of_le hge_m with heq_m | hgt_m
        · have : (m : ℝ) = ℓ := by exact_mod_cast heq_m.symm
          linarith
        · have : (ℓ : ℝ) + 1 ≤ ((m : ℤ) : ℝ) := by exact_mod_cast hgt_m
          linarith
    have hnot_mem_grid : M'.optLam ∉ (Finset.range k).image (logRidgeGridLam lamMin k) := by
      intro hm; apply hnot_mem
      obtain ⟨m, hm_range, hm_eq⟩ := Finset.mem_image.mp hm
      rw [hopt'] at hm_eq
      dsimp [Γ, δ]; rw [← hm_eq]
      refine Finset.mem_image.mpr ⟨m, hm_range, ?_⟩
      rw [logRidgeGridLam_apply, mul_div_assoc]
    obtain ⟨_, _, _, _, j, hj, eps, ⟨heps0, heps1⟩, hlog_opt, hopt_exp⟩ :=
      exists_logGrid_coords_of_not_mem M' (by dsimp [σMin]; norm_num) hσMin_lt
        hlamMin_eq (by rw [hopt']; linarith) hk_3lam hψ' hnot_mem_grid
    have hlog_eq : Real.log M'.optLam = -((j + eps) * δ) := by exact hlog_opt
    have hdist_eq : scaledDist δ (Real.log M'.optLam) (Γ.image Real.log) = min eps (1 - eps) :=
      scaledDist_logGrid_eq hk2 (by dsimp [lamMin]; norm_num) (by dsimp [lamMin]; norm_num)
        hj heps0.le heps1.le rfl hlog_eq rfl
    have hrisk_le := log_grid_counterexample_risk_bound M' hd_ge17424 hℓ_ge1 hℓ_lt_k
      rfl rfl rfl hκ_pos hκ_lt1 (hopt'.symm ▸ hlamStar_gt) (hopt'.symm ▸ hlamStar_lt) hinv_eq
      hrank' heig' hψ' hj heps0 heps1 hopt_exp rfl
    have hC_num_lt : 300000 * (C_num / (d : ℝ) ^ (1 / 2 : ℝ)) < C / 2 := by
      have hd_sqrt_gt : 600000 * C_num / C < (d : ℝ) ^ (1 / 2 : ℝ) := by
        have hlt := Real.sqrt_lt_sqrt (by positivity) hd_C
        have hC_num_nn : 0 ≤ C_num := by dsimp [C_num]; positivity
        rwa [Real.sqrt_sq (by positivity), Real.sqrt_eq_rpow] at hlt
      have hmul := (div_lt_iff₀ hC).mp hd_sqrt_gt
      have hd12_pos : 0 < (d : ℝ) ^ (1 / 2 : ℝ) := by positivity
      rw [mul_div_assoc', div_lt_div_iff₀ hd12_pos (by norm_num)]
      linarith
    have hsum_lt : 300000 * ((1 / 8 : ℝ) * κ ^ 2 + C_num / (d : ℝ) ^ (1 / 2 : ℝ)) < C := by
      linarith [hκ_sq, hC_num_lt]
    have hlog_den_eq : Real.log ((d : ℝ) / ((d : ℝ) * σMin ^ 2)) = 999 * δ := by
      have hdn : (d : ℝ) / ((d : ℝ) * σMin ^ 2) = 256 := by
        dsimp [σMin]; field_simp; norm_num
      rw [hdn, hδ_eq]
      ring
    have hsig_eq : M'.σ ^ 4 / σMin ^ 4 = 65536 * M'.optLam ^ 2 := by
      rw [show M'.σ ^ 4 = (M'.σ ^ 2) ^ 2 by ring, hσ_sq', ← hopt']
      dsimp [σMin]; ring
    have hscale_pos : 0 < (1 / (min eps (1 - eps) ^ 2 * (999 * δ) ^ 2)) *
        (65536 * M'.optLam ^ 2) := by
      have := M'.optLam_pos
      have hmin0 : 0 < min eps (1 - eps) := lt_min heps0 (by linarith)
      positivity
    have hmain_lt : M'.relSuboptimality (gdGrid η k) (logRidgeGrid lamMin k) <
        (C / (scaledDist δ (Real.log M'.optLam) (Γ.image Real.log) ^ 2 *
          Real.log ((d : ℝ) / ((d : ℝ) * σMin ^ 2)) ^ 2)) * (M'.σ ^ 4 / σMin ^ 4) := by
      have hbound := hrisk_le.trans_lt (mul_lt_mul_of_pos_left hsum_lt hscale_pos)
      refine hbound.trans_eq ?_
      rw [hdist_eq, hlog_den_eq, hsig_eq]
      ring
    exact ⟨by dsimp [σMin]; norm_num, hσMin_lt, hlamMin_eq, hψ',
      by rw [hopt']; linarith, hk2, hk_3lam, rfl, rfl, rfl, hopt' ▸ hnot_mem,
      hnot_nat, heig', hrank'.symm ▸ hopt'.symm ▸ hd_r_bound,
      ⟨ℓ, κ, ⟨hκ_pos, hκ_lt1⟩, hinv_eq, hopt'.symm ▸ hrank'.symm ▸ hd_thr⟩,
      hmain_lt⟩
  exact ⟨d, d, inferInstance, inferInstance, M, σMin, lamMin, δ, η, k, Γ,
    hmain_abstract M hrank heig hopt_eq hσ_sq hψ_eq⟩

end Papers.arxiv_2108_11872
