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
public import Papers.arxiv_2108_11872.InformalSummary

import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.SumIntegralComparisons

/-!
# Counterexample to a Uniform Slow-Decay Lower Bound Constant in `thm:Informal`

Concrete diagonal Gaussian counterexample showing that the slow power-law lower bound in Theorem
`thm:Informal` cannot hold with a constant independent of the gradient descent iteration
fractional part $\kappa = (\eta \lambda_{\star})^{-1} - \lfloor (\eta \lambda_{\star})^{-1}
\rfloor$, i.e., retaining $\min\{1 - \kappa, \kappa\}^2$ is necessary.

## Main declarations

- `Papers.arxiv_2108_11872.informal_slow_decay_uniform_lower_counterexample`: diagonal
  Gaussian counterexample with $s_i = i^{-1/2}$ showing that for any $K, C, r_0 > 0$, there exist
  model and grid parameters satisfying all `thm:Informal` hypotheses where the relative
  sub-optimality drops strictly below $(C / \mathrm{Dist}_{\delta}(\lambda_{\star}, \Gamma)^2)
  (d / n)^2 (\sigma^2 / \sigma_{\min})^4$.

## Source correspondence

- Main summary theorem (`thm:Informal`, Slow Power Law Decay): Section 2
  (`GradientDescentVsRidge.tex`) and Appendix B (`Proof_GDvsRR.tex`, Section `sec:ProofInformal`).

## Formalization Notes

- For `thm:Informal` (Slow Power Law Decay), the lower bound prefactor depends on the
  fractional part $\kappa = (\eta \lambda_{\star})^{-1} - \lfloor (\eta \lambda_{\star})^{-1}
  \rfloor$ through $\min\{1 - \kappa, \kappa\}^2$, which cannot be absorbed into a constant
  independent of $d, n, \sigma, k$ (`informal_slow_decay_uniform_lower_counterexample`).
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

private lemma pigeonhole_grid_dist_ge {k : ℕ} (hk : 1000 ≤ k) :
    let lamMin : ℝ := 1 / 64
    let δ : ℝ := (1 - lamMin) / (k - 1 : ℝ)
    let Γ : Finset ℝ := (Finset.range k).image fun m : ℕ => lamMin + (m : ℝ) * δ
    ∃ ℓ : ℕ, (ℓ = k / 6 ∨ ℓ = k / 6 + 1) ∧
      ∀ b ∈ Γ, δ / 6 ≤ |(k : ℝ) / (64 * (ℓ : ℝ)) - b| := by
  intro lamMin δ Γ
  let ℓ₀ : ℕ := k / 6
  have hdiv : 6 * ℓ₀ + k % 6 = k := Nat.div_add_mod k 6
  have hmod : k % 6 < 6 := Nat.mod_lt k (by decide)
  have h6_lo : (k : ℝ) - 5 ≤ 6 * (ℓ₀ : ℝ) := by
    have h1 : k ≤ 6 * ℓ₀ + 5 := by omega
    have h2 : (k : ℝ) ≤ 6 * (ℓ₀ : ℝ) + 5 := by exact_mod_cast h1
    linarith
  have h6_hi : 6 * (ℓ₀ : ℝ) ≤ (k : ℝ) := by exact_mod_cast (by omega : 6 * ℓ₀ ≤ k)
  have hk_r : (1000 : ℝ) ≤ k := by exact_mod_cast hk
  have hk1_pos : (0 : ℝ) < (k : ℝ) - 1 := by linarith
  have hℓ₀_pos : (0 : ℝ) < ℓ₀ := by linarith
  have hδ_pos : 0 < δ := by dsimp [δ, lamMin]; exact div_pos (by norm_num) hk1_pos
  set x₀ : ℝ := (k : ℝ) / (64 * (ℓ₀ : ℝ))
  set x₁ : ℝ := (k : ℝ) / (64 * ((ℓ₀ : ℝ) + 1))
  have hdiff_eq : x₀ - x₁ = (k : ℝ) / (64 * (ℓ₀ : ℝ) * ((ℓ₀ : ℝ) + 1)) := by
    dsimp [x₀, x₁]; field_simp; ring
  have hδ_eq : δ = 63 / (64 * ((k : ℝ) - 1)) := by dsimp [δ, lamMin]; field_simp; ring
  have hdiff_lb : δ / 2 ≤ x₀ - x₁ := by
    rw [hdiff_eq, hδ_eq, div_div, div_le_div_iff₀ (by positivity) (by positivity)]
    have hmul : 63 * (ℓ₀ : ℝ) * ((ℓ₀ : ℝ) + 1) ≤ (7 / 4 : ℝ) * (k : ℝ) ^ 2 + (21 / 2 : ℝ) * k := by
      have h1 : 36 * (ℓ₀ : ℝ) * ((ℓ₀ : ℝ) + 1) ≤ (k : ℝ) ^ 2 + 6 * k := by nlinarith
      linarith
    nlinarith
  have hdiff_ub : x₀ - x₁ ≤ (2 / 3 : ℝ) * δ := by
    rw [hdiff_eq, hδ_eq, show (2 / 3 : ℝ) * (63 / (64 * ((k : ℝ) - 1))) =
      21 / (32 * ((k : ℝ) - 1)) by field_simp; ring,
      div_le_div_iff₀ (by positivity) (by positivity)]
    have hmul : (7 / 2 : ℝ) * (k : ℝ) ^ 2 - 14 * k - 35 / 2 ≤
        126 * (ℓ₀ : ℝ) * ((ℓ₀ : ℝ) + 1) := by
      have h1 : ((k : ℝ) - 5) * ((k : ℝ) + 1) ≤ 36 * (ℓ₀ : ℝ) * ((ℓ₀ : ℝ) + 1) := by nlinarith
      linarith
    nlinarith
  by_cases hnear : ∃ b ∈ Γ, |x₀ - b| < δ / 6
  · obtain ⟨b₁, hb₁_mem, hb₁_lt⟩ := hnear
    obtain ⟨m₁, _, hb₁_eq⟩ := Finset.mem_image.mp hb₁_mem
    refine ⟨ℓ₀ + 1, Or.inr rfl, fun b₂ hb₂_mem => ?_⟩
    rw [Nat.cast_add, Nat.cast_one]
    change δ / 6 ≤ |x₁ - b₂|
    by_contra hlt
    push Not at hlt
    obtain ⟨m₂, _, hb₂_eq⟩ := Finset.mem_image.mp hb₂_mem
    rcases eq_or_ne m₁ m₂ with rfl | hne
    · have hb_eq : b₁ = b₂ := by rw [← hb₁_eq, ← hb₂_eq]
      have h1 : |x₀ - x₁| ≤ |x₀ - b₁| + |x₁ - b₂| := by
        rw [hb_eq]
        calc |x₀ - x₁| = |(x₀ - b₂) - (x₁ - b₂)| := by ring_nf
          _ ≤ |x₀ - b₂| + |x₁ - b₂| := abs_sub _ _
      have h2 : |x₀ - x₁| < δ / 3 := by linarith
      have h3 : x₀ - x₁ ≤ |x₀ - x₁| := le_abs_self _
      linarith
    · have hm_diff : (1 : ℝ) ≤ |(m₁ : ℝ) - (m₂ : ℝ)| := by
        rcases lt_or_gt_of_ne hne with hlt_m | hgt_m
        · have : (m₁ : ℝ) + 1 ≤ m₂ := by exact_mod_cast hlt_m
          rw [abs_of_neg (by linarith)]; linarith
        · have : (m₂ : ℝ) + 1 ≤ m₁ := by exact_mod_cast hgt_m
          rw [abs_of_pos (by linarith)]; linarith
      have hb_sep : δ ≤ |b₁ - b₂| := by
        rw [← hb₁_eq, ← hb₂_eq, show lamMin + (m₁ : ℝ) * δ - (lamMin + (m₂ : ℝ) * δ) =
          ((m₁ : ℝ) - (m₂ : ℝ)) * δ by ring, abs_mul, abs_of_pos hδ_pos]
        exact le_mul_of_one_le_left hδ_pos.le hm_diff
      have htri : |b₁ - b₂| ≤ |x₀ - b₁| + |x₀ - x₁| + |x₁ - b₂| := by
        have h1 : |b₁ - b₂| ≤ |b₁ - x₀| + |x₀ - b₂| := abs_sub_le _ _ _
        have h2 : |x₀ - b₂| ≤ |x₀ - x₁| + |x₁ - b₂| := abs_sub_le _ _ _
        rw [abs_sub_comm b₁ x₀] at h1
        linarith
      have hpos : 0 ≤ x₀ - x₁ := by linarith
      rw [abs_of_nonneg hpos] at htri
      linarith
  · push Not at hnear
    exact ⟨ℓ₀, Or.inl rfl, hnear⟩

private lemma slow_decay_counterexample_gd_ub
    {d k ℓ : ℕ} [NeZero d] {Ω : Type*} [MeasurableSpace Ω]
    (M : LinearRegressionModel d d Ω)
    {lamMin η κ C_num : ℝ}
    (hk : 1000 ≤ k) (hd : 1000 ≤ d) (hℓ_lt_k : ℓ < k)
    (hlamMin : lamMin = 1 / 64) (hη : η = (k * lamMin)⁻¹) (hκ0 : 0 < κ) (hκ1 : κ < 1)
    (hopt_gt : 1 / 12 < M.optLam) (hopt_lt : M.optLam < 1 / 8)
    (hinv_eq : (η * M.optLam)⁻¹ = (ℓ : ℝ) + κ)
    (hrank : M.sampleCov.rank = d)
    (heig : ∀ i : Fin M.sampleCov.rank, M.posEigenvalues i = ((i : ℕ) + 1 : ℝ) ^ (-(1 / 2 : ℝ)))
    (hψ : M.ψ = 1) (hC_num : C_num = 36 * 1536 ^ 2 + 432) :
    M.excessRisk (M.spectralShrinker (gdShrinker η ℓ)) ≤
      16 * κ ^ 2 * (d : ℝ) ^ (-(1 / 2 : ℝ)) + C_num / (d : ℝ) := by
  have hk_r : (1000 : ℝ) ≤ k := by exact_mod_cast hk
  have hd_pos : (0 : ℝ) < d := Nat.cast_pos.mpr (NeZero.pos d)
  have hη_eq : η = 64 / (k : ℝ) := by rw [hη, hlamMin]; field_simp
  have hη_pos : 0 < η := by rw [hη_eq]; positivity
  have hη_le_half : η ≤ 1 / 2 := by rw [hη_eq, div_le_iff₀ (by linarith)]; linarith
  have hlam0 : 0 < M.optLam := M.optLam_pos
  rw [excessRisk_gdShrinker, hψ, one_mul]
  have hterm_le : ∀ i : Fin M.sampleCov.rank,
      (M.optLam⁻¹ + (M.posEigenvalues i)⁻¹) *
          ((1 - η * M.posEigenvalues i) ^ ℓ - M.optLam / (M.optLam + M.posEigenvalues i)) ^ 2 ≤
        64 * κ ^ 2 * ((i : ℕ) + 1 : ℝ) ^ (-(1 / 2 : ℝ)) +
          96 * 1536 ^ 2 * (((i : ℕ) + 1 : ℝ) ^ (-(1 / 2 : ℝ))) ^ 3 +
          if M.optLam < ((i : ℕ) + 1 : ℝ) ^ (-(1 / 2 : ℝ)) then 24 else 0 := by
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
      have hsi_lt_inv : si < η⁻¹ := by
        rw [← one_div, lt_div_iff₀ hη_pos]
        linarith
      have hmatch := rpow_optIterCount_eq hlam0 hη_pos hsi_pos hηsi_lt1
      rw [← Real.rpow_natCast (1 - η * si) ℓ]
      have ht_le_inv := optIterCount_le_inv hlam0 hη_pos hsi_pos.le hsi_lt_inv
      have ht_sub_le := optIterCount_sub_le hlam0 hη_pos hsi_pos.le hsi_le_opt hηsi_lt1
      have hinv_le_k : (η * M.optLam)⁻¹ ≤ (k : ℝ) := by
        have hℓ1 : (ℓ : ℝ) + 1 ≤ (k : ℝ) := by exact_mod_cast hℓ_lt_k
        rw [hinv_eq]
        linarith
      have hsub_bound : (si / M.optLam) * (1 + (2 * η * M.optLam)⁻¹) ≤ 12 * (k : ℝ) * si := by
        have h1 : 1 + (2 * η * M.optLam)⁻¹ ≤ (k : ℝ) := by
          have : (2 * η * M.optLam)⁻¹ = (η * M.optLam)⁻¹ / 2 := by ring
          linarith
        have h2 : M.optLam⁻¹ ≤ 12 := (inv_lt_comm₀ hlam0 (by norm_num)).mpr (by linarith) |>.le
        calc (si / M.optLam) * (1 + (2 * η * M.optLam)⁻¹)
            ≤ (12 * si) * (k : ℝ) := by
              rw [div_eq_mul_inv, mul_comm si M.optLam⁻¹]
              exact mul_le_mul (mul_le_mul_of_nonneg_right h2 hsi_pos.le) h1
                (by positivity) (by positivity)
          _ = 12 * (k : ℝ) * si := by ring
      have hdiff_t : |(ℓ : ℝ) - optIterCount M.optLam η si| ≤ κ + 12 * (k : ℝ) * si := by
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
          (κ + 12 * (k : ℝ) * si) * (2 * η * si) := by
        rw [← hmatch]
        exact (abs_rpow_sub_rpow_le h1msi_pos h1msi_le1 (Nat.cast_nonneg ℓ) ht_nn).trans
          (mul_le_mul hdiff_t (mul_assoc 2 η si ▸ neg_log_one_sub_le_two_mul hηsi_nn hηsi_le)
            (neg_nonneg.mpr (Real.log_nonpos h1msi_pos.le h1msi_le1)) (by positivity))
      have hprod_le : (κ + 12 * (k : ℝ) * si) * (2 * η * si) ≤ κ * si + 1536 * si ^ 2 := by
        have hkη : (k : ℝ) * η = 64 := by rw [hη_eq]; field_simp
        have h2η : 2 * η ≤ 1 := by linarith
        calc (κ + 12 * (k : ℝ) * si) * (2 * η * si)
            = (2 * η) * (κ * si) + 24 * ((k : ℝ) * η) * si ^ 2 := by ring
          _ ≤ 1 * (κ * si) + 24 * 64 * si ^ 2 := by
              rw [hkη]
              exact add_le_add (mul_le_mul_of_nonneg_right h2η (by positivity)) le_rfl
          _ = κ * si + 1536 * si ^ 2 := by ring
      have hsq_le : ((1 - η * si) ^ (ℓ : ℝ) - M.optLam / (M.optLam + si)) ^ 2 ≤
          2 * κ ^ 2 * si ^ 2 + 2 * 1536 ^ 2 * si ^ 4 := by
        have h1 : ((1 - η * si) ^ (ℓ : ℝ) - M.optLam / (M.optLam + si)) ^ 2 ≤
            (κ * si + 1536 * si ^ 2) ^ 2 := by
          rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) (hpow_diff.trans hprod_le) 2
        have hid : 2 * κ ^ 2 * si ^ 2 + 2 * 1536 ^ 2 * si ^ 4 - (κ * si + 1536 * si ^ 2) ^ 2 =
            (κ * si - 1536 * si ^ 2) ^ 2 := by ring
        linarith [sq_nonneg (κ * si - 1536 * si ^ 2)]
      have hinv_sum : M.optLam⁻¹ + si⁻¹ ≤ 2 * si⁻¹ := by
        have := inv_anti₀ hsi_pos hsi_le_opt; linarith
      have hfinal : (M.optLam⁻¹ + si⁻¹) *
            ((1 - η * si) ^ (ℓ : ℝ) - M.optLam / (M.optLam + si)) ^ 2 ≤
          4 * κ ^ 2 * si + 4 * 1536 ^ 2 * si ^ 3 := by
        calc _ ≤ (2 * si⁻¹) * (2 * κ ^ 2 * si ^ 2 + 2 * 1536 ^ 2 * si ^ 4) :=
              mul_le_mul hinv_sum hsq_le (sq_nonneg _) (by positivity)
          _ = 4 * κ ^ 2 * si + 4 * 1536 ^ 2 * si ^ 3 := by field_simp; ring
      linarith [hfinal, show 0 ≤ 60 * κ ^ 2 * si + 92 * 1536 ^ 2 * si ^ 3 by positivity]
    · rw [ite_eq_left_iff.mpr (fun h => absurd hopt_lt_si h)]
      have hinv_sum : M.optLam⁻¹ + si⁻¹ ≤ 24 := by
        have h1 : M.optLam⁻¹ ≤ 12 := (inv_lt_comm₀ hlam0 (by norm_num)).mpr (by linarith) |>.le
        linarith [inv_anti₀ hlam0 hopt_lt_si.le]
      have hsq_le1 : ((1 - η * si) ^ ℓ - M.optLam / (M.optLam + si)) ^ 2 ≤ 1 := by
        have hp1 : 0 ≤ (1 - η * si) ^ ℓ := pow_nonneg h1msi_pos.le ℓ
        have hp2 : (1 - η * si) ^ ℓ ≤ 1 := pow_le_one₀ h1msi_pos.le h1msi_le1
        have hb1 : 0 ≤ M.optLam / (M.optLam + si) := by positivity
        have hb2 : M.optLam / (M.optLam + si) ≤ 1 :=
          div_le_one_of_le₀ (by linarith) (by positivity)
        have hdiff_nn : -1 ≤ (1 - η * si) ^ ℓ - M.optLam / (M.optLam + si) := by linarith
        have hdiff_le1 : (1 - η * si) ^ ℓ - M.optLam / (M.optLam + si) ≤ 1 := by linarith
        have habs : |(1 - η * si) ^ ℓ - M.optLam / (M.optLam + si)| ≤ 1 :=
          abs_le.mpr ⟨hdiff_nn, hdiff_le1⟩
        calc ((1 - η * si) ^ ℓ - M.optLam / (M.optLam + si)) ^ 2
            = |(1 - η * si) ^ ℓ - M.optLam / (M.optLam + si)| ^ 2 := (sq_abs _).symm
          _ ≤ 1 ^ 2 := by gcongr
          _ = 1 := one_pow 2
      have h24 : (M.optLam⁻¹ + si⁻¹) *
          ((1 - η * si) ^ ℓ - M.optLam / (M.optLam + si)) ^ 2 ≤ 24 := by
        calc (M.optLam⁻¹ + si⁻¹) * ((1 - η * si) ^ ℓ - M.optLam / (M.optLam + si)) ^ 2
            ≤ 24 * 1 := mul_le_mul hinv_sum hsq_le1 (sq_nonneg _) (by norm_num)
          _ = 24 := mul_one 24
      linarith [h24, show 0 ≤ 64 * κ ^ 2 * si + 96 * 1536 ^ 2 * si ^ 3 by positivity]
  have hsum_big_le :
      (∑ i : Fin M.sampleCov.rank, if M.optLam < ((i : ℕ) + 1 : ℝ) ^ (-(1 / 2 : ℝ))
          then (24 : ℝ) else 0) ≤ 3456 := by
    have hterm_144 : ∀ i : Fin M.sampleCov.rank,
        (if M.optLam < ((i : ℕ) + 1 : ℝ) ^ (-(1 / 2 : ℝ)) then (24 : ℝ) else 0) ≤
          if (i : ℕ) < 144 then (24 : ℝ) else 0 := by
      intro i; split_ifs with hgt hlt
      · exact le_rfl
      · exfalso
        have hi144 : (144 : ℝ) ≤ (i : ℕ) + 1 := by exact_mod_cast (by omega : 144 ≤ (i : ℕ) + 1)
        have hle12 : ((i : ℕ) + 1 : ℝ) ^ (-(1 / 2 : ℝ)) ≤ 1 / 12 := by
          have h1 := Real.rpow_le_rpow_of_nonpos (by norm_num : (0 : ℝ) < 144) hi144
            (by norm_num : -(1 / 2 : ℝ) ≤ 0)
          have h144_eq : (144 : ℝ) ^ (-(1 / 2 : ℝ)) = 1 / 12 := by
            rw [show (144 : ℝ) = 12 ^ (2 : ℝ) by norm_num, ← Real.rpow_mul (by norm_num)]
            norm_num
          linarith
        linarith
      · norm_num
      · exact le_rfl
    calc _ ≤ ∑ i : Fin M.sampleCov.rank, (if (i : ℕ) < 144 then (24 : ℝ) else 0) :=
          Finset.sum_le_sum fun i _ => hterm_144 i
      _ = ∑ i ∈ Finset.range M.sampleCov.rank, (if i < 144 then (24 : ℝ) else 0) :=
          Fin.sum_univ_eq_sum_range (fun i : ℕ => if i < 144 then (24 : ℝ) else 0) _
      _ = ∑ i ∈ Finset.range 144, (if i < 144 then (24 : ℝ) else 0) := by
          rw [hrank]
          exact (Finset.sum_subset (Finset.range_mono (by omega : 144 ≤ d))
            fun i _ hi => ite_eq_right (by simpa [Finset.mem_range] using hi)).symm
      _ = ∑ _i ∈ Finset.range 144, (24 : ℝ) :=
          Finset.sum_congr rfl fun i hi => ite_eq_left (Finset.mem_range.mp hi)
      _ = 3456 := by norm_num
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
      64 * κ ^ 2 * (2 * (d : ℝ) ^ (1 / 2 : ℝ)) + 96 * 1536 ^ 2 * 3 + 3456 := by
    calc _ ≤ ∑ i : Fin M.sampleCov.rank,
          (64 * κ ^ 2 * ((i : ℕ) + 1 : ℝ) ^ (-(1 / 2 : ℝ)) +
            96 * 1536 ^ 2 * (((i : ℕ) + 1 : ℝ) ^ (-(1 / 2 : ℝ))) ^ 3 +
            if M.optLam < ((i : ℕ) + 1 : ℝ) ^ (-(1 / 2 : ℝ)) then 24 else 0) :=
          Finset.sum_le_sum fun i _ => hterm_le i
      _ = 64 * κ ^ 2 * ∑ i : Fin M.sampleCov.rank, ((i : ℕ) + 1 : ℝ) ^ (-(1 / 2 : ℝ)) +
          96 * 1536 ^ 2 * ∑ i : Fin M.sampleCov.rank,
            (((i : ℕ) + 1 : ℝ) ^ (-(1 / 2 : ℝ))) ^ 3 +
          ∑ i : Fin M.sampleCov.rank,
            if M.optLam < ((i : ℕ) + 1 : ℝ) ^ (-(1 / 2 : ℝ)) then (24 : ℝ) else 0 := by
          simp_rw [Finset.sum_add_distrib, ← Finset.mul_sum]
      _ ≤ _ := by gcongr
  have hpre : M.optLam / d ≤ 1 / (8 * (d : ℝ)) :=
    (div_le_div_of_nonneg_right hopt_lt.le hd_pos.le).trans_eq (div_div 1 8 (d : ℝ))
  have hsum_nn : 0 ≤ ∑ i : Fin M.sampleCov.rank,
      (M.optLam⁻¹ + (M.posEigenvalues i)⁻¹) *
        ((1 - η * M.posEigenvalues i) ^ ℓ - M.optLam / (M.optLam + M.posEigenvalues i)) ^ 2 :=
    Finset.sum_nonneg fun i _ => by
      have hsi := M.posEigenvalues_pos i; positivity
  have h1 := mul_le_mul hpre hsum_all hsum_nn (by positivity)
  have hrpow_id : (d : ℝ) ^ (1 / 2 : ℝ) / (d : ℝ) = (d : ℝ) ^ (-(1 / 2 : ℝ)) := by
    rw [div_eq_mul_inv, ← Real.rpow_neg_one, ← Real.rpow_add hd_pos]; congr 1; norm_num
  refine h1.trans_eq ?_
  rw [show (1 / (8 * (d : ℝ))) *
        (64 * κ ^ 2 * (2 * (d : ℝ) ^ (1 / 2 : ℝ)) + 96 * 1536 ^ 2 * 3 + 3456) =
      16 * κ ^ 2 * ((d : ℝ) ^ (1 / 2 : ℝ) / (d : ℝ)) + C_num / (d : ℝ) by
    rw [hC_num]; ring, hrpow_id]

private lemma slow_decay_counterexample_ridge_lb
    {d k j : ℕ} [NeZero d] {Ω : Type*} [MeasurableSpace Ω]
    (M : LinearRegressionModel d d Ω) {lamMin δ eps : ℝ}
    (hk : 1000 ≤ k) (hd : 1000 ≤ d)
    (hlamMin : lamMin = 1 / 64) (hδ : δ = (1 - lamMin) / (k - 1 : ℝ))
    (hopt_gt : 1 / 12 < M.optLam) (hopt_lt : M.optLam < 1 / 8)
    (hrank : M.sampleCov.rank = d)
    (heig : ∀ i : Fin M.sampleCov.rank, M.posEigenvalues i = ((i : ℕ) + 1 : ℝ) ^ (-(1 / 2 : ℝ)))
    (hψ : M.ψ = 1) (hj : j ≤ k - 2) (heps0 : 0 < eps) (heps1 : eps < 1)
    (hopt_grid : M.optLam = lamMin + ((j : ℝ) + eps) * δ) :
    (min (1 - eps) eps ^ 2 * δ ^ 2 / (32 * M.optLam ^ 3)) * (d : ℝ) ^ (-(1 / 2 : ℝ)) ≤
      M.classExcessRisk (uniformRidgeGrid lamMin k) := by
  have hk2 : 2 ≤ k := by omega
  have hk_r : (1000 : ℝ) ≤ k := by exact_mod_cast hk
  have hd_pos : (0 : ℝ) < d := Nat.cast_pos.mpr (NeZero.pos d)
  have hδ_pos : 0 < δ := by rw [hδ, hlamMin]; exact div_pos (by norm_num) (by linarith)
  have hlam0 : 0 < M.optLam := M.optLam_pos
  have hδ_le : δ ≤ M.optLam := by
    have h1 : δ ≤ 1 / 12 := by rw [hδ, hlamMin, div_le_iff₀ (by linarith)]; linarith
    linarith
  have hrb := (ridge_fine_discretization_bounds M hk2 hδ (by rw [hlamMin]; norm_num)
    (by rw [hlamMin]; linarith) (by linarith) hδ_pos hδ_le hj heps0.le heps1.le
    hopt_grid hψ).1
  have hsqrt_tele : (d : ℝ) ^ (1 / 2 : ℝ) ≤
      ∑ i ∈ Finset.Ico 144 d, ((i : ℝ) + 1) ^ (-(1 / 2 : ℝ)) := by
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
    have htele : ∀ m : ℕ, 144 ≤ m →
        ∑ i ∈ Finset.Ico 144 m, (Real.sqrt ((i : ℝ) + 2) - Real.sqrt ((i : ℝ) + 1)) =
          Real.sqrt ((m : ℝ) + 1) - Real.sqrt 145 := by
      intro m hm
      induction m, hm using Nat.le_induction with
      | base => norm_num
      | succ m hm ih =>
        rw [Finset.sum_Ico_succ_top hm, ih, Nat.cast_add, Nat.cast_one]
        ring
    have hsum_tele : ∑ i ∈ Finset.Ico 144 d,
        2 * (Real.sqrt ((i : ℝ) + 2) - Real.sqrt ((i : ℝ) + 1)) =
        2 * (Real.sqrt ((d : ℝ) + 1) - Real.sqrt 145) := by
      rw [← Finset.mul_sum, htele d (by omega)]
    have h145 : Real.sqrt 145 ≤ 13 := Real.sqrt_le_iff.mpr ⟨by norm_num, by norm_num⟩
    have hd26 : (26 : ℝ) ≤ Real.sqrt (d : ℝ) :=
      Real.le_sqrt_of_sq_le (by exact_mod_cast (by omega : 26 ^ 2 ≤ d))
    have hd_succ : Real.sqrt (d : ℝ) ≤ Real.sqrt ((d : ℝ) + 1) := Real.sqrt_le_sqrt (by linarith)
    calc (d : ℝ) ^ (1 / 2 : ℝ) = Real.sqrt (d : ℝ) := (Real.sqrt_eq_rpow (d : ℝ)).symm
      _ ≤ 2 * (Real.sqrt ((d : ℝ) + 1) - Real.sqrt 145) := by linarith
      _ = ∑ i ∈ Finset.Ico 144 d,
            2 * (Real.sqrt ((i : ℝ) + 2) - Real.sqrt ((i : ℝ) + 1)) := hsum_tele.symm
      _ ≤ ∑ i ∈ Finset.Ico 144 d, ((i : ℝ) + 1) ^ (-(1 / 2 : ℝ)) :=
            Finset.sum_le_sum fun i _ => hpt i
  have hint_lb : (δ ^ 2 / M.optLam ^ 4) * (d : ℝ) ^ (-(1 / 2 : ℝ)) ≤
      ∫ s, ridgeErrorFun M.optLam δ s ∂(M.spectralMeasure : Measure ℝ) := by
    rw [M.integral_spectralMeasure_of_zero_eq_zero (ridgeErrorFun_zero hlam0.le δ)]
    have hsum_ge : (δ ^ 2 / M.optLam ^ 4) * (d : ℝ) ^ (1 / 2 : ℝ) ≤
        ∑ i : Fin M.sampleCov.rank, ridgeErrorFun M.optLam δ (M.posEigenvalues i) := by
      have hterm : ∀ i : Fin M.sampleCov.rank,
          (if 144 ≤ (i : ℕ) then (δ ^ 2 / M.optLam ^ 4) * (((i : ℕ) + 1 : ℝ) ^ (-(1 / 2 : ℝ)))
            else 0) ≤ ridgeErrorFun M.optLam δ (M.posEigenvalues i) := by
        intro i; split_ifs with h144
        · rw [heig i, ridgeErrorFun_apply]
          have hsi_le : ((i : ℕ) + 1 : ℝ) ^ (-(1 / 2 : ℝ)) ≤ 1 / 12 := by
            have h144r : (144 : ℝ) ≤ (i : ℕ) + 1 := by exact_mod_cast (by omega : 144 ≤ (i : ℕ) + 1)
            have h1 := Real.rpow_le_rpow_of_nonpos (by norm_num : (0 : ℝ) < 144) h144r
              (by norm_num : -(1 / 2 : ℝ) ≤ 0)
            have h144_eq : (144 : ℝ) ^ (-(1 / 2 : ℝ)) = 1 / 12 := by
              rw [show (144 : ℝ) = 12 ^ (2 : ℝ) by norm_num, ← Real.rpow_mul (by norm_num)]
              norm_num
            linarith
          rw [ite_eq_right (by linarith : ¬ M.optLam < ((i : ℕ) + 1 : ℝ) ^ (-(1 / 2 : ℝ)))]
          exact le_of_eq (by ring)
        · rw [ridgeErrorFun_apply]; have hsi0 := M.posEigenvalues_pos i; split_ifs <;> positivity
      have hsub_sum :
          (∑ i ∈ Finset.Ico 144 d, (δ ^ 2 / M.optLam ^ 4) * ((i : ℝ) + 1) ^ (-(1 / 2 : ℝ))) =
            ∑ i : Fin M.sampleCov.rank,
              if 144 ≤ (i : ℕ) then (δ ^ 2 / M.optLam ^ 4) * (((i : ℕ) + 1 : ℝ) ^ (-(1 / 2 : ℝ)))
              else 0 := by
        have hcongr : (∑ i : Fin M.sampleCov.rank,
            if 144 ≤ (i : ℕ) then (δ ^ 2 / M.optLam ^ 4) * (((i : ℕ) + 1 : ℝ) ^ (-(1 / 2 : ℝ)))
            else 0) =
            ∑ i : Fin d,
              if 144 ≤ (i : ℕ) then (δ ^ 2 / M.optLam ^ 4) * (((i : ℕ) + 1 : ℝ) ^ (-(1 / 2 : ℝ)))
              else 0 := by
          refine Finset.sum_equiv (Fin.castOrderIso hrank).toEquiv
            (fun _ => by simp) (fun _ _ => rfl)
        rw [hcongr, Fin.sum_univ_eq_sum_range (fun i : ℕ =>
          if 144 ≤ i then (δ ^ 2 / M.optLam ^ 4) * ((i : ℝ) + 1) ^ (-(1 / 2 : ℝ)) else 0),
          ← Finset.sum_filter,
          show (Finset.range d).filter (fun i => 144 ≤ i) = Finset.Ico 144 d by
            ext i; simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_Ico]; omega]
      calc (δ ^ 2 / M.optLam ^ 4) * (d : ℝ) ^ (1 / 2 : ℝ)
          ≤ (δ ^ 2 / M.optLam ^ 4) *
              ∑ i ∈ Finset.Ico 144 d, ((i : ℝ) + 1) ^ (-(1 / 2 : ℝ)) :=
            mul_le_mul_of_nonneg_left hsqrt_tele (by positivity)
        _ = ∑ i ∈ Finset.Ico 144 d,
              (δ ^ 2 / M.optLam ^ 4) * ((i : ℝ) + 1) ^ (-(1 / 2 : ℝ)) := Finset.mul_sum _ _ _
        _ = ∑ i : Fin M.sampleCov.rank,
              if 144 ≤ (i : ℕ) then (δ ^ 2 / M.optLam ^ 4) * (((i : ℕ) + 1 : ℝ) ^ (-(1 / 2 : ℝ)))
              else 0 := hsub_sum
        _ ≤ ∑ i : Fin M.sampleCov.rank, ridgeErrorFun M.optLam δ (M.posEigenvalues i) :=
            Finset.sum_le_sum fun i _ => hterm i
    have hrpow_id : (d : ℝ)⁻¹ * (d : ℝ) ^ (1 / 2 : ℝ) = (d : ℝ) ^ (-(1 / 2 : ℝ)) := by
      rw [← Real.rpow_neg_one, ← Real.rpow_add hd_pos]; congr 1; norm_num
    calc (δ ^ 2 / M.optLam ^ 4) * (d : ℝ) ^ (-(1 / 2 : ℝ))
        = (d : ℝ)⁻¹ * ((δ ^ 2 / M.optLam ^ 4) * (d : ℝ) ^ (1 / 2 : ℝ)) := by rw [← hrpow_id]; ring
      _ ≤ (d : ℝ)⁻¹ * ∑ i : Fin M.sampleCov.rank,
            ridgeErrorFun M.optLam δ (M.posEigenvalues i) :=
          mul_le_mul_of_nonneg_left hsum_ge (by positivity)
  have hmul := mul_le_mul_of_nonneg_left hint_lb
    (by positivity : 0 ≤ (1 / 32 : ℝ) * min (1 - eps) eps ^ 2 * M.optLam)
  refine le_trans ?_ (hmul.trans hrb)
  have hlam_ne : M.optLam ≠ 0 := hlam0.ne'
  have hid : M.optLam / M.optLam ^ 4 = (M.optLam ^ 3)⁻¹ := by
    rw [div_eq_mul_inv, show M.optLam ^ 4 = M.optLam * M.optLam ^ 3 by ring,
      mul_inv, ← mul_assoc, mul_inv_cancel₀ hlam_ne, one_mul]
  exact le_of_eq (by
    calc min (1 - eps) eps ^ 2 * δ ^ 2 / (32 * M.optLam ^ 3) * (d : ℝ) ^ (-(1 / 2 : ℝ))
        = (min (1 - eps) eps ^ 2 * δ ^ 2 / 32) * (M.optLam ^ 3)⁻¹ * (d : ℝ) ^ (-(1 / 2 : ℝ)) := by
          ring
      _ = (min (1 - eps) eps ^ 2 * δ ^ 2 / 32) * (M.optLam / M.optLam ^ 4) *
            (d : ℝ) ^ (-(1 / 2 : ℝ)) := by rw [hid]
      _ = (1 / 32 : ℝ) * min (1 - eps) eps ^ 2 * M.optLam *
            ((δ ^ 2 / M.optLam ^ 4) * (d : ℝ) ^ (-(1 / 2 : ℝ))) := by ring)

private lemma slow_decay_counterexample_risk_bound
    {d k ℓ j : ℕ} [NeZero d] {Ω : Type*} [MeasurableSpace Ω]
    (M : LinearRegressionModel d d Ω)
    {lamMin δ η κ eps C_num : ℝ}
    (hk : 1000 ≤ k) (hd : 1000 ≤ d) (hℓ_ge1 : 1 ≤ ℓ) (hℓ_lt_k : ℓ < k)
    (hlamMin : lamMin = 1 / 64) (hδ : δ = (1 - lamMin) / (k - 1 : ℝ))
    (hη : η = (k * lamMin)⁻¹) (hκ0 : 0 < κ) (hκ1 : κ < 1)
    (hopt_gt : 1 / 12 < M.optLam) (hopt_lt : M.optLam < 1 / 8)
    (hinv_eq : (η * M.optLam)⁻¹ = (ℓ : ℝ) + κ)
    (hrank : M.sampleCov.rank = d)
    (heig : ∀ i : Fin M.sampleCov.rank, M.posEigenvalues i = ((i : ℕ) + 1 : ℝ) ^ (-(1 / 2 : ℝ)))
    (hψ : M.ψ = 1)
    (hj : j ≤ k - 2) (heps0 : 0 < eps) (heps1 : eps < 1)
    (hopt_grid : M.optLam = lamMin + ((j : ℝ) + eps) * δ)
    (hC_num : C_num = 36 * 1536 ^ 2 + 432) :
    M.relSuboptimality (gdGrid η k) (uniformRidgeGrid lamMin k) ≤
      ((1 / min (1 - eps) eps ^ 2) * (M.optLam ^ 4 / lamMin ^ 2)) *
        ((32 / (4096 * M.optLam)) *
          (16 * κ ^ 2 / δ ^ 2 + C_num / ((d : ℝ) ^ (1 / 2 : ℝ) * δ ^ 2))) := by
  have hd_pos : (0 : ℝ) < d := Nat.cast_pos.mpr (NeZero.pos d)
  have hlam0 : 0 < M.optLam := M.optLam_pos
  have hk_r : (1000 : ℝ) ≤ k := by exact_mod_cast hk
  have hδ_pos : 0 < δ := by rw [hδ, hlamMin]; exact div_pos (by norm_num) (by linarith)
  have hgd_mem : gdShrinker η ℓ ∈ gdGrid η k := by
    change gdShrinker η ℓ ∈ @Finset.image ℕ (ℝ → ℝ) (Classical.decEq _)
      (fun m : ℕ => gdShrinker η (m + 1)) (Finset.range k)
    rw [@Finset.mem_image ℕ (ℝ → ℝ) (Classical.decEq _)]
    exact ⟨ℓ - 1, Finset.mem_range.mpr (by omega), by rw [Nat.sub_add_cancel hℓ_ge1]⟩
  have hgd_class_le : M.classExcessRisk (gdGrid η k) ≤
      M.excessRisk (M.spectralShrinker (gdShrinker η ℓ)) := by
    rw [M.classExcessRisk_eq_min' (gdGrid η k) (gdGrid_nonempty η (by omega))]
    exact Finset.min'_le _ _ (Finset.mem_image_of_mem _ hgd_mem)
  have hgd_ub := slow_decay_counterexample_gd_ub M hk hd hℓ_lt_k hlamMin hη hκ0 hκ1 hopt_gt hopt_lt
    hinv_eq hrank heig hψ hC_num
  have hridge_lb := slow_decay_counterexample_ridge_lb M hk hd hlamMin hδ hopt_gt hopt_lt
    hrank heig hψ hj heps0 heps1 hopt_grid
  have hmin_pos : 0 < min (1 - eps) eps ^ 2 := sq_pos_of_pos (lt_min (sub_pos.mpr heps1) heps0)
  have hridge_pos :
      0 < (min (1 - eps) eps ^ 2 * δ ^ 2 / (32 * M.optLam ^ 3)) *
        (d : ℝ) ^ (-(1 / 2 : ℝ)) := by positivity
  have hgd_total : M.classExcessRisk (gdGrid η k) ≤
      (16 * κ ^ 2 + C_num / (d : ℝ) ^ (1 / 2 : ℝ)) * (d : ℝ) ^ (-(1 / 2 : ℝ)) := by
    refine hgd_class_le.trans (hgd_ub.trans_eq ?_)
    have hd_rpow : (d : ℝ)⁻¹ = (d : ℝ) ^ (-(1 / 2 : ℝ)) / (d : ℝ) ^ (1 / 2 : ℝ) := by
      rw [← Real.rpow_sub hd_pos, ← Real.rpow_neg_one (d : ℝ)]
      congr 1; norm_num
    rw [div_eq_mul_inv C_num (d : ℝ), hd_rpow]; ring
  have hgd_nn : 0 ≤ M.classExcessRisk (gdGrid η k) :=
    (M.le_classExcessRisk_iff (gdGrid η k) (gdGrid_nonempty η (by omega)) 0).mpr fun _ _ =>
      M.excessRisk_spectralShrinker_nonneg _
  have hratio_le :
      M.relSuboptimality (gdGrid η k) (uniformRidgeGrid lamMin k) ≤
        ((16 * κ ^ 2 + C_num / (d : ℝ) ^ (1 / 2 : ℝ)) * (d : ℝ) ^ (-(1 / 2 : ℝ))) /
          ((min (1 - eps) eps ^ 2 * δ ^ 2 / (32 * M.optLam ^ 3)) *
            (d : ℝ) ^ (-(1 / 2 : ℝ))) := by
    rw [LinearRegressionModel.relSuboptimality_apply]
    exact div_le_div₀ (hgd_nn.trans hgd_total) hgd_total hridge_pos hridge_lb
  refine hratio_le.trans_eq ?_
  have hlam_ne : M.optLam ≠ 0 := hlam0.ne'
  have hrpow_ne : (d : ℝ) ^ (-(1 / 2 : ℝ)) ≠ 0 := (Real.rpow_pos_of_pos hd_pos _).ne'
  have hlamMin_sq : lamMin ^ 2 = 1 / 4096 := by rw [hlamMin]; norm_num
  have hlam_pow_id : M.optLam ^ 4 / (4096 * M.optLam) = M.optLam ^ 3 / 4096 := by
    calc M.optLam ^ 4 / (4096 * M.optLam)
        = (M.optLam ^ 3 / 4096) * (M.optLam / M.optLam) := by ring
      _ = M.optLam ^ 3 / 4096 := by rw [div_self hlam_ne, mul_one]
  rw [mul_div_mul_right _ _ hrpow_ne, show M.optLam ^ 4 / lamMin ^ 2 = 4096 * M.optLam ^ 4 by
      rw [hlamMin_sq]; ring,
    show 16 * κ ^ 2 / δ ^ 2 + C_num / ((d : ℝ) ^ (1 / 2 : ℝ) * δ ^ 2) =
      (16 * κ ^ 2 + C_num / (d : ℝ) ^ (1 / 2 : ℝ)) / δ ^ 2 by ring,
    div_div_eq_mul_div]
  calc (16 * κ ^ 2 + C_num / (d : ℝ) ^ (1 / 2 : ℝ)) * (32 * M.optLam ^ 3) /
          (min (1 - eps) eps ^ 2 * δ ^ 2)
      = ((16 * κ ^ 2 + C_num / (d : ℝ) ^ (1 / 2 : ℝ)) / (min (1 - eps) eps ^ 2 * δ ^ 2)) *
          (32 * 4096 * (M.optLam ^ 3 / 4096)) := by ring
    _ = ((16 * κ ^ 2 + C_num / (d : ℝ) ^ (1 / 2 : ℝ)) / (min (1 - eps) eps ^ 2 * δ ^ 2)) *
          (32 * 4096 * (M.optLam ^ 4 / (4096 * M.optLam))) := by rw [hlam_pow_id]
    _ = ((1 / min (1 - eps) eps ^ 2) * (4096 * M.optLam ^ 4)) *
          ((32 / (4096 * M.optLam)) *
            ((16 * κ ^ 2 + C_num / (d : ℝ) ^ (1 / 2 : ℝ)) / δ ^ 2)) := by ring

/-- Diagonal Gaussian counterexample showing that NO constant `C > 0` independent of `d, n, σ, k`
can replace the `min (1 - κ) κ ^ 2` fractional-part factor in the slow power-law lower bound of
Theorem `thm:Informal`. -/
theorem informal_slow_decay_uniform_lower_counterexample :
    ∀ (K C : ℝ) (r_bound : ℝ → ℝ → ℕ → ℝ → ℝ), 0 < K → 0 < C →
    ∃ (n d : ℕ) (_ : NeZero n) (_ : NeZero d)
      (M : LinearRegressionModel n d ((Fin n → ℝ) × (Fin d → ℝ)))
      (σMin lamMin δ η : ℝ) (k : ℕ) (Γ : Finset ℝ),
      0 < σMin ∧ σMin ≤ M.σ / Real.sqrt 2 ∧
      lamMin = σMin ^ 2 * (d : ℝ) / (n : ℝ) ∧ M.ψ = 1 ∧ M.optLam ≤ 1 ∧
      2 ≤ k ∧ δ = (1 - lamMin) / (k - 1 : ℝ) ∧ η = (k * lamMin)⁻¹ ∧
      Γ = (Finset.range k).image (fun m : ℕ => lamMin + (m : ℝ) * δ) ∧
      K * M.optLam⁻¹ * max 1 (lamMin⁻¹ * Real.log (1 + 1 / M.optLam)) ≤ (k : ℝ) ∧
      M.optLam ∉ Γ ∧
      (∀ m : ℕ, m < k → (η * M.optLam)⁻¹ ≠ (m : ℝ)) ∧
      (∀ i : Fin M.sampleCov.rank, M.posEigenvalues i = ((i : ℕ) + 1 : ℝ) ^ (-(1 / 2 : ℝ))) ∧
      r_bound (1 / 2) M.optLam k lamMin ≤ M.sampleCov.rank ∧
      M.relSuboptimality (gdGrid η k) (uniformRidgeGrid lamMin k) <
        (C / scaledDist δ M.optLam Γ ^ 2) * ((d : ℝ) / n) ^ 2 * (M.σ ^ 2 / σMin) ^ 4 := by
  intro K C r_bound hK hC
  let σMin : ℝ := 1 / 8
  let lamMin : ℝ := 1 / 64
  let k : ℕ := max 1000 (Nat.ceil (K * 12 * 64 * Real.log 13))
  have hk_ge1000 : 1000 ≤ k := le_max_left _ _
  have hk2 : 2 ≤ k := by omega
  have hk_r : (1000 : ℝ) ≤ k := by exact_mod_cast hk_ge1000
  have hk_K : K * 12 * 64 * Real.log 13 ≤ (k : ℝ) :=
    (Nat.le_ceil _).trans
      (by exact_mod_cast le_max_right 1000 (Nat.ceil (K * 12 * 64 * Real.log 13)))
  let δ : ℝ := (1 - lamMin) / (k - 1 : ℝ)
  let η : ℝ := (k * lamMin)⁻¹
  let Γ : Finset ℝ := (Finset.range k).image fun m : ℕ => lamMin + (m : ℝ) * δ
  have hk1_pos : (0 : ℝ) < (k : ℝ) - 1 := by linarith
  have hδ_pos : 0 < δ := by dsimp [δ, lamMin]; exact div_pos (by norm_num) hk1_pos
  have hη_eq : η = 64 / (k : ℝ) := by dsimp [η, lamMin]; field_simp
  have hη_pos : 0 < η := by rw [hη_eq]; positivity
  obtain ⟨ℓ, hℓ_mem, hdist_x⟩ := pigeonhole_grid_dist_ge hk_ge1000
  have hℓ_lo : (k : ℝ) / 6 - 1 ≤ ℓ := by
    have h1 : 6 * (k / 6) + k % 6 = k := Nat.div_add_mod k 6
    have h2 : k % 6 < 6 := Nat.mod_lt k (by decide)
    have h3 : (k : ℝ) ≤ 6 * ((k / 6 : ℕ) : ℝ) + 5 :=
      by exact_mod_cast (by omega : k ≤ 6 * (k / 6) + 5)
    rcases hℓ_mem with rfl | rfl
    · linarith
    · rw [Nat.cast_add, Nat.cast_one]; linarith
  have hℓ_hi : (ℓ : ℝ) ≤ (k : ℝ) / 6 + 1 := by
    have h1 : 6 * (k / 6) ≤ k := Nat.mul_div_le k 6
    have h2 : 6 * ((k / 6 : ℕ) : ℝ) ≤ (k : ℝ) := by exact_mod_cast h1
    rcases hℓ_mem with rfl | rfl
    · linarith
    · rw [Nat.cast_add, Nat.cast_one]; linarith
  have hℓ_ge1 : 1 ≤ ℓ := by
    have : (1 : ℝ) ≤ ℓ := by linarith
    exact_mod_cast this
  have hℓ_lt_k : ℓ < k := by
    have : (ℓ : ℝ) < k := by linarith
    exact_mod_cast this
  let κ : ℝ := min (1 / 20) (Real.sqrt (C * δ ^ 2 / 1600))
  have hκ_pos : 0 < κ := lt_min (by norm_num) (Real.sqrt_pos.mpr (by positivity))
  have hκ_le20 : κ ≤ 1 / 20 := min_le_left _ _
  have hκ_lt1 : κ < 1 := by linarith
  have hκ_sq : (800 / δ ^ 2) * κ ^ 2 ≤ C / 2 := by
    have h1 : κ ≤ Real.sqrt (C * δ ^ 2 / 1600) := min_le_right _ _
    have h2 : κ ^ 2 ≤ C * δ ^ 2 / 1600 := by
      have hsq := pow_le_pow_left₀ hκ_pos.le h1 2
      rwa [Real.sq_sqrt (by positivity)] at hsq
    calc (800 / δ ^ 2) * κ ^ 2 ≤ (800 / δ ^ 2) * (C * δ ^ 2 / 1600) := by gcongr
      _ = C / 2 := by field_simp; ring
  let lamStar : ℝ := (k : ℝ) / (64 * ((ℓ : ℝ) + κ))
  have hlamStar_pos : 0 < lamStar := by dsimp [lamStar]; positivity
  have hlamStar_gt : 1 / 12 < lamStar := by
    dsimp [lamStar]; rw [div_lt_div_iff₀ (by norm_num) (by positivity)]; linarith
  have hlamStar_lt : lamStar < 1 / 8 := by
    dsimp [lamStar]; rw [div_lt_div_iff₀ (by positivity) (by norm_num)]; linarith
  have hshift_le : (k : ℝ) / (64 * (ℓ : ℝ)) - lamStar < (1 / 15 : ℝ) * δ := by
    have hnum_eq : (k : ℝ) / (64 * (ℓ : ℝ)) - lamStar =
        (k : ℝ) * κ / (64 * (ℓ : ℝ) * ((ℓ : ℝ) + κ)) := by
      dsimp [lamStar]; field_simp; ring
    have hδ_eq : δ = 63 / (64 * ((k : ℝ) - 1)) := by dsimp [δ, lamMin]; field_simp; ring
    rw [hnum_eq, hδ_eq, show (1 / 15 : ℝ) * (63 / (64 * ((k : ℝ) - 1))) =
      63 / (960 * ((k : ℝ) - 1)) by field_simp; ring]
    have hden_lb : (k : ℝ) ^ 2 / 40 ≤ (ℓ : ℝ) * ((ℓ : ℝ) + κ) := by
      have h1 : (k : ℝ) / 7 ≤ ℓ := by linarith
      nlinarith
    have h1 : (k : ℝ) * κ / (64 * (ℓ : ℝ) * ((ℓ : ℝ) + κ)) ≤
        ((k : ℝ) / 20) / (64 * ((k : ℝ) ^ 2 / 40)) := by
      refine div_le_div₀ (by positivity) ?_ (by positivity) (by linarith)
      rw [div_eq_mul_inv]
      exact mul_le_mul_of_nonneg_left (by simpa only [one_div] using hκ_le20) (by positivity)
    have h2 : ((k : ℝ) / 20) / (64 * ((k : ℝ) ^ 2 / 40)) < 63 / (960 * ((k : ℝ) - 1)) := by
      rw [div_lt_div_iff₀ (by positivity) (by positivity)]
      nlinarith
    exact h1.trans_lt h2
  have hdist_lam : ∀ b ∈ Γ, δ / 10 ≤ |lamStar - b| := by
    intro b hb
    have h1 : δ / 6 ≤ |(k : ℝ) / (64 * (ℓ : ℝ)) - b| := hdist_x b hb
    have htri : |(k : ℝ) / (64 * (ℓ : ℝ)) - b| ≤
        |lamStar - b| + |(k : ℝ) / (64 * (ℓ : ℝ)) - lamStar| := by
      calc |(k : ℝ) / (64 * (ℓ : ℝ)) - b| =
            |(lamStar - b) + ((k : ℝ) / (64 * (ℓ : ℝ)) - lamStar)| := by ring_nf
        _ ≤ _ := abs_add_le _ _
    have hpos_diff : 0 ≤ (k : ℝ) / (64 * (ℓ : ℝ)) - lamStar := by
      dsimp [lamStar]
      rw [sub_nonneg, div_le_div_iff₀ (by positivity) (by positivity)]
      nlinarith
    rw [abs_of_nonneg hpos_diff] at htri
    linarith
  have hnot_mem : lamStar ∉ Γ := by
    intro hmem
    have h0 := hdist_lam lamStar hmem
    rw [sub_self, abs_zero] at h0
    linarith
  let C_num : ℝ := 36 * 1536 ^ 2 + 432
  let rb : ℝ := r_bound (1 / 2) lamStar k lamMin
  let d : ℕ := max 1000 (max (Nat.ceil rb) (Nat.ceil ((100 * C_num / (C * δ ^ 2)) ^ 2) + 1))
  have hd_ge1000 : 1000 ≤ d := le_max_left _ _
  have : NeZero d := ⟨by omega⟩
  have hd_pos : (0 : ℝ) < d := Nat.cast_pos.mpr (NeZero.pos d)
  have hd_r_bound : rb ≤ (d : ℝ) :=
    (Nat.le_ceil rb).trans (by exact_mod_cast (le_max_left _ _).trans (le_max_right 1000 _))
  have hd_C : (100 * C_num / (C * δ ^ 2)) ^ 2 < (d : ℝ) := by
    have h1 : Nat.ceil ((100 * C_num / (C * δ ^ 2)) ^ 2) + 1 ≤ d :=
      (le_max_right _ _).trans (le_max_right 1000 _)
    have h2 : (100 * C_num / (C * δ ^ 2)) ^ 2 ≤ Nat.ceil ((100 * C_num / (C * δ ^ 2)) ^ 2) :=
      Nat.le_ceil _
    have h3 : (Nat.ceil ((100 * C_num / (C * δ ^ 2)) ^ 2) : ℝ) < d := by exact_mod_cast (by omega :
      Nat.ceil ((100 * C_num / (C * δ ^ 2)) ^ 2) < d)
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
      (∀ i : Fin M'.sampleCov.rank, M'.posEigenvalues i = ((i : ℕ) + 1 : ℝ) ^ (-(1 / 2 : ℝ))) →
      M'.optLam = lamStar → M'.σ ^ 2 = lamStar → M'.ψ = 1 →
      0 < σMin ∧ σMin ≤ M'.σ / Real.sqrt 2 ∧
      lamMin = σMin ^ 2 * (d : ℝ) / (d : ℝ) ∧ M'.ψ = 1 ∧ M'.optLam ≤ 1 ∧
      2 ≤ k ∧ δ = (1 - lamMin) / (k - 1 : ℝ) ∧ η = (k * lamMin)⁻¹ ∧
      Γ = (Finset.range k).image (fun m : ℕ => lamMin + (m : ℝ) * δ) ∧
      K * M'.optLam⁻¹ * max 1 (lamMin⁻¹ * Real.log (1 + 1 / M'.optLam)) ≤ (k : ℝ) ∧
      M'.optLam ∉ Γ ∧
      (∀ m : ℕ, m < k → (η * M'.optLam)⁻¹ ≠ (m : ℝ)) ∧
      (∀ i : Fin M'.sampleCov.rank, M'.posEigenvalues i = ((i : ℕ) + 1 : ℝ) ^ (-(1 / 2 : ℝ))) ∧
      r_bound (1 / 2) M'.optLam k lamMin ≤ M'.sampleCov.rank ∧
      M'.relSuboptimality (gdGrid η k) (uniformRidgeGrid lamMin k) <
        (C / scaledDist δ M'.optLam Γ ^ 2) * ((d : ℝ) / d) ^ 2 * (M'.σ ^ 2 / σMin) ^ 4 := by
    intro M' hrank' heig' hopt' hσ_sq' hψ'
    have hσMin_le : σMin ≤ M'.σ / Real.sqrt 2 := by
      have h1 : σMin ^ 2 ≤ (M'.σ / Real.sqrt 2) ^ 2 := by
        conv_rhs => rw [div_pow, Real.sq_sqrt (by norm_num)]
        rw [hσ_sq']; dsimp [σMin]; linarith
      rw [← Real.sqrt_sq (by dsimp [σMin]; norm_num : 0 ≤ σMin),
        ← Real.sqrt_sq (div_nonneg M'.hσ.le (Real.sqrt_nonneg 2))]
      exact Real.sqrt_le_sqrt h1
    have hlamMin_eq : lamMin = σMin ^ 2 * (d : ℝ) / (d : ℝ) := by
      rw [mul_div_cancel_right₀ _ hd_pos.ne']; dsimp [lamMin, σMin]; norm_num
    have hk_cond :
        K * M'.optLam⁻¹ * max 1 (lamMin⁻¹ * Real.log (1 + 1 / M'.optLam)) ≤ (k : ℝ) := by
      rw [hopt']
      have hopt_inv : lamStar⁻¹ ≤ 12 :=
        (inv_lt_comm₀ hlamStar_pos (by norm_num)).mpr (by linarith) |>.le
      have h1p : 1 + 1 / lamStar ≤ 13 := by
        have : 1 / lamStar ≤ 12 := by simpa only [one_div] using hopt_inv
        linarith
      have hlog13 : Real.log (1 + 1 / lamStar) ≤ Real.log 13 :=
        Real.log_le_log (by positivity) h1p
      have hlog13_gt1 : 1 ≤ 64 * Real.log (1 + 1 / lamStar) := by
        have h5 : (5 : ℝ) < 1 + 1 / lamStar := by
          have : 8 < 1 / lamStar := (lt_div_iff₀ hlamStar_pos).mpr (by linarith)
          linarith
        have hlog1 : 1 < Real.log (1 + 1 / lamStar) :=
          (Real.lt_log_iff_exp_lt (by positivity)).mpr ((by linarith [Real.exp_one_lt_d9] :
            Real.exp 1 < 5).trans h5)
        linarith
      have hmax_le : max 1 (lamMin⁻¹ * Real.log (1 + 1 / lamStar)) ≤ 64 * Real.log 13 := by
        rw [show lamMin⁻¹ = 64 by dsimp [lamMin]; norm_num]
        exact max_le (by linarith) (mul_le_mul_of_nonneg_left hlog13 (by norm_num))
      calc K * lamStar⁻¹ * max 1 (lamMin⁻¹ * Real.log (1 + 1 / lamStar))
          ≤ K * 12 * (64 * Real.log 13) := by gcongr
        _ = K * 12 * 64 * Real.log 13 := by ring
        _ ≤ k := hk_K
    have hinv_eq : (η * M'.optLam)⁻¹ = (ℓ : ℝ) + κ := by
      rw [hopt', hη_eq]
      dsimp [lamStar]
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
    obtain ⟨j, hj, eps, heps0, heps1, hopt_grid⟩ :=
      exists_uniformGrid_coords_of_not_mem hk2 (by dsimp [lamMin]; norm_num) rfl
        (by dsimp [lamMin]; linarith) (by linarith) hnot_mem
    have hdist_eq : scaledDist δ M'.optLam Γ = min (1 - eps) eps := by
      rw [hopt']
      dsimp [δ, Γ]
      exact scaledDist_uniformGrid hk2 (by dsimp [lamMin]; norm_num) hj heps0.le heps1.le hopt_grid
    have hrisk_le := slow_decay_counterexample_risk_bound M' hk_ge1000 hd_ge1000 hℓ_ge1 hℓ_lt_k
      rfl rfl rfl hκ_pos hκ_lt1 (hopt'.symm ▸ hlamStar_gt) (hopt'.symm ▸ hlamStar_lt) hinv_eq
      hrank' heig' hψ' hj heps0 heps1 (hopt'.symm ▸ hopt_grid) rfl
    have hC_num_lt : C_num / ((d : ℝ) ^ (1 / 2 : ℝ) * δ ^ 2) < C / 100 := by
      have hd_sqrt_gt : 100 * C_num / (C * δ ^ 2) < (d : ℝ) ^ (1 / 2 : ℝ) := by
        have hlt := Real.sqrt_lt_sqrt (by positivity) hd_C
        rwa [Real.sqrt_sq (by positivity), Real.sqrt_eq_rpow] at hlt
      have hmul := (div_lt_iff₀ (by positivity : 0 < C * δ ^ 2)).mp hd_sqrt_gt
      rw [div_lt_div_iff₀ (by positivity) (by norm_num)]
      calc C_num * 100 = 100 * C_num := by ring
        _ < (d : ℝ) ^ (1 / 2 : ℝ) * (C * δ ^ 2) := hmul
        _ = C * ((d : ℝ) ^ (1 / 2 : ℝ) * δ ^ 2) := by ring
    have hpref_lt : 32 / (4096 * M'.optLam) < 3 / 32 := by
      rw [div_lt_div_iff₀ (by linarith [M'.optLam_pos]) (by norm_num)]
      linarith [hopt' ▸ hlamStar_gt]
    have hsum_lt :
        (32 / (4096 * M'.optLam)) * (16 * κ ^ 2 / δ ^ 2 +
          C_num / ((d : ℝ) ^ (1 / 2 : ℝ) * δ ^ 2)) < C := by
      have h1 : 16 * κ ^ 2 / δ ^ 2 + C_num / ((d : ℝ) ^ (1 / 2 : ℝ) * δ ^ 2) <
          (16 / 800 : ℝ) * (C / 2) + C / 100 := by
        have hκ_div : 16 * κ ^ 2 / δ ^ 2 = (16 / 800 : ℝ) * ((800 / δ ^ 2) * κ ^ 2) := by ring
        linarith [show (16 / 800 : ℝ) * ((800 / δ ^ 2) * κ ^ 2) ≤ (16 / 800 : ℝ) * (C / 2) by
          gcongr]
      have h2 : (32 / (4096 * M'.optLam)) * (16 * κ ^ 2 / δ ^ 2 +
            C_num / ((d : ℝ) ^ (1 / 2 : ℝ) * δ ^ 2)) <
          (3 / 32 : ℝ) * ((16 / 800 : ℝ) * (C / 2) + C / 100) :=
        mul_lt_mul' hpref_lt.le h1 (by positivity) (by positivity)
      linarith
    have hscale_pos : 0 < (1 / min (1 - eps) eps ^ 2) * (M'.optLam ^ 4 / lamMin ^ 2) := by
      have := M'.optLam_pos; have hmin0 : 0 < min (1 - eps) eps := lt_min (by linarith) heps0
      dsimp [lamMin]; positivity
    have hratio_eq :
        M'.optLam ^ 4 / lamMin ^ 2 = ((d : ℝ) / (d : ℝ)) ^ 2 * (M'.σ ^ 2 / σMin) ^ 4 := by
      rw [div_self hd_pos.ne', one_pow, one_mul, hopt', hσ_sq']
      dsimp [lamMin, σMin]; ring
    have hmain_lt : M'.relSuboptimality (gdGrid η k) (uniformRidgeGrid lamMin k) <
        (C / scaledDist δ M'.optLam Γ ^ 2) * ((d : ℝ) / (d : ℝ)) ^ 2 * (M'.σ ^ 2 / σMin) ^ 4 := by
      have hbound := hrisk_le.trans_lt (mul_lt_mul_of_pos_left hsum_lt hscale_pos)
      refine hbound.trans_eq ?_
      rw [hdist_eq, hratio_eq]
      ring
    exact ⟨by dsimp [σMin]; norm_num, hσMin_le, hlamMin_eq, hψ',
      by rw [hopt']; linarith, hk2, rfl, rfl, rfl, hk_cond, hopt' ▸ hnot_mem,
      hnot_nat, heig', hrank'.symm ▸ hopt'.symm ▸ hd_r_bound, hmain_lt⟩
  exact ⟨d, d, inferInstance, inferInstance, M, σMin, lamMin, δ, η, k, Γ,
    hmain_abstract M hrank heig hopt_eq hσ_sq hψ_eq⟩

end Papers.arxiv_2108_11872
