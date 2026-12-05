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

public import Papers.arxiv_2108_11872.LowDimAndLogGrid

import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.SumIntegralComparisons
import Mathlib.LinearAlgebra.Matrix.Charpoly.Basic
import Mathlib.LinearAlgebra.Matrix.Rank
import TauCeti.RingTheory.Polynomial.Roots

/-!
# Counterexample to Display `(lbcor)` in `cor:LowDimensional`

Concrete rectangular diagonal Gaussian counterexample (`n = m^{10}`, `d = r = m^9`, `q = 9/10`,
`α = 1/2`) showing that the printed lower bound `(lbcor)` in Corollary `cor:LowDimensional`
(`GradientDescentVsRidge.tex`), which omits the fractional-part factor `min (1 - κ) κ ^ 2` (and
`2 / (1 - α)`), cannot hold for any `(d, n, σ, k)`-independent constant `C > 0`.

## Main declarations

- `Papers.arxiv_2108_11872.low_dim_lbcor_counterexample`: for every `C > 0`, constructs a
  genuine rectangular diagonal Gaussian regression model and grid parameters satisfying all
  hypotheses of Corollary `cor:LowDimensional` and Theorem `thm:mainGDvsRidge_Lower` (with
  `q = 9/10 ∈ (1/(α + 1), 1)`, `r = d = n^q`, `σMin^{2/(1-q)} ≤ n`, and positive printed
  remainder factor) whose relative sub-optimality is strictly smaller than the printed `(lbcor)`
  bound.

## Source correspondence

- Low-dimensional corollary (`cor:LowDimensional`, display `(lbcor)`): Section 2.2
  (`Sections_tex/GradientDescentVsRidge.tex`, lines 262–293) and Appendix B.4
  (`Sections_app_tex/Proof_GDvsRR.tex`, lines 589–703).

## Formalization Notes

- Display `(lbcor)` in `cor:LowDimensional` omits `min (1 - κ) κ ^ 2` (and `2 / (1 - α)`), so it
  does not hold with a constant independent of `(d, n, σ, k)` (`low_dim_lbcor_counterexample`),
  and writes `σMin^{2/(1-q)}` up to `q = 1`.
-/

public section

noncomputable section

open MeasureTheory
open scoped Matrix

namespace Papers.arxiv_2108_11872

/-! ### Rectangular Diagonal Gaussian Spectrum Helpers -/

private def rectDiagDesign (n d : ℕ) (s : Fin d → ℝ) : Matrix (Fin n) (Fin d) ℝ :=
  Matrix.of fun i j => if (i : ℕ) = (j : ℕ) then Real.sqrt ((n : ℝ) * s j) else 0

private lemma list_ofFn_sort_ge_rect {r : ℕ} (s : Fin r → ℝ) (hs : Antitone s) :
    (Finset.univ.val.map s).sort (· ≥ ·) = List.ofFn s := by
  have hperm : ((Finset.univ.val.map s).sort (· ≥ ·)).Perm (List.ofFn s) := by
    rw [← Multiset.coe_eq_coe, Multiset.sort_eq]
    have hfin : (Finset.univ : Finset (Fin r)).val = (List.finRange r : Multiset (Fin r)) := rfl
    rw [hfin, Multiset.map_coe, ← List.ofFn_eq_map]
  have hsorted₁ := Multiset.pairwise_sort (Finset.univ.val.map s) (· ≥ ·)
  have hsorted₂ : List.Pairwise (· ≥ ·) (List.ofFn s) := by
    rw [List.pairwise_ofFn]; exact fun i j hij => hs hij.le
  exact hperm.eq_of_pairwise (fun _ _ _ _ h1 h2 => le_antisymm h2 h1) hsorted₁ hsorted₂

private lemma rectDiag_gaussian_sampleCov (n d : ℕ) [NeZero n] [NeZero d] (hdn : d ≤ n)
    (s : Fin d → ℝ) (hs_pos : ∀ i, 0 < s i) (σ : ℝ) (hσ : 0 < σ) :
    (gaussianLinearModel n d (rectDiagDesign n d s) σ 1 hσ one_pos).sampleCov =
      Matrix.diagonal s := by
  rw [LinearRegressionModel.sampleCov_def]
  change ((n : ℝ)⁻¹ • ((rectDiagDesign n d s)ᵀ * rectDiagDesign n d s)) = Matrix.diagonal s
  ext j₁ j₂
  simp only [Matrix.smul_apply, smul_eq_mul, Matrix.mul_apply, Matrix.transpose_apply,
    rectDiagDesign, Matrix.of_apply, Matrix.diagonal_apply]
  have hj₁ : j₁.1 < n := lt_of_lt_of_le j₁.2 hdn
  let i₀ : Fin n := ⟨j₁.1, hj₁⟩
  have hsum : ∑ i : Fin n,
      (if (i : ℕ) = (j₁ : ℕ) then Real.sqrt ((n : ℝ) * s j₁) else 0) *
        (if (i : ℕ) = (j₂ : ℕ) then Real.sqrt ((n : ℝ) * s j₂) else 0) =
      if j₁ = j₂ then (n : ℝ) * s j₁ else 0 := by
    rw [Finset.sum_eq_single i₀]
    · simp only [i₀, ite_true]
      by_cases hij : j₁ = j₂
      · subst hij; simp only [ite_true]
        exact Real.mul_self_sqrt (by positivity [hs_pos j₁])
      · have hne : (j₁ : ℕ) ≠ (j₂ : ℕ) := fun h => hij (Fin.ext h)
        rw [ite_eq_right hne, mul_zero, ite_eq_right hij]
    · intro i _ hi
      have hne : (i : ℕ) ≠ (j₁ : ℕ) := fun h => hi (Fin.ext h)
      rw [ite_eq_right hne, zero_mul]
    · intro hi; exact absurd (Finset.mem_univ i₀) hi
  rw [hsum]
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr (NeZero.pos n)
  split_ifs with hij
  · rw [← mul_assoc, inv_mul_cancel₀ hn_pos.ne', one_mul]
  · simp

private lemma rectDiag_gaussian_rank (n d : ℕ) [NeZero n] [NeZero d] (hdn : d ≤ n)
    (s : Fin d → ℝ) (hs_pos : ∀ i, 0 < s i) (σ : ℝ) (hσ : 0 < σ) :
    (gaussianLinearModel n d (rectDiagDesign n d s) σ 1 hσ one_pos).sampleCov.rank = d := by
  rw [rectDiag_gaussian_sampleCov n d hdn s hs_pos σ hσ, Matrix.rank_diagonal]
  have hcard : Fintype.card {i : Fin d // s i ≠ 0} = Fintype.card (Fin d) :=
    Fintype.card_congr ⟨fun x => x.1, fun i => ⟨i, (hs_pos i).ne'⟩, fun _ => rfl, fun _ => rfl⟩
  simpa only [Fintype.card_fin] using hcard

private lemma rectDiag_gaussian_posEigenvalues (n d : ℕ) [NeZero n] [NeZero d] (hdn : d ≤ n)
    (s : Fin d → ℝ) (hs_pos : ∀ i, 0 < s i) (hs_anti : Antitone s) (σ : ℝ) (hσ : 0 < σ) :
    let M := gaussianLinearModel n d (rectDiagDesign n d s) σ 1 hσ one_pos
    ∀ i : Fin M.sampleCov.rank,
      M.posEigenvalues i =
        s ⟨i.1, Nat.lt_of_lt_of_eq i.2 (rectDiag_gaussian_rank n d hdn s hs_pos σ hσ)⟩ := by
  intro M
  have hsort := M.isHermitian_sampleCov.sort_roots_charpoly_eq_eigenvalues₀
  have hchar : M.sampleCov.charpoly = ∏ i : Fin d, (Polynomial.X - Polynomial.C (s i)) := by
    rw [rectDiag_gaussian_sampleCov n d hdn s hs_pos σ hσ, Matrix.charpoly_diagonal]
  have hroots : M.sampleCov.charpoly.roots = Finset.univ.val.map s := by
    rw [hchar]; exact Polynomial.roots_prod_X_sub_C_map Finset.univ s
  have hre : M.sampleCov.charpoly.roots.map RCLike.re = Finset.univ.val.map s := by
    rw [hroots]; simp only [RCLike.re_to_real, Multiset.map_id']
  rw [hre, list_ofFn_sort_ge_rect s hs_anti] at hsort
  have hofFn : List.ofFn (M.isHermitian_sampleCov.eigenvalues₀ ∘
      Fin.cast (Fintype.card_fin d).symm) = List.ofFn s := by
    convert hsort.symm using 1; exact List.ext_get (by simp) (by simp)
  intro i
  exact congrFun (List.ofFn_injective hofFn) ⟨i.1, _⟩

/-! ### Elementary Decay, Log, and Telescoping Helpers -/

private lemma abs_rpow_sub_rpow_le_rect {b u v : ℝ} (hb0 : 0 < b) (hb1 : b ≤ 1)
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

private lemma neg_log_one_sub_le_two_mul_rect {x : ℝ} (hx0 : 0 ≤ x) (hx_half : x ≤ 1 / 2) :
    -Real.log (1 - x) ≤ 2 * x := by
  have h1x_pos : 0 < 1 - x := by linarith
  have h1 := Real.one_sub_inv_le_log_of_pos h1x_pos
  have h2 : (1 - x)⁻¹ - 1 = x / (1 - x) := by field_simp; ring
  have h3 : x / (1 - x) ≤ 2 * x := by rw [div_le_iff₀ h1x_pos]; nlinarith
  linarith

private lemma sum_rpow_neg_le_one_add_integral_rect {d : ℕ} (hd : 1 ≤ d) {p : ℝ} (hp : p ≤ 0) :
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

private lemma sum_inv_sqrt_le_rect (d : ℕ) :
    ∑ i : Fin d, ((i : ℕ) + 1 : ℝ) ^ (-(1 / 2 : ℝ)) ≤ 2 * (d : ℝ) ^ (1 / 2 : ℝ) := by
  rcases Nat.eq_zero_or_pos d with rfl | hd
  · simp
  · have h1 := sum_rpow_neg_le_one_add_integral_rect hd (by norm_num : -(1 / 2 : ℝ) ≤ 0)
    have hint : ∫ x in (1 : ℝ)..(d : ℝ), x ^ (-(1 / 2 : ℝ)) =
        ((d : ℝ) ^ (1 / 2 : ℝ) - 1) / (1 / 2 : ℝ) := by
      rw [integral_rpow (Or.inr ⟨by norm_num, fun hmem => by
        rw [Set.uIcc_of_le (by exact_mod_cast hd : (1 : ℝ) ≤ d)] at hmem
        linarith [hmem.1]⟩)]
      norm_num
    linarith

private lemma sum_inv_three_halves_le_rect (d : ℕ) :
    ∑ i : Fin d, (((i : ℕ) + 1 : ℝ) ^ (-(1 / 2 : ℝ))) ^ 3 ≤ 3 := by
  have hpow : ∀ i : Fin d,
      (((i : ℕ) + 1 : ℝ) ^ (-(1 / 2 : ℝ))) ^ 3 = ((i : ℕ) + 1 : ℝ) ^ (-(3 / 2 : ℝ)) := by
    intro i; rw [← Real.rpow_natCast _ 3, ← Real.rpow_mul (by positivity)]; congr 1; norm_num
  simp_rw [hpow]
  rcases Nat.eq_zero_or_pos d with rfl | hd
  · norm_num
  · have h1 := sum_rpow_neg_le_one_add_integral_rect hd (by norm_num : -(3 / 2 : ℝ) ≤ 0)
    have hint : ∫ x in (1 : ℝ)..(d : ℝ), x ^ (-(3 / 2 : ℝ)) =
        ((d : ℝ) ^ (-(1 / 2 : ℝ)) - 1) / (-(1 / 2 : ℝ)) := by
      rw [integral_rpow (Or.inr ⟨by norm_num, fun hmem => by
        rw [Set.uIcc_of_le (by exact_mod_cast hd : (1 : ℝ) ≤ d)] at hmem
        linarith [hmem.1]⟩)]
      norm_num
    have hnn : 0 ≤ (d : ℝ) ^ (-(1 / 2 : ℝ)) := by positivity
    linarith

/-! ### Low-Dimensional GD Excess Risk Upper Bound and Ridge Lower Bound -/

private lemma low_dim_gd_ub {n d k ℓ m : ℕ} [NeZero n] [NeZero d]
    {Ω : Type*} [MeasurableSpace Ω] (M : LinearRegressionModel n d Ω)
    {η κ C_num : ℝ}
    (hm : 100 ≤ m) (hk_eq : k = 1000 * m) (hd_eq : d = m ^ 9) (hℓ_lt_k : ℓ < k)
    (hη_pos : 0 < η) (hη_le : η ≤ 1 / 71) (hkη : (k : ℝ) * η ≤ 14 * m)
    (hκ0 : 0 < κ) (hκ1 : κ < 1)
    (hopt_gt : 1 / (4 * (m : ℝ)) < M.optLam) (hopt_lt : M.optLam < 1 / (3 * (m : ℝ)))
    (hinv_eq : (η * M.optLam)⁻¹ = (ℓ : ℝ) + κ)
    (hrank : M.sampleCov.rank = d)
    (heig : ∀ i : Fin M.sampleCov.rank, M.posEigenvalues i = ((i : ℕ) + 1 : ℝ) ^ (-(1 / 2 : ℝ)))
    (hψ : M.ψ = 1) (hC_num : C_num = 4 * 112 ^ 2 + 43) :
    M.excessRisk (M.spectralShrinker (gdShrinker η ℓ)) ≤
      11 * η ^ 2 * κ ^ 2 / ((m : ℝ) * (d : ℝ) ^ (1 / 2 : ℝ)) + C_num * (m : ℝ) ^ 3 / (d : ℝ) := by
  have hm_pos : (0 : ℝ) < m := by positivity
  have hd_pos : (0 : ℝ) < d := Nat.cast_pos.mpr (NeZero.pos d)
  have hlam0 : 0 < M.optLam := M.optLam_pos
  have h2η : 2 * η ≤ 1 := by linarith
  rw [excessRisk_gdShrinker, hψ, one_mul]
  have hterm_le : ∀ i : Fin M.sampleCov.rank,
      (M.optLam⁻¹ + (M.posEigenvalues i)⁻¹) *
          ((1 - η * M.posEigenvalues i) ^ ℓ - M.optLam / (M.optLam + M.posEigenvalues i)) ^ 2 ≤
        16 * η ^ 2 * κ ^ 2 * ((i : ℕ) + 1 : ℝ) ^ (-(1 / 2 : ℝ)) +
          4 * 112 ^ 2 * (m : ℝ) ^ 4 * (((i : ℕ) + 1 : ℝ) ^ (-(1 / 2 : ℝ))) ^ 3 +
          if M.optLam < ((i : ℕ) + 1 : ℝ) ^ (-(1 / 2 : ℝ)) then 8 * (m : ℝ) else 0 := by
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
      have hinv_le_k : (η * M.optLam)⁻¹ ≤ (k : ℝ) := by
        have hℓ1 : (ℓ : ℝ) + 1 ≤ (k : ℝ) := by exact_mod_cast hℓ_lt_k
        rw [hinv_eq]; linarith
      have hopt_inv : M.optLam⁻¹ ≤ 4 * (m : ℝ) := by
        rw [inv_eq_one_div, div_le_iff₀' hlam0]
        calc (1 : ℝ) = (1 / (4 * (m : ℝ))) * (4 * (m : ℝ)) := by field_simp
          _ ≤ M.optLam * (4 * (m : ℝ)) := by gcongr
      have hsub_bound : (si / M.optLam) * (1 + (2 * η * M.optLam)⁻¹) ≤
          4 * (m : ℝ) * (k : ℝ) * si := by
        have hk_ge2 : (2 : ℝ) ≤ (k : ℝ) := by exact_mod_cast (by omega : 2 ≤ k)
        have h1 : 1 + (2 * η * M.optLam)⁻¹ ≤ (k : ℝ) := by
          have : (2 * η * M.optLam)⁻¹ = (η * M.optLam)⁻¹ / 2 := by ring
          linarith
        calc (si / M.optLam) * (1 + (2 * η * M.optLam)⁻¹)
            ≤ (4 * (m : ℝ) * si) * (k : ℝ) := by
              rw [div_eq_mul_inv, mul_comm si M.optLam⁻¹]
              exact mul_le_mul (mul_le_mul_of_nonneg_right hopt_inv hsi_pos.le) h1
                (by positivity) (by positivity)
          _ = 4 * (m : ℝ) * (k : ℝ) * si := by ring
      have hdiff_t : |(ℓ : ℝ) - optIterCount M.optLam η si| ≤ κ + 4 * (m : ℝ) * (k : ℝ) * si := by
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
          (κ + 4 * (m : ℝ) * (k : ℝ) * si) * (2 * η * si) := by
        rw [← hmatch]
        exact (abs_rpow_sub_rpow_le_rect h1msi_pos h1msi_le1 (Nat.cast_nonneg ℓ) ht_nn).trans
          (mul_le_mul hdiff_t
            (mul_assoc 2 η si ▸ neg_log_one_sub_le_two_mul_rect hηsi_nn hηsi_le)
            (neg_nonneg.mpr (Real.log_nonpos h1msi_pos.le h1msi_le1)) (by positivity))
      have hprod_le : (κ + 4 * (m : ℝ) * (k : ℝ) * si) * (2 * η * si) ≤
          2 * η * κ * si + 112 * (m : ℝ) ^ 2 * si ^ 2 := by
        calc (κ + 4 * (m : ℝ) * (k : ℝ) * si) * (2 * η * si)
            = 2 * η * κ * si + 8 * (m : ℝ) * ((k : ℝ) * η) * si ^ 2 := by ring
          _ ≤ 2 * η * κ * si + 8 * (m : ℝ) * (14 * (m : ℝ)) * si ^ 2 := by gcongr
          _ = 2 * η * κ * si + 112 * (m : ℝ) ^ 2 * si ^ 2 := by ring
      have hsq_le : ((1 - η * si) ^ (ℓ : ℝ) - M.optLam / (M.optLam + si)) ^ 2 ≤
          2 * (2 * η * κ * si) ^ 2 + 2 * (112 * (m : ℝ) ^ 2 * si ^ 2) ^ 2 := by
        have h1 : ((1 - η * si) ^ (ℓ : ℝ) - M.optLam / (M.optLam + si)) ^ 2 ≤
            (2 * η * κ * si + 112 * (m : ℝ) ^ 2 * si ^ 2) ^ 2 := by
          rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) (hpow_diff.trans hprod_le) 2
        linarith [sq_nonneg (2 * η * κ * si - 112 * (m : ℝ) ^ 2 * si ^ 2)]
      have hinv_sum : M.optLam⁻¹ + si⁻¹ ≤ 2 * si⁻¹ := by
        have := inv_anti₀ hsi_pos hsi_le_opt; linarith
      have hfinal : (M.optLam⁻¹ + si⁻¹) *
            ((1 - η * si) ^ (ℓ : ℝ) - M.optLam / (M.optLam + si)) ^ 2 ≤
          16 * η ^ 2 * κ ^ 2 * si + 4 * 112 ^ 2 * (m : ℝ) ^ 4 * si ^ 3 := by
        calc _ ≤ (2 * si⁻¹) *
              (2 * (2 * η * κ * si) ^ 2 + 2 * (112 * (m : ℝ) ^ 2 * si ^ 2) ^ 2) :=
              mul_le_mul hinv_sum hsq_le (sq_nonneg _) (by positivity)
          _ = 16 * η ^ 2 * κ ^ 2 * si + 4 * 112 ^ 2 * (m : ℝ) ^ 4 * si ^ 3 := by
              field_simp; ring
      exact hfinal
    · rw [ite_eq_left_iff.mpr (fun h => absurd hopt_lt_si h)]
      have hinv_sum : M.optLam⁻¹ + si⁻¹ ≤ 8 * (m : ℝ) := by
        have h1 : M.optLam⁻¹ ≤ 4 * (m : ℝ) := by
          rw [inv_eq_one_div, div_le_iff₀' hlam0]
          calc (1 : ℝ) = (1 / (4 * (m : ℝ))) * (4 * (m : ℝ)) := by field_simp
            _ ≤ M.optLam * (4 * (m : ℝ)) := by gcongr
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
      have h8m : (M.optLam⁻¹ + si⁻¹) *
          ((1 - η * si) ^ ℓ - M.optLam / (M.optLam + si)) ^ 2 ≤ 8 * (m : ℝ) := by
        calc _ ≤ (8 * (m : ℝ)) * 1 := mul_le_mul hinv_sum hsq_le1 (sq_nonneg _) (by positivity)
          _ = 8 * (m : ℝ) := mul_one _
      linarith [h8m, show 0 ≤ 16 * η ^ 2 * κ ^ 2 * si +
        4 * 112 ^ 2 * (m : ℝ) ^ 4 * si ^ 3 by positivity]
  have h16m2_le_d : 16 * m ^ 2 ≤ d := by
    rw [hd_eq]
    have hm16 : 16 ≤ m ^ 2 := by nlinarith
    have hm100 : 16 * m ^ 2 ≤ m ^ 4 := by
      calc 16 * m ^ 2 ≤ m ^ 2 * m ^ 2 := Nat.mul_le_mul_right _ hm16
        _ = m ^ 4 := by ring
    have hm49 : m ^ 4 ≤ m ^ 9 := Nat.pow_le_pow_right (by omega) (by omega)
    exact hm100.trans hm49
  have hsum_big_le :
      (∑ i : Fin M.sampleCov.rank, if M.optLam < ((i : ℕ) + 1 : ℝ) ^ (-(1 / 2 : ℝ))
          then (8 * (m : ℝ)) else 0) ≤ 128 * (m : ℝ) ^ 3 := by
    have hterm_m2 : ∀ i : Fin M.sampleCov.rank,
        (if M.optLam < ((i : ℕ) + 1 : ℝ) ^ (-(1 / 2 : ℝ)) then (8 * (m : ℝ)) else 0) ≤
          if (i : ℕ) < 16 * m ^ 2 then (8 * (m : ℝ)) else 0 := by
      intro i; split_ifs with hgt hlt
      · exact le_rfl
      · exfalso
        have him2 : (16 * (m : ℝ) ^ 2 : ℝ) ≤ (i : ℕ) + 1 := by
          exact_mod_cast (by omega : 16 * m ^ 2 ≤ (i : ℕ) + 1)
        have hle_m : ((i : ℕ) + 1 : ℝ) ^ (-(1 / 2 : ℝ)) ≤ 1 / (4 * (m : ℝ)) := by
          have h1 := Real.rpow_le_rpow_of_nonpos (by positivity : (0 : ℝ) < 16 * (m : ℝ) ^ 2)
            him2 (by norm_num : -(1 / 2 : ℝ) ≤ 0)
          have h_eq : (16 * (m : ℝ) ^ 2) ^ (-(1 / 2 : ℝ)) = 1 / (4 * (m : ℝ)) := by
            rw [show (16 * (m : ℝ) ^ 2 : ℝ) = (4 * (m : ℝ)) ^ (2 : ℕ) by ring,
              ← Real.rpow_natCast (4 * (m : ℝ)) 2, ← Real.rpow_mul (by positivity),
              show ((2 : ℕ) : ℝ) * -(1 / 2 : ℝ) = -1 by norm_num, Real.rpow_neg_one, one_div]
          linarith
        linarith
      · positivity
      · exact le_rfl
    calc _ ≤ ∑ i : Fin M.sampleCov.rank, (if (i : ℕ) < 16 * m ^ 2 then (8 * (m : ℝ)) else 0) :=
          Finset.sum_le_sum fun i _ => hterm_m2 i
      _ = ∑ i ∈ Finset.range M.sampleCov.rank, (if i < 16 * m ^ 2 then (8 * (m : ℝ)) else 0) :=
          Fin.sum_univ_eq_sum_range (fun i : ℕ => if i < 16 * m ^ 2 then (8 * (m : ℝ)) else 0) _
      _ = ∑ i ∈ Finset.range (16 * m ^ 2), (if i < 16 * m ^ 2 then (8 * (m : ℝ)) else 0) := by
          rw [hrank]
          exact (Finset.sum_subset (Finset.range_mono h16m2_le_d)
            fun i _ hi => ite_eq_right (by simpa [Finset.mem_range] using hi)).symm
      _ = ∑ _i ∈ Finset.range (16 * m ^ 2), (8 * (m : ℝ)) :=
          Finset.sum_congr rfl fun i hi => ite_eq_left (Finset.mem_range.mp hi)
      _ = (16 * m ^ 2 : ℕ) * (8 * (m : ℝ)) := by simp [Finset.sum_const, nsmul_eq_mul]
      _ = 128 * (m : ℝ) ^ 3 := by push_cast; ring
  have hsum1 : ∑ i : Fin M.sampleCov.rank, ((i : ℕ) + 1 : ℝ) ^ (-(1 / 2 : ℝ)) ≤
      2 * (d : ℝ) ^ (1 / 2 : ℝ) := by
    rw [Fin.sum_univ_eq_sum_range (fun i : ℕ => ((i : ℝ) + 1) ^ (-(1 / 2 : ℝ))), hrank,
      ← Fin.sum_univ_eq_sum_range (fun i : ℕ => ((i : ℝ) + 1) ^ (-(1 / 2 : ℝ)))]
    exact sum_inv_sqrt_le_rect d
  have hsum3 : ∑ i : Fin M.sampleCov.rank, (((i : ℕ) + 1 : ℝ) ^ (-(1 / 2 : ℝ))) ^ 3 ≤ 3 := by
    rw [Fin.sum_univ_eq_sum_range (fun i : ℕ => (((i : ℝ) + 1) ^ (-(1 / 2 : ℝ))) ^ 3), hrank,
      ← Fin.sum_univ_eq_sum_range (fun i : ℕ => (((i : ℝ) + 1) ^ (-(1 / 2 : ℝ))) ^ 3)]
    exact sum_inv_three_halves_le_rect d
  have hsum_all : ∑ i : Fin M.sampleCov.rank,
      (M.optLam⁻¹ + (M.posEigenvalues i)⁻¹) *
        ((1 - η * M.posEigenvalues i) ^ ℓ - M.optLam / (M.optLam + M.posEigenvalues i)) ^ 2 ≤
      16 * η ^ 2 * κ ^ 2 * (2 * (d : ℝ) ^ (1 / 2 : ℝ)) + 4 * 112 ^ 2 * (m : ℝ) ^ 4 * 3 +
        128 * (m : ℝ) ^ 3 := by
    calc _ ≤ ∑ i : Fin M.sampleCov.rank,
          (16 * η ^ 2 * κ ^ 2 * ((i : ℕ) + 1 : ℝ) ^ (-(1 / 2 : ℝ)) +
            4 * 112 ^ 2 * (m : ℝ) ^ 4 * (((i : ℕ) + 1 : ℝ) ^ (-(1 / 2 : ℝ))) ^ 3 +
            if M.optLam < ((i : ℕ) + 1 : ℝ) ^ (-(1 / 2 : ℝ)) then 8 * (m : ℝ) else 0) :=
          Finset.sum_le_sum fun i _ => hterm_le i
      _ = 16 * η ^ 2 * κ ^ 2 * ∑ i : Fin M.sampleCov.rank, ((i : ℕ) + 1 : ℝ) ^ (-(1 / 2 : ℝ)) +
          4 * 112 ^ 2 * (m : ℝ) ^ 4 * ∑ i : Fin M.sampleCov.rank,
            (((i : ℕ) + 1 : ℝ) ^ (-(1 / 2 : ℝ))) ^ 3 +
          ∑ i : Fin M.sampleCov.rank,
            if M.optLam < ((i : ℕ) + 1 : ℝ) ^ (-(1 / 2 : ℝ)) then 8 * (m : ℝ) else 0 := by
          simp_rw [Finset.sum_add_distrib, ← Finset.mul_sum]
      _ ≤ _ := by gcongr
  have hpre : M.optLam / d ≤ 1 / (3 * (m : ℝ) * (d : ℝ)) := by
    refine (div_le_div_of_nonneg_right hopt_lt.le hd_pos.le).trans_eq ?_
    rw [div_div]
  have hsum_nn : 0 ≤ ∑ i : Fin M.sampleCov.rank,
      (M.optLam⁻¹ + (M.posEigenvalues i)⁻¹) *
        ((1 - η * M.posEigenvalues i) ^ ℓ - M.optLam / (M.optLam + M.posEigenvalues i)) ^ 2 :=
    Finset.sum_nonneg fun i _ => by have hsi := M.posEigenvalues_pos i; positivity
  have h1 := mul_le_mul hpre hsum_all hsum_nn (by positivity)
  have hrpow_id : (d : ℝ) ^ (1 / 2 : ℝ) / (d : ℝ) = ((d : ℝ) ^ (1 / 2 : ℝ))⁻¹ := by
    rw [← Real.rpow_neg hd_pos.le, div_eq_mul_inv, ← Real.rpow_neg_one, ← Real.rpow_add hd_pos]
    congr 1; norm_num
  have h1_rhs : (1 / (3 * (m : ℝ) * (d : ℝ))) *
      (16 * η ^ 2 * κ ^ 2 * (2 * (d : ℝ) ^ (1 / 2 : ℝ)) + 4 * 112 ^ 2 * (m : ℝ) ^ 4 * 3 +
        128 * (m : ℝ) ^ 3) ≤
      11 * η ^ 2 * κ ^ 2 / ((m : ℝ) * (d : ℝ) ^ (1 / 2 : ℝ)) + C_num * (m : ℝ) ^ 3 / (d : ℝ) := by
    have hm1 : (1 : ℝ) ≤ m := by exact_mod_cast (by omega : 1 ≤ m)
    have hid : (1 / (3 * (m : ℝ) * (d : ℝ))) *
          (16 * η ^ 2 * κ ^ 2 * (2 * (d : ℝ) ^ (1 / 2 : ℝ))) =
        (32 / 3 : ℝ) * η ^ 2 * κ ^ 2 * ((d : ℝ) ^ (1 / 2 : ℝ) / (d : ℝ)) / (m : ℝ) := by ring
    rw [mul_add, mul_add, hid, hrpow_id]
    have ht1 : (32 / 3 : ℝ) * η ^ 2 * κ ^ 2 * ((d : ℝ) ^ (1 / 2 : ℝ))⁻¹ / (m : ℝ) ≤
        11 * η ^ 2 * κ ^ 2 / ((m : ℝ) * (d : ℝ) ^ (1 / 2 : ℝ)) := by
      rw [show (32 / 3 : ℝ) * η ^ 2 * κ ^ 2 * ((d : ℝ) ^ (1 / 2 : ℝ))⁻¹ / (m : ℝ) =
        (32 / 3 : ℝ) * (η ^ 2 * κ ^ 2 / ((m : ℝ) * (d : ℝ) ^ (1 / 2 : ℝ))) by ring,
        show 11 * η ^ 2 * κ ^ 2 / ((m : ℝ) * (d : ℝ) ^ (1 / 2 : ℝ)) =
        11 * (η ^ 2 * κ ^ 2 / ((m : ℝ) * (d : ℝ) ^ (1 / 2 : ℝ))) by ring]
      gcongr; norm_num
    have ht2 : (1 / (3 * (m : ℝ) * (d : ℝ))) * (4 * 112 ^ 2 * (m : ℝ) ^ 4 * 3) +
        (1 / (3 * (m : ℝ) * (d : ℝ))) * (128 * (m : ℝ) ^ 3) ≤ C_num * (m : ℝ) ^ 3 / (d : ℝ) := by
      have hm_ne : (m : ℝ) ≠ 0 := hm_pos.ne'
      have h_eq : (1 / (3 * (m : ℝ) * (d : ℝ))) * (4 * 112 ^ 2 * (m : ℝ) ^ 4 * 3) =
          4 * 112 ^ 2 * (m : ℝ) ^ 3 / (d : ℝ) := by field_simp
      have h_m2 : 128 * (m : ℝ) ^ 2 / (3 * (d : ℝ)) ≤ 43 * (m : ℝ) ^ 3 / (d : ℝ) := by
        rw [div_le_div_iff₀ (by positivity) hd_pos]
        have h128 : 128 * (m : ℝ) ^ 2 ≤ 129 * (m : ℝ) ^ 3 := by
          calc 128 * (m : ℝ) ^ 2 ≤ 129 * (m : ℝ) ^ 2 := by nlinarith [sq_nonneg (m : ℝ)]
            _ = 129 * (m : ℝ) ^ 2 * 1 := (mul_one _).symm
            _ ≤ 129 * (m : ℝ) ^ 2 * (m : ℝ) := by gcongr
            _ = 129 * (m : ℝ) ^ 3 := by ring
        calc 128 * (m : ℝ) ^ 2 * (d : ℝ)
            ≤ 129 * (m : ℝ) ^ 3 * (d : ℝ) := mul_le_mul_of_nonneg_right h128 hd_pos.le
          _ = 43 * (m : ℝ) ^ 3 * (3 * (d : ℝ)) := by ring
      have h_eq2 : (1 / (3 * (m : ℝ) * (d : ℝ))) * (128 * (m : ℝ) ^ 3) =
          128 * (m : ℝ) ^ 2 / (3 * (d : ℝ)) := by field_simp
      rw [h_eq, h_eq2, hC_num]
      linarith [show (4 * 112 ^ 2 + 43) * (m : ℝ) ^ 3 / (d : ℝ) =
        4 * 112 ^ 2 * (m : ℝ) ^ 3 / (d : ℝ) + 43 * (m : ℝ) ^ 3 / (d : ℝ) by ring]
    linarith
  exact h1.trans h1_rhs

private lemma low_dim_ridge_lb {n d k j m : ℕ} [NeZero n] [NeZero d]
    {Ω : Type*} [MeasurableSpace Ω] (M : LinearRegressionModel n d Ω)
    {lamMin δ : ℝ}
    (hm : 100 ≤ m) (hk : 2 ≤ k) (hd_eq : d = m ^ 9)
    (hlamMin0 : 0 ≤ lamMin) (hlamMin_le : lamMin ≤ M.optLam)
    (hopt_gt : 1 / (4 * (m : ℝ)) < M.optLam)
    (hopt_le : M.optLam ≤ 1) (hδ_def : δ = (1 - lamMin) / (k - 1 : ℝ)) (hδ_pos : 0 < δ)
    (hδ_le : δ ≤ M.optLam) (hj : j ≤ k - 2)
    (hopt_grid : M.optLam = lamMin + ((j : ℝ) + 1 / 2) * δ) (hrank : M.sampleCov.rank = d)
    (heig : ∀ i : Fin M.sampleCov.rank, M.posEigenvalues i = ((i : ℕ) + 1 : ℝ) ^ (-(1 / 2 : ℝ)))
    (hψ : M.ψ = 1) :
    (δ ^ 2 / (128 * M.optLam ^ 3)) * ((d : ℝ) ^ (1 / 2 : ℝ))⁻¹ ≤
      M.classExcessRisk (uniformRidgeGrid lamMin k) := by
  have hd_pos : (0 : ℝ) < d := Nat.cast_pos.mpr (NeZero.pos d)
  have hlam0 : 0 < M.optLam := M.optLam_pos
  have hrb := (ridge_fine_discretization_bounds M hk hδ_def hlamMin0 hlamMin_le hopt_le hδ_pos
    hδ_le hj (by norm_num) (by norm_num) hopt_grid hψ).1
  rw [show min (1 - (1 / 2 : ℝ)) (1 / 2) = 1 / 2 by norm_num] at hrb
  have h16m2_le_d : 16 * m ^ 2 ≤ d := by
    rw [hd_eq]
    have hm16 : 16 ≤ m ^ 2 := by nlinarith
    have hm100 : 16 * m ^ 2 ≤ m ^ 4 := by
      calc 16 * m ^ 2 ≤ m ^ 2 * m ^ 2 := Nat.mul_le_mul_right _ hm16
        _ = m ^ 4 := by ring
    exact hm100.trans (Nat.pow_le_pow_right (by omega) (by omega))
  have hsqrt_tele : (d : ℝ) ^ (1 / 2 : ℝ) ≤
      ∑ i ∈ Finset.Ico (16 * m ^ 2) d, ((i : ℝ) + 1) ^ (-(1 / 2 : ℝ)) := by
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
    have htele : ∀ r : ℕ, 16 * m ^ 2 ≤ r →
        ∑ i ∈ Finset.Ico (16 * m ^ 2) r,
            (Real.sqrt ((i : ℝ) + 2) - Real.sqrt ((i : ℝ) + 1)) =
          Real.sqrt ((r : ℝ) + 1) - Real.sqrt ((16 * m ^ 2 : ℕ) + 1) := by
      intro r hr
      induction r, hr using Nat.le_induction with
      | base => simp
      | succ r hr ih =>
        rw [Finset.sum_Ico_succ_top hr, ih, Nat.cast_add, Nat.cast_one]; ring
    have hsum_tele : ∑ i ∈ Finset.Ico (16 * m ^ 2) d,
        2 * (Real.sqrt ((i : ℝ) + 2) - Real.sqrt ((i : ℝ) + 1)) =
        2 * (Real.sqrt ((d : ℝ) + 1) - Real.sqrt ((16 * m ^ 2 : ℕ) + 1)) := by
      rw [← Finset.mul_sum, htele d h16m2_le_d]
    have hlow_sqrt : Real.sqrt ((16 * m ^ 2 : ℕ) + 1) ≤ 5 * (m : ℝ) := by
      refine Real.sqrt_le_iff.mpr ⟨by positivity, ?_⟩
      push_cast; nlinarith [show (1 : ℝ) ≤ m by exact_mod_cast (by omega : 1 ≤ m)]
    have hd_ge_10m : 10 * (m : ℝ) ≤ Real.sqrt (d : ℝ) := by
      refine Real.le_sqrt_of_sq_le ?_
      rw [hd_eq]; push_cast
      have hm100_r : (100 : ℝ) ≤ m := by exact_mod_cast hm
      have hsq : (10 * (m : ℝ)) ^ 2 = 100 * (m : ℝ) ^ 2 := by ring
      have hm3 : (100 : ℝ) * (m : ℝ) ^ 2 ≤ (m : ℝ) ^ 3 := by nlinarith
      have hm9 : (m : ℝ) ^ 3 ≤ (m : ℝ) ^ 9 := pow_le_pow_right₀ (by linarith) (by omega)
      linarith
    have hd_succ : Real.sqrt (d : ℝ) ≤ Real.sqrt ((d : ℝ) + 1) := Real.sqrt_le_sqrt (by linarith)
    calc (d : ℝ) ^ (1 / 2 : ℝ) = Real.sqrt (d : ℝ) := (Real.sqrt_eq_rpow (d : ℝ)).symm
      _ ≤ 2 * (Real.sqrt ((d : ℝ) + 1) - Real.sqrt ((16 * m ^ 2 : ℕ) + 1)) := by linarith
      _ = ∑ i ∈ Finset.Ico (16 * m ^ 2) d,
            2 * (Real.sqrt ((i : ℝ) + 2) - Real.sqrt ((i : ℝ) + 1)) := hsum_tele.symm
      _ ≤ ∑ i ∈ Finset.Ico (16 * m ^ 2) d, ((i : ℝ) + 1) ^ (-(1 / 2 : ℝ)) :=
            Finset.sum_le_sum fun i _ => hpt i
  have hint_lb : (δ ^ 2 / M.optLam ^ 4) * ((d : ℝ) ^ (1 / 2 : ℝ))⁻¹ ≤
      ∫ s, ridgeErrorFun M.optLam δ s ∂(M.spectralMeasure : Measure ℝ) := by
    rw [M.integral_spectralMeasure_of_zero_eq_zero (ridgeErrorFun_zero hlam0.le δ)]
    have hsum_ge : (δ ^ 2 / M.optLam ^ 4) * (d : ℝ) ^ (1 / 2 : ℝ) ≤
        ∑ i : Fin M.sampleCov.rank, ridgeErrorFun M.optLam δ (M.posEigenvalues i) := by
      have hterm : ∀ i : Fin M.sampleCov.rank,
          (if 16 * m ^ 2 ≤ (i : ℕ) then
              (δ ^ 2 / M.optLam ^ 4) * (((i : ℕ) + 1 : ℝ) ^ (-(1 / 2 : ℝ)))
            else 0) ≤ ridgeErrorFun M.optLam δ (M.posEigenvalues i) := by
        intro i; split_ifs with h16
        · rw [heig i, ridgeErrorFun_apply]
          have hsi_le : ((i : ℕ) + 1 : ℝ) ^ (-(1 / 2 : ℝ)) ≤ 1 / (4 * (m : ℝ)) := by
            have him : 16 * (m : ℝ) ^ 2 ≤ (i : ℕ) + 1 := by
              exact_mod_cast (by omega : 16 * m ^ 2 ≤ (i : ℕ) + 1)
            have h1 := Real.rpow_le_rpow_of_nonpos (by positivity : (0 : ℝ) < 16 * (m : ℝ) ^ 2)
              him (by norm_num : -(1 / 2 : ℝ) ≤ 0)
            have heq : (16 * (m : ℝ) ^ 2) ^ (-(1 / 2 : ℝ)) = 1 / (4 * (m : ℝ)) := by
              rw [show (16 * (m : ℝ) ^ 2 : ℝ) = (4 * (m : ℝ)) ^ (2 : ℕ) by ring,
                ← Real.rpow_natCast (4 * (m : ℝ)) 2, ← Real.rpow_mul (by positivity),
                show ((2 : ℕ) : ℝ) * -(1 / 2 : ℝ) = -1 by norm_num, Real.rpow_neg_one, one_div]
            linarith
          rw [ite_eq_right (by linarith : ¬ M.optLam < ((i : ℕ) + 1 : ℝ) ^ (-(1 / 2 : ℝ)))]
          exact le_of_eq (by ring)
        · rw [ridgeErrorFun_apply]; have hsi0 := M.posEigenvalues_pos i; split_ifs <;> positivity
      have hsub_sum :
          (∑ i ∈ Finset.Ico (16 * m ^ 2) d,
              (δ ^ 2 / M.optLam ^ 4) * ((i : ℝ) + 1) ^ (-(1 / 2 : ℝ))) =
            ∑ i : Fin M.sampleCov.rank,
              if 16 * m ^ 2 ≤ (i : ℕ) then
                (δ ^ 2 / M.optLam ^ 4) * (((i : ℕ) + 1 : ℝ) ^ (-(1 / 2 : ℝ)))
              else 0 := by
        have hcongr : (∑ i : Fin M.sampleCov.rank,
            if 16 * m ^ 2 ≤ (i : ℕ) then
              (δ ^ 2 / M.optLam ^ 4) * (((i : ℕ) + 1 : ℝ) ^ (-(1 / 2 : ℝ)))
            else 0) =
            ∑ i : Fin d,
              if 16 * m ^ 2 ≤ (i : ℕ) then
                (δ ^ 2 / M.optLam ^ 4) * (((i : ℕ) + 1 : ℝ) ^ (-(1 / 2 : ℝ)))
              else 0 :=
          Finset.sum_equiv (Fin.castOrderIso hrank).toEquiv (fun _ => by simp) (fun _ _ => rfl)
        rw [hcongr, Fin.sum_univ_eq_sum_range (fun i : ℕ =>
          if 16 * m ^ 2 ≤ i then (δ ^ 2 / M.optLam ^ 4) * ((i : ℝ) + 1) ^ (-(1 / 2 : ℝ)) else 0),
          ← Finset.sum_filter,
          show (Finset.range d).filter (fun i => 16 * m ^ 2 ≤ i) = Finset.Ico (16 * m ^ 2) d by
            ext i; simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_Ico]; omega]
      calc (δ ^ 2 / M.optLam ^ 4) * (d : ℝ) ^ (1 / 2 : ℝ)
          ≤ (δ ^ 2 / M.optLam ^ 4) *
              ∑ i ∈ Finset.Ico (16 * m ^ 2) d, ((i : ℝ) + 1) ^ (-(1 / 2 : ℝ)) :=
            mul_le_mul_of_nonneg_left hsqrt_tele (by positivity)
        _ = ∑ i ∈ Finset.Ico (16 * m ^ 2) d,
              (δ ^ 2 / M.optLam ^ 4) * ((i : ℝ) + 1) ^ (-(1 / 2 : ℝ)) := Finset.mul_sum _ _ _
        _ = _ := hsub_sum
        _ ≤ ∑ i : Fin M.sampleCov.rank, ridgeErrorFun M.optLam δ (M.posEigenvalues i) :=
            Finset.sum_le_sum fun i _ => hterm i
    have hrpow_id : (d : ℝ)⁻¹ * (d : ℝ) ^ (1 / 2 : ℝ) = ((d : ℝ) ^ (1 / 2 : ℝ))⁻¹ := by
      rw [← Real.rpow_neg hd_pos.le, ← Real.rpow_neg_one, ← Real.rpow_add hd_pos]
      congr 1; norm_num
    calc (δ ^ 2 / M.optLam ^ 4) * ((d : ℝ) ^ (1 / 2 : ℝ))⁻¹
        = (d : ℝ)⁻¹ * ((δ ^ 2 / M.optLam ^ 4) * (d : ℝ) ^ (1 / 2 : ℝ)) := by rw [← hrpow_id]; ring
      _ ≤ (d : ℝ)⁻¹ * ∑ i : Fin M.sampleCov.rank,
            ridgeErrorFun M.optLam δ (M.posEigenvalues i) :=
          mul_le_mul_of_nonneg_left hsum_ge (by positivity)
  have hmul := mul_le_mul_of_nonneg_left hint_lb
    (by positivity : 0 ≤ (1 / 32 : ℝ) * (1 / 2 : ℝ) ^ 2 * M.optLam)
  refine le_trans ?_ (hmul.trans hrb)
  have hlam_ne : M.optLam ≠ 0 := hlam0.ne'
  have hid : M.optLam / M.optLam ^ 4 = (M.optLam ^ 3)⁻¹ := by
    calc M.optLam / M.optLam ^ 4 = (M.optLam ^ 3)⁻¹ * (M.optLam / M.optLam) := by ring
      _ = (M.optLam ^ 3)⁻¹ := by rw [div_self hlam_ne, mul_one]
  exact le_of_eq (by
    calc (δ ^ 2 / (128 * M.optLam ^ 3)) * ((d : ℝ) ^ (1 / 2 : ℝ))⁻¹
        = (δ ^ 2 / 128) * (M.optLam ^ 3)⁻¹ * ((d : ℝ) ^ (1 / 2 : ℝ))⁻¹ := by ring
      _ = (δ ^ 2 / 128) * (M.optLam / M.optLam ^ 4) * ((d : ℝ) ^ (1 / 2 : ℝ))⁻¹ := by rw [hid]
      _ = (1 / 32 : ℝ) * (1 / 2 : ℝ) ^ 2 * M.optLam *
            ((δ ^ 2 / M.optLam ^ 4) * ((d : ℝ) ^ (1 / 2 : ℝ))⁻¹) := by ring)

/-! ### Main Counterexample to Printed `(lbcor)` in `cor:LowDimensional` -/

private lemma low_dim_lam_pair {κ : ℝ} {m : ℕ}
    (hκ0 : 0 < κ) (hκ1 : κ < 1) (hm100 : 100 ≤ m) :
    ∃ (lamMin lamStar : ℝ),
      0 < lamMin ∧ lamMin < lamStar / 2 ∧
      1 / (14 * (m : ℝ)) ≤ lamMin ∧ lamMin ≤ 1 / (9 * (m : ℝ)) ∧
      0 < lamStar ∧ lamStar ≤ 1 ∧
      1 / (4 * (m : ℝ)) < lamStar ∧ lamStar < 1 / (3 * (m : ℝ)) ∧
      lamMin = (((300 * m : ℕ) : ℝ) + κ) / ((1000 * m : ℕ) : ℝ) * lamStar ∧
      lamStar - lamMin =
        (((200 : ℕ) : ℝ) + (1 / 2 : ℝ)) / (((1000 * m : ℕ) : ℝ) - 1) * (1 - lamMin) := by
  have hm_pos : (0 : ℝ) < m := by positivity
  have hm100_r : (100 : ℝ) ≤ m := by exact_mod_cast hm100
  let k : ℕ := 1000 * m
  let ℓ : ℕ := 300 * m
  have hk_m : (k : ℝ) = 1000 * (m : ℝ) := by push_cast [k]; ring
  have hℓ_m : (ℓ : ℝ) = 300 * (m : ℝ) := by push_cast [ℓ]; ring
  have hk_ge100k : (100000 : ℝ) ≤ k := by exact_mod_cast (by omega : 100000 ≤ k)
  have hk1_pos : (0 : ℝ) < (k : ℝ) - 1 := by linarith only [hk_ge100k]
  let t : ℝ := (((200 : ℕ) : ℝ) + (1 / 2 : ℝ)) / ((k : ℝ) - 1)
  have ht_eq : t = 401 / (2 * ((k : ℝ) - 1)) := by
    dsimp [t]
    have hk1_ne : (k : ℝ) - 1 ≠ 0 := hk1_pos.ne'
    field_simp; ring
  have ht_pos : 0 < t := by rw [ht_eq]; positivity
  have ht_lt : t < 1 / 400 := by
    rw [ht_eq, div_lt_div_iff₀ (by positivity) (by norm_num)]
    linarith only [hk_ge100k]
  let den : ℝ := (k : ℝ) - ((ℓ : ℝ) + κ) * (1 - t)
  have hden_lo : 699 * (m : ℝ) ≤ den := by
    have h1 : (ℓ : ℝ) + κ ≤ 300 * (m : ℝ) + 1 := by rw [hℓ_m]; linarith only [hκ1]
    have h2 : ((ℓ : ℝ) + κ) * (1 - t) ≤ (300 * (m : ℝ) + 1) * 1 :=
      mul_le_mul h1 (by linarith only [ht_pos]) (by linarith only [ht_lt]) (by positivity)
    dsimp [den]; rw [hk_m]; linarith only [h2, hm100_r]
  have hden_hi : den ≤ 701 * (m : ℝ) := by
    have h1 : 300 * (m : ℝ) ≤ (ℓ : ℝ) + κ := by rw [hℓ_m]; linarith only [hκ0]
    have h2 : 300 * (m : ℝ) * (399 / 400 : ℝ) ≤ ((ℓ : ℝ) + κ) * (1 - t) :=
      mul_le_mul h1 (by linarith only [ht_lt]) (by norm_num) (by positivity)
    dsimp [den]; rw [hk_m]; linarith only [h2]
  have hden_pos : 0 < den := by linarith only [hden_lo, hm_pos]
  let lamMin : ℝ := ((ℓ : ℝ) + κ) * t / den
  let lamStar : ℝ := (k : ℝ) * t / den
  have hkt_lo : 200.5 ≤ (k : ℝ) * t := by
    rw [ht_eq, show (k : ℝ) * (401 / (2 * ((k : ℝ) - 1))) = 401 * (k : ℝ) / (2 * ((k : ℝ) - 1)) by
      ring, le_div_iff₀ (by positivity)]
    linarith only [hk_ge100k]
  have hkt_hi : (k : ℝ) * t ≤ 201 := by
    rw [ht_eq, show (k : ℝ) * (401 / (2 * ((k : ℝ) - 1))) = 401 * (k : ℝ) / (2 * ((k : ℝ) - 1)) by
      ring, div_le_iff₀ (by positivity)]
    linarith only [hk_ge100k]
  have hlamStar_lo : 1 / (4 * (m : ℝ)) < lamStar := by
    dsimp [lamStar]; rw [div_lt_div_iff₀ (by positivity) hden_pos]
    nlinarith only [hkt_lo, hden_hi, hm_pos]
  have hlamStar_hi : lamStar < 1 / (3 * (m : ℝ)) := by
    dsimp [lamStar]; rw [div_lt_div_iff₀ hden_pos (by positivity)]
    nlinarith only [hkt_hi, hden_lo, hm_pos]
  have hlamStar_pos : 0 < lamStar := lt_trans (by positivity) hlamStar_lo
  have hlamStar_le1 : lamStar ≤ 1 := by
    have : 1 / (3 * (m : ℝ)) ≤ 1 := div_le_one_of_le₀ (by linarith only [hm100_r]) (by positivity)
    linarith only [hlamStar_hi, this]
  have hlamMin_eq_rat : lamMin = (((ℓ : ℝ) + κ) / (k : ℝ)) * lamStar := by
    dsimp [lamMin, lamStar]; field_simp
  have hlamMin_lo : 1 / (14 * (m : ℝ)) ≤ lamMin := by
    rw [hlamMin_eq_rat]
    have hℓ_lo : (3 / 10 : ℝ) ≤ ((ℓ : ℝ) + κ) / (k : ℝ) := by
      rw [le_div_iff₀ (by rw [hk_m]; positivity), hℓ_m, hk_m]; linarith only [hκ0]
    calc 1 / (14 * (m : ℝ)) ≤ (3 / 10 : ℝ) * (1 / (4 * (m : ℝ))) := by
          rw [div_mul_div_comm, div_le_div_iff₀ (by positivity) (by positivity)]
          nlinarith only [hm_pos]
      _ ≤ (((ℓ : ℝ) + κ) / (k : ℝ)) * lamStar := by gcongr
  have hlamMin_hi : lamMin ≤ 1 / (9 * (m : ℝ)) := by
    rw [hlamMin_eq_rat]
    have hℓ_hi : ((ℓ : ℝ) + κ) / (k : ℝ) ≤ 301 / 1000 := by
      rw [div_le_iff₀ (by rw [hk_m]; positivity), hℓ_m, hk_m]
      linarith only [hκ1, hm100_r]
    calc (((ℓ : ℝ) + κ) / (k : ℝ)) * lamStar ≤ (301 / 1000 : ℝ) * (1 / (3 * (m : ℝ))) := by gcongr
      _ ≤ 1 / (9 * (m : ℝ)) := by
          rw [div_mul_div_comm, div_le_div_iff₀ (by positivity) (by positivity)]
          nlinarith only [hm_pos]
  have hlamMin_pos : 0 < lamMin := lt_of_lt_of_le (by positivity) hlamMin_lo
  have hlamMin_half : lamMin < lamStar / 2 := by
    rw [hlamMin_eq_rat]
    have hℓ_half : ((ℓ : ℝ) + κ) / (k : ℝ) < 1 / 2 := by
      rw [div_lt_iff₀ (by rw [hk_m]; positivity), hℓ_m, hk_m]
      linarith only [hκ1, hm100_r]
    nlinarith only [hℓ_half, hlamStar_pos]
  have hdiff : lamStar - lamMin = t * (1 - lamMin) := by
    have hden_ne : den ≠ 0 := hden_pos.ne'
    have h1m : 1 - lamMin = ((k : ℝ) - ((ℓ : ℝ) + κ)) / den := by
      dsimp [lamMin]
      rw [one_sub_div hden_ne]
      congr 1; dsimp [den]; ring
    dsimp [lamStar, lamMin]
    rw [h1m]; ring
  exact ⟨lamMin, lamStar, hlamMin_pos, hlamMin_half, hlamMin_lo, hlamMin_hi, hlamStar_pos,
    hlamStar_le1, hlamStar_lo, hlamStar_hi, hlamMin_eq_rat, hdiff⟩

private lemma low_dim_grid_ratio {κ : ℝ} {m : ℕ}
    (hκ0 : 0 < κ) (hκ1 : κ < 1) (hm100 : 100 ≤ m) :
    ∃ (lamMin lamStar δ η : ℝ),
      0 < lamMin ∧ lamMin < lamStar / 2 ∧
      1 / (14 * (m : ℝ)) ≤ lamMin ∧ lamMin ≤ 1 / (9 * (m : ℝ)) ∧
      0 < lamStar ∧ lamStar ≤ 1 ∧
      1 / (4 * (m : ℝ)) < lamStar ∧ lamStar < 1 / (3 * (m : ℝ)) ∧
      δ = (1 - lamMin) / ((1000 * m : ℕ) - 1 : ℝ) ∧ 0 < δ ∧
      1 / (1200 * (m : ℝ)) ≤ δ ∧ δ ≤ 1 / (999 * (m : ℝ)) ∧ δ ≤ lamStar ∧
      lamStar = lamMin + (((200 : ℕ) : ℝ) + (1 / 2 : ℝ)) * δ ∧
      η = (((1000 * m : ℕ) : ℝ) * lamMin)⁻¹ ∧ 0 < η ∧ η ≤ 1 / 71 ∧
      ((1000 * m : ℕ) : ℝ) * η ≤ 14 * (m : ℝ) ∧
      (η * lamStar)⁻¹ = ((300 * m : ℕ) : ℝ) + κ := by
  obtain ⟨lamMin, lamStar, hlamMin_pos, hlamMin_half, hlamMin_lo, hlamMin_hi,
    hlamStar_pos, hlamStar_le1, hlamStar_lo, hlamStar_hi, hlamMin_eq_rat, hdiff⟩ :=
    low_dim_lam_pair hκ0 hκ1 hm100
  have hm_pos : (0 : ℝ) < m := by positivity
  have hm100_r : (100 : ℝ) ≤ m := by exact_mod_cast hm100
  let k : ℕ := 1000 * m
  let ℓ : ℕ := 300 * m
  have hk_m : (k : ℝ) = 1000 * (m : ℝ) := by push_cast [k]; ring
  have hk_ge100k : (100000 : ℝ) ≤ k := by exact_mod_cast (by omega : 100000 ≤ k)
  have hk1_pos : (0 : ℝ) < (k : ℝ) - 1 := by linarith only [hk_ge100k]
  let δ : ℝ := (1 - lamMin) / ((k : ℝ) - 1)
  let η : ℝ := ((k : ℝ) * lamMin)⁻¹
  have hlamMin_lt1 : lamMin < 1 := by linarith only [hlamMin_half, hlamStar_le1, hlamMin_pos]
  have hδ_pos : 0 < δ := div_pos (sub_pos.mpr hlamMin_lt1) hk1_pos
  have hopt_grid : lamStar = lamMin + (((200 : ℕ) : ℝ) + (1 / 2 : ℝ)) * δ := by
    have htδ : (((200 : ℕ) : ℝ) + (1 / 2 : ℝ)) * δ =
        (((200 : ℕ) : ℝ) + (1 / 2 : ℝ)) / ((k : ℝ) - 1) * (1 - lamMin) := by
      dsimp [δ]; ring
    calc lamStar = lamMin + (lamStar - lamMin) := by ring
      _ = lamMin + (((200 : ℕ) : ℝ) + (1 / 2 : ℝ)) / ((k : ℝ) - 1) * (1 - lamMin) := by rw [hdiff]
      _ = lamMin + (((200 : ℕ) : ℝ) + (1 / 2 : ℝ)) * δ := by rw [htδ]
  have hδ_lo : 1 / (1200 * (m : ℝ)) ≤ δ := by
    dsimp [δ]
    have h1m : (9 / 10 : ℝ) ≤ 1 - lamMin := by
      have : lamMin ≤ 1 / 900 := by
        calc lamMin ≤ 1 / (9 * (m : ℝ)) := hlamMin_hi
          _ ≤ 1 / 900 := by gcongr; linarith only [hm100_r]
      linarith only [this]
    rw [le_div_iff₀ hk1_pos]
    calc 1 / (1200 * (m : ℝ)) * ((k : ℝ) - 1) ≤ 1 / (1200 * (m : ℝ)) * (1000 * (m : ℝ)) := by
          gcongr; rw [hk_m]; linarith only []
      _ = 10 / 12 := by field_simp; norm_num
      _ ≤ 9 / 10 := by norm_num
      _ ≤ 1 - lamMin := h1m
  have hδ_hi : δ ≤ 1 / (999 * (m : ℝ)) := by
    dsimp [δ]; rw [div_le_div_iff₀ hk1_pos (by positivity)]
    have hk_sub : 999 * (m : ℝ) ≤ (k : ℝ) - 1 := by rw [hk_m]; linarith only [hm100_r]
    nlinarith only [hk_sub, hlamMin_pos, hm_pos]
  have hδ_le_opt : δ ≤ lamStar := by
    calc δ ≤ 1 / (999 * (m : ℝ)) := hδ_hi
      _ ≤ 1 / (4 * (m : ℝ)) := by gcongr; norm_num
      _ ≤ lamStar := hlamStar_lo.le
  have hk_mul_lamMin_lo : 71 ≤ (k : ℝ) * lamMin := by
    rw [hk_m]
    calc (71 : ℝ) ≤ 1000 * (m : ℝ) * (1 / (14 * (m : ℝ))) := by field_simp; norm_num
      _ ≤ 1000 * (m : ℝ) * lamMin := by gcongr
  have hk_mul_lamMin_hi : (k : ℝ) * lamMin ≤ 112 := by
    rw [hk_m]
    calc 1000 * (m : ℝ) * lamMin ≤ 1000 * (m : ℝ) * (1 / (9 * (m : ℝ))) := by gcongr
      _ ≤ 112 := by field_simp; norm_num
  have hη_pos : 0 < η := by dsimp [η]; positivity
  have hη_le : η ≤ 1 / 71 := by
    dsimp [η]; rw [inv_eq_one_div, div_le_div_iff₀ (by positivity) (by norm_num)]
    linarith only [hk_mul_lamMin_lo]
  have hkη : (k : ℝ) * η ≤ 14 * (m : ℝ) := by
    dsimp [η]
    rw [mul_inv, ← mul_assoc, mul_inv_cancel₀ (by positivity : (k : ℝ) ≠ 0), one_mul,
      inv_eq_one_div, div_le_iff₀ hlamMin_pos]
    have h1 := (div_le_iff₀' (by positivity : 0 < 14 * (m : ℝ))).mp hlamMin_lo
    linarith only [h1]
  have hinv_eq : (η * lamStar)⁻¹ = (ℓ : ℝ) + κ := by
    dsimp [η, k, ℓ]; rw [mul_inv_rev, inv_inv, hlamMin_eq_rat]
    have hlamStar_ne : lamStar ≠ 0 := hlamStar_pos.ne'
    have hm_ne : (m : ℝ) ≠ 0 := hm_pos.ne'
    field_simp
  exact ⟨lamMin, lamStar, δ, η, hlamMin_pos, hlamMin_half, hlamMin_lo, hlamMin_hi,
    hlamStar_pos, hlamStar_le1, hlamStar_lo, hlamStar_hi, rfl, hδ_pos, hδ_lo, hδ_hi, hδ_le_opt,
    hopt_grid, rfl, hη_pos, hη_le, hkη, hinv_eq⟩

private lemma low_dim_abstract_bounds
    {n d k ℓ m : ℕ} [NeZero n] [NeZero d]
    {Ω : Type*} [MeasurableSpace Ω] (M' : LinearRegressionModel n d Ω)
    {C κ σ σMin lamMin lamStar δ η : ℝ} {Γ : Finset ℝ}
    (hC : 0 < C) (hκ0 : 0 < κ) (hκ1 : κ < 1) (hκ_sq : 11264 * κ ^ 2 < C / 2)
    (hm100 : 100 ≤ m) (hm_rem : 16000 / κ < (m : ℝ))
    (hm_C : (128 * (4 * 112 ^ 2 + 43) * 216000 : ℝ) / (m : ℝ) ^ (1 / 2 : ℝ) < C / 2)
    (hn_eq : n = m ^ 10) (hd_eq : d = m ^ 9) (hk_eq : k = 1000 * m) (hℓ_eq : ℓ = 300 * m)
    (hlamMin_pos : 0 < lamMin) (hlamMin_half : lamMin < lamStar / 2)
    (hlamMin_lo : 1 / (14 * (m : ℝ)) ≤ lamMin) (hlamMin_hi : lamMin ≤ 1 / (9 * (m : ℝ)))
    (hlamStar_pos : 0 < lamStar) (hlamStar_le1 : lamStar ≤ 1)
    (hlamStar_lo : 1 / (4 * (m : ℝ)) < lamStar) (hlamStar_hi : lamStar < 1 / (3 * (m : ℝ)))
    (hδ_def : δ = (1 - lamMin) / (k - 1 : ℝ)) (hδ_pos : 0 < δ)
    (hδ_lo : 1 / (1200 * (m : ℝ)) ≤ δ) (hδ_le_opt : δ ≤ lamStar)
    (hopt_grid : lamStar = lamMin + (((200 : ℕ) : ℝ) + (1 / 2 : ℝ)) * δ)
    (hη_def : η = ((k : ℝ) * lamMin)⁻¹) (hη_pos : 0 < η) (hη_le : η ≤ 1 / 71)
    (hkη : (k : ℝ) * η ≤ 14 * (m : ℝ))
    (hinv_eq : (η * lamStar)⁻¹ = (ℓ : ℝ) + κ)
    (hΓ : Γ = (Finset.range k).image fun idx : ℕ => lamMin + (idx : ℝ) * δ)
    (hσ_pos : 0 < σ) (hσ_sq : σ ^ 2 = (m : ℝ) * lamStar)
    (hσMin_pos : 0 < σMin) (hσMin_sq : σMin ^ 2 = (m : ℝ) * lamMin)
    (hrank' : M'.sampleCov.rank = d)
    (heig' : ∀ i : Fin M'.sampleCov.rank,
      M'.posEigenvalues i = ((i : ℕ) + 1 : ℝ) ^ (-(1 / 2 : ℝ)))
    (hopt' : M'.optLam = lamStar) (hσ' : M'.σ = σ) (hψ' : M'.ψ = 1) :
    0 < (1 / 2 : ℝ) ∧ (1 / 2 : ℝ) < 1 ∧ 1 / ((1 / 2 : ℝ) + 1) < (9 / 10 : ℝ) ∧
    (9 / 10 : ℝ) < 1 ∧ 0 < σMin ∧ σMin < M'.σ / Real.sqrt 2 ∧
    lamMin = σMin ^ 2 * (d : ℝ) / (n : ℝ) ∧ M'.ψ = 1 ∧
    2 ≤ k ∧ 2 * (n : ℝ) ^ (1 - (9 / 10 : ℝ)) / σMin ^ 2 < (k : ℝ) ∧
    2 / (k : ℝ) < lamMin ∧ lamMin ≤ M'.optLam ∧ M'.optLam ≤ 1 ∧
    δ = (1 - lamMin) / (k - 1 : ℝ) ∧ η = (k * lamMin)⁻¹ ∧
    Γ = (Finset.range k).image (fun m : ℕ => lamMin + (m : ℝ) * δ) ∧
    (M'.sampleCov.rank : ℝ) = (n : ℝ) ^ (9 / 10 : ℝ) ∧ (d : ℝ) = (n : ℝ) ^ (9 / 10 : ℝ) ∧
    max ((4 : ℝ) ^ (1 / ((9 / 10 : ℝ) * (1 - (1 / 2 : ℝ)))))
      (((4 : ℝ) ^ (1 / (1 - (1 / 2 : ℝ))) * M'.σ ^ (-2 / (1 / 2 : ℝ))) ^
        ((1 / 2 : ℝ) / ((9 / 10 : ℝ) * (1 + (1 / 2 : ℝ)) - 1))) ≤ (n : ℝ) ∧
    σMin ^ (2 / (1 - (9 / 10 : ℝ))) ≤ (n : ℝ) ∧
    (∀ i : Fin M'.sampleCov.rank, M'.posEigenvalues i = ((i : ℕ) + 1 : ℝ) ^ (-(1 / 2 : ℝ))) ∧
    (200 : ℕ) ≤ k - 2 ∧ 0 < (1 / 2 : ℝ) ∧ (1 / 2 : ℝ) < 1 ∧
    M'.optLam = lamMin + (((200 : ℕ) : ℝ) + (1 / 2 : ℝ)) * δ ∧
    0 ≤ (ℓ : ℤ) ∧ (ℓ : ℤ) ≤ (k : ℤ) - 1 ∧
    0 < κ ∧ κ < 1 ∧ (η * M'.optLam)⁻¹ = ((ℓ : ℤ) : ℝ) + κ ∧
    0 < 1 - (4 * (k : ℝ) * σMin ^ 2 / (M'.σ ^ 4 * κ)) ^ ((1 / 2 : ℝ)⁻¹ - 1) /
      (n : ℝ) ^ ((9 / 10 : ℝ) * ((1 / 2 : ℝ)⁻¹ - (1 / 2 : ℝ)) - (1 / 2 : ℝ)⁻¹ + 1) ∧
    M'.relSuboptimality (gdGrid η k) (uniformRidgeGrid lamMin k) <
      (C / scaledDist δ M'.optLam Γ ^ 2) *
        (1 - (4 * (k : ℝ) * σMin ^ 2 / (M'.σ ^ 4 * κ)) ^ ((1 / 2 : ℝ)⁻¹ - 1) /
          (n : ℝ) ^ ((9 / 10 : ℝ) * ((1 / 2 : ℝ)⁻¹ - (1 / 2 : ℝ)) - (1 / 2 : ℝ)⁻¹ + 1)) *
        lowDimTau M'.σ σMin n (9 / 10 : ℝ) := by
  let α : ℝ := 1 / 2
  let q : ℝ := 9 / 10
  let C_num : ℝ := 4 * 112 ^ 2 + 43
  let C_rem : ℝ := 128 * C_num * 216000
  have hm_pos : (0 : ℝ) < m := by positivity
  have hm1_r : (1 : ℝ) ≤ m := by exact_mod_cast (by omega : 1 ≤ m)
  have hm100_r : (100 : ℝ) ≤ m := by exact_mod_cast hm100
  have hn_pos_r : (0 : ℝ) < n := Nat.cast_pos.mpr (NeZero.pos n)
  have hd_pos_r : (0 : ℝ) < d := Nat.cast_pos.mpr (NeZero.pos d)
  have hk2 : 2 ≤ k := by rw [hk_eq]; omega
  have hj_le : (200 : ℕ) ≤ k - 2 := by rw [hk_eq]; omega
  have hℓ_lt_k : ℓ < k := by rw [hℓ_eq, hk_eq]; omega
  have hℓ_ge1 : 1 ≤ ℓ := by rw [hℓ_eq]; omega
  have hk_m : (k : ℝ) = 1000 * (m : ℝ) := by rw [hk_eq]; push_cast; ring
  have hdn_ratio : (d : ℝ) / (n : ℝ) = (m : ℝ)⁻¹ := by
    rw [hd_eq, hn_eq]; push_cast
    rw [show (m : ℝ) ^ 10 = (m : ℝ) ^ 9 * (m : ℝ) by ring, mul_comm ((m : ℝ) ^ 9),
      div_mul_cancel_right₀ (by positivity)]
  have hlamMin_dn : lamMin = σMin ^ 2 * (d : ℝ) / (n : ℝ) := by
    rw [mul_div_assoc, hdn_ratio, hσMin_sq]; field_simp
  have hgd_ub := low_dim_gd_ub M' hm100 hk_eq hd_eq hℓ_lt_k hη_pos hη_le hkη hκ0 hκ1
    (hopt'.symm ▸ hlamStar_lo) (hopt'.symm ▸ hlamStar_hi) (hopt'.symm ▸ hinv_eq)
    hrank' heig' hψ' rfl
  have hlamMin_lt1 : lamMin < 1 := by linarith only [hlamMin_half, hlamStar_le1, hlamMin_pos]
  have hridge_lb := low_dim_ridge_lb M' hm100 hk2 hd_eq hlamMin_pos.le
    (hopt'.symm ▸ (by linarith only [hlamMin_half, hlamStar_pos] : lamMin ≤ lamStar))
    (hopt'.symm ▸ hlamStar_lo) (hopt'.symm ▸ hlamStar_le1) hδ_def
    hδ_pos (hopt'.symm ▸ hδ_le_opt) hj_le (hopt'.symm ▸ hopt_grid) hrank' heig' hψ'
  have hd_pow_q : (d : ℝ) = (n : ℝ) ^ q := by
    rw [hd_eq, hn_eq]; dsimp [q]; push_cast
    rw [← Real.rpow_natCast (m : ℝ) 10, ← Real.rpow_natCast (m : ℝ) 9,
      ← Real.rpow_mul hm_pos.le]
    congr 1; norm_num
  have hr_pow_q : (M'.sampleCov.rank : ℝ) = (n : ℝ) ^ q := by rw [hrank', hd_pow_q]
  have hnq_id : (n : ℝ) ^ (1 - q) = (m : ℝ) := by
    rw [hn_eq]; dsimp [q]; push_cast
    rw [← Real.rpow_natCast (m : ℝ) 10, ← Real.rpow_mul hm_pos.le,
      show ((10 : ℕ) : ℝ) * (1 - 9 / 10 : ℝ) = 1 by norm_num, Real.rpow_one]
  have hσ_lo_sq : (1 / 4 : ℝ) < σ ^ 2 := by
    rw [hσ_sq]
    have hm_ne : (m : ℝ) ≠ 0 := hm_pos.ne'
    calc (1 / 4 : ℝ) = (m : ℝ) * (1 / (4 * (m : ℝ))) := by field_simp
      _ < (m : ℝ) * lamStar := mul_lt_mul_of_pos_left hlamStar_lo hm_pos
  have hσ_hi_sq : σ ^ 2 < 1 / 3 := by
    rw [hσ_sq]
    calc (m : ℝ) * lamStar < (m : ℝ) * (1 / (3 * (m : ℝ))) :=
          mul_lt_mul_of_pos_left hlamStar_hi hm_pos
      _ = 1 / 3 := by field_simp
  have hσMin_hi_sq : σMin ^ 2 ≤ 1 / 9 := by
    rw [hσMin_sq]
    calc (m : ℝ) * lamMin ≤ (m : ℝ) * (1 / (9 * (m : ℝ))) :=
          mul_le_mul_of_nonneg_left hlamMin_hi hm_pos.le
      _ = 1 / 9 := by field_simp
  have hσMin_lo_sq : 1 / 14 ≤ σMin ^ 2 := by
    rw [hσMin_sq]
    calc 1 / 14 = (m : ℝ) * (1 / (14 * (m : ℝ))) := by field_simp
      _ ≤ (m : ℝ) * lamMin := mul_le_mul_of_nonneg_left hlamMin_lo hm_pos.le
  have hσMin_lt : σMin < M'.σ / Real.sqrt 2 := by
    rw [hσ']
    have hsq : σMin ^ 2 < (σ / Real.sqrt 2) ^ 2 := by
      rw [div_pow, Real.sq_sqrt (by norm_num)]; linarith only [hσMin_hi_sq, hσ_lo_sq]
    have hsqrt := Real.sqrt_lt_sqrt (sq_nonneg σMin) hsq
    rwa [Real.sqrt_sq hσMin_pos.le, Real.sqrt_sq (div_nonneg hσ_pos.le (Real.sqrt_nonneg 2))]
      at hsqrt
  have hn_cond1 : max ((4 : ℝ) ^ (1 / (q * (1 - α))))
      (((4 : ℝ) ^ (1 / (1 - α)) * M'.σ ^ (-2 / α)) ^ (α / (q * (1 + α) - 1))) ≤ (n : ℝ) := by
    have hn_ge_pow : (100 : ℝ) ^ 10 ≤ (n : ℝ) := by
      rw [hn_eq]; push_cast
      exact pow_le_pow_left₀ (by norm_num) hm100_r 10
    have hleft : (4 : ℝ) ^ (1 / (q * (1 - α))) ≤ (100 : ℝ) ^ 10 := by
      have hexp : 1 / (q * (1 - α)) ≤ (3 : ℝ) := by dsimp [q, α]; norm_num
      have hp := Real.rpow_le_rpow_of_exponent_le (by norm_num : (1 : ℝ) ≤ 4) hexp
      rw [show (4 : ℝ) ^ (3 : ℝ) = (4 : ℝ) ^ (3 : ℕ) by norm_num] at hp
      linarith only [hp, show (4 : ℝ) ^ 3 ≤ (100 : ℝ) ^ 10 by norm_num]
    have hright : ((4 : ℝ) ^ (1 / (1 - α)) * M'.σ ^ (-2 / α)) ^ (α / (q * (1 + α) - 1)) ≤
        (100 : ℝ) ^ 10 := by
      have hσ4 : M'.σ ^ (-2 / α) ≤ 16 := by
        rw [hσ', show (-2 / α : ℝ) = -(4 : ℕ) by dsimp [α]; norm_num, Real.rpow_neg hσ_pos.le,
          Real.rpow_natCast, show σ ^ 4 = (σ ^ 2) ^ 2 by ring, inv_eq_one_div,
          div_le_iff₀ (by positivity)]
        nlinarith only [hσ_lo_sq]
      have hbase_le : (4 : ℝ) ^ (1 / (1 - α)) * M'.σ ^ (-2 / α) ≤ 256 := by
        rw [show (1 / (1 - α) : ℝ) = (2 : ℕ) by dsimp [α]; norm_num, Real.rpow_natCast]
        linarith only [hσ4]
      have hexp_eq : α / (q * (1 + α) - 1) = 10 / 7 := by dsimp [α, q]; norm_num
      rw [hexp_eq]
      have hσ'_pos : 0 < M'.σ := M'.hσ
      have hpos_b : 0 ≤ (4 : ℝ) ^ (1 / (1 - α)) * M'.σ ^ (-2 / α) := by positivity
      have h1 : ((4 : ℝ) ^ (1 / (1 - α)) * M'.σ ^ (-2 / α)) ^ (10 / 7 : ℝ) ≤
          (256 : ℝ) ^ (10 / 7 : ℝ) :=
        Real.rpow_le_rpow hpos_b hbase_le (by positivity)
      have h2 : (256 : ℝ) ^ (10 / 7 : ℝ) ≤ (256 : ℝ) ^ (2 : ℝ) :=
        Real.rpow_le_rpow_of_exponent_le (by norm_num) (by norm_num)
      rw [show (256 : ℝ) ^ (2 : ℝ) = (256 : ℝ) ^ (2 : ℕ) by norm_num] at h2
      linarith only [h1, h2, show (256 : ℝ) ^ 2 ≤ (100 : ℝ) ^ 10 by norm_num]
    exact (max_le hleft hright).trans hn_ge_pow
  have hn_cond2 : σMin ^ (2 / (1 - q)) ≤ (n : ℝ) := by
    have hσMin_le1 : σMin ≤ 1 := by nlinarith only [sq_nonneg σMin, hσMin_hi_sq]
    have hpow := Real.rpow_le_one hσMin_pos.le hσMin_le1
      (show (0 : ℝ) ≤ 2 / (1 - q) by dsimp [q]; norm_num)
    have hn1 : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast Nat.one_le_iff_ne_zero.mpr (NeZero.ne n)
    exact hpow.trans hn1
  have hk_gt : 2 * (n : ℝ) ^ (1 - q) / σMin ^ 2 < (k : ℝ) := by
    rw [hnq_id, div_lt_iff₀ (by positivity), hk_m]
    calc 2 * (m : ℝ) < (1000 / 14 : ℝ) * (m : ℝ) := by linarith only [hm_pos]
      _ ≤ 1000 * (m : ℝ) * σMin ^ 2 := by nlinarith only [hσMin_lo_sq, hm_pos]
  have htwo_div_k : 2 / (k : ℝ) < lamMin := by
    rw [div_lt_iff₀ (by positivity : (0 : ℝ) < k), mul_comm, hk_m]
    have := mul_le_mul_of_nonneg_left hlamMin_lo (by positivity : 0 ≤ 1000 * (m : ℝ))
    have hm_ne : (m : ℝ) ≠ 0 := hm_pos.ne'
    have hid : 1000 * (m : ℝ) * (1 / (14 * (m : ℝ))) = 1000 / 14 := by field_simp
    linarith only [this, hid]
  have hrem_lt_half :
      (4 * (k : ℝ) * σMin ^ 2 / (M'.σ ^ 4 * κ)) ^ (α⁻¹ - 1) /
        (n : ℝ) ^ (q * (α⁻¹ - α) - α⁻¹ + 1) < 1 / 2 := by
    have hexp1 : α⁻¹ - 1 = 1 := by dsimp [α]; norm_num
    have hexp2 : q * (α⁻¹ - α) - α⁻¹ + 1 = 7 / 20 := by dsimp [α, q]; norm_num
    rw [hexp1, hexp2, Real.rpow_one]
    have hnpow : (n : ℝ) ^ (7 / 20 : ℝ) = (m : ℝ) ^ (7 / 2 : ℝ) := by
      rw [hn_eq]; push_cast
      rw [← Real.rpow_natCast (m : ℝ) 10, ← Real.rpow_mul hm_pos.le]
      congr 1; norm_num
    have hnum_ub : 4 * (k : ℝ) * σMin ^ 2 / (M'.σ ^ 4 * κ) ≤ 8000 * (m : ℝ) / κ := by
      have hσ4 : (1 / 16 : ℝ) ≤ M'.σ ^ 4 := by
        rw [hσ', show σ ^ 4 = (σ ^ 2) ^ 2 by ring]; nlinarith only [hσ_lo_sq]
      rw [div_le_div_iff₀ (by positivity) hκ0, hk_m]
      calc 4 * (1000 * (m : ℝ)) * σMin ^ 2 * κ
          ≤ 4 * (1000 * (m : ℝ)) * (1 / 9 : ℝ) * κ := by gcongr
        _ ≤ 500 * (m : ℝ) * κ := by nlinarith only [hm_pos, hκ0]
        _ = 8000 * (m : ℝ) * ((1 / 16 : ℝ) * κ) := by ring
        _ ≤ 8000 * (m : ℝ) * (M'.σ ^ 4 * κ) := by gcongr
    have hm_52 : (m : ℝ) ≤ (m : ℝ) ^ (5 / 2 : ℝ) := by
      conv_lhs => rw [← Real.rpow_one (m : ℝ)]
      exact Real.rpow_le_rpow_of_exponent_le hm1_r (by norm_num)
    have hden_split : (m : ℝ) ^ (7 / 2 : ℝ) = (m : ℝ) * (m : ℝ) ^ (5 / 2 : ℝ) := by
      conv_rhs => lhs; rw [← Real.rpow_one (m : ℝ)]
      rw [← Real.rpow_add hm_pos]; congr 1; norm_num
    rw [hnpow, div_lt_iff₀ (by positivity)]
    calc 4 * (k : ℝ) * σMin ^ 2 / (M'.σ ^ 4 * κ)
        ≤ 8000 * (m : ℝ) / κ := hnum_ub
      _ = (1 / 2 : ℝ) * (m : ℝ) * (16000 / κ) := by ring
      _ < (1 / 2 : ℝ) * (m : ℝ) * (m : ℝ) := by gcongr
      _ ≤ (1 / 2 : ℝ) * (m : ℝ) * (m : ℝ) ^ (5 / 2 : ℝ) := by gcongr
      _ = (1 / 2 : ℝ) * (m : ℝ) ^ (7 / 2 : ℝ) := by rw [hden_split]; ring
  have hrem_pos : 0 < 1 - (4 * (k : ℝ) * σMin ^ 2 / (M'.σ ^ 4 * κ)) ^ (α⁻¹ - 1) /
      (n : ℝ) ^ (q * (α⁻¹ - α) - α⁻¹ + 1) := by linarith only [hrem_lt_half]
  have hdist_eq : scaledDist δ M'.optLam Γ = 1 / 2 := by
    rw [hopt', hΓ, hδ_def, scaledDist_uniformGrid hk2 hlamMin_lt1 hj_le
      (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num : (1 / 2 : ℝ) ≤ 1) (hδ_def ▸ hopt_grid)]
    norm_num
  have hnq_sq : (n : ℝ) ^ (2 * (1 - q)) = (m : ℝ) ^ 2 := by
    rw [mul_comm 2 (1 - q), Real.rpow_mul hn_pos_r.le, Real.rpow_two, hnq_id]
  have hτ_eq : lowDimTau M'.σ σMin n q = M'.optLam ^ 4 / lamMin ^ 2 := by
    rw [lowDimTau_apply, hσ', hopt', hnq_sq]
    have hnum : (σ ^ 2 / σMin) ^ 4 = (σ ^ 2) ^ 4 / (σMin ^ 2) ^ 2 := by ring
    rw [hnum, hσ_sq, hσMin_sq]
    have hm_ne : (m : ℝ) ≠ 0 := hm_pos.ne'
    have hlamMin_ne : lamMin ≠ 0 := hlamMin_pos.ne'
    field_simp
  have hτ_lo : 1 / (4 * (m : ℝ) ^ 2) ≤ lowDimTau M'.σ σMin n q := by
    rw [hτ_eq, hopt']
    have hnum : 1 / (256 * (m : ℝ) ^ 4) ≤ lamStar ^ 4 := by
      rw [show 1 / (256 * (m : ℝ) ^ 4) = (1 / (4 * (m : ℝ))) ^ 4 by ring]
      exact pow_le_pow_left₀ (by positivity) hlamStar_lo.le 4
    have hden : lamMin ^ 2 ≤ 1 / (81 * (m : ℝ) ^ 2) := by
      rw [show 1 / (81 * (m : ℝ) ^ 2) = (1 / (9 * (m : ℝ))) ^ 2 by ring]
      exact pow_le_pow_left₀ hlamMin_pos.le hlamMin_hi 2
    have hdiv_ge : (1 / (256 * (m : ℝ) ^ 4)) / (1 / (81 * (m : ℝ) ^ 2)) ≤
        lamStar ^ 4 / lamMin ^ 2 :=
      div_le_div₀ (by positivity) hnum (pow_pos hlamMin_pos 2) hden
    have hconst : 1 / (4 * (m : ℝ) ^ 2) ≤
        (1 / (256 * (m : ℝ) ^ 4)) / (1 / (81 * (m : ℝ) ^ 2)) := by
      have hm_ne : (m : ℝ) ≠ 0 := hm_pos.ne'
      calc 1 / (4 * (m : ℝ) ^ 2) = (64 / 256 : ℝ) / (m : ℝ) ^ 2 := by ring
        _ ≤ (81 / 256 : ℝ) / (m : ℝ) ^ 2 := by gcongr; norm_num
        _ = (1 / (256 * (m : ℝ) ^ 4)) / (1 / (81 * (m : ℝ) ^ 2)) := by field_simp
    exact hconst.trans hdiv_ge
  have hrel_ub : M'.relSuboptimality (gdGrid η k) (uniformRidgeGrid lamMin k) ≤
      (11264 * κ ^ 2 + C_rem / (m : ℝ) ^ (1 / 2 : ℝ)) * lowDimTau M'.σ σMin n q := by
    have hgd_class : M'.classExcessRisk (gdGrid η k) ≤
        11 * η ^ 2 * κ ^ 2 / ((m : ℝ) * (d : ℝ) ^ (1 / 2 : ℝ)) +
          C_num * (m : ℝ) ^ 3 / (d : ℝ) := by
      have hmem : gdShrinker η ℓ ∈ gdGrid η k := by
        change gdShrinker η ℓ ∈ @Finset.image ℕ (ℝ → ℝ) (Classical.decEq _)
          (fun idx : ℕ => gdShrinker η (idx + 1)) (Finset.range k)
        rw [@Finset.mem_image ℕ (ℝ → ℝ) (Classical.decEq _)]
        exact ⟨ℓ - 1, Finset.mem_range.mpr (by omega), by rw [Nat.sub_add_cancel hℓ_ge1]⟩
      have hle : M'.classExcessRisk (gdGrid η k) ≤
          M'.excessRisk (M'.spectralShrinker (gdShrinker η ℓ)) := by
        rw [M'.classExcessRisk_eq_min' (gdGrid η k) (gdGrid_nonempty η (by omega))]
        exact Finset.min'_le _ _ (Finset.mem_image_of_mem _ hmem)
      exact hle.trans hgd_ub
    have hC_num_nn : 0 ≤ C_num := by dsimp [C_num]; positivity
    have hridge_pos : 0 < (δ ^ 2 / (128 * M'.optLam ^ 3)) * ((d : ℝ) ^ (1 / 2 : ℝ))⁻¹ := by
      have := M'.optLam_pos; positivity
    have hratio : M'.relSuboptimality (gdGrid η k) (uniformRidgeGrid lamMin k) ≤
        (11 * η ^ 2 * κ ^ 2 / ((m : ℝ) * (d : ℝ) ^ (1 / 2 : ℝ)) +
          C_num * (m : ℝ) ^ 3 / (d : ℝ)) /
          ((δ ^ 2 / (128 * M'.optLam ^ 3)) * ((d : ℝ) ^ (1 / 2 : ℝ))⁻¹) := by
      rw [LinearRegressionModel.relSuboptimality_apply]
      exact div_le_div₀ (by positivity) hgd_class hridge_pos hridge_lb
    have hd_rpow_ne : (d : ℝ) ^ (1 / 2 : ℝ) ≠ 0 := (Real.rpow_pos_of_pos hd_pos_r _).ne'
    have hd_split : (d : ℝ) = (d : ℝ) ^ (1 / 2 : ℝ) * (d : ℝ) ^ (1 / 2 : ℝ) := by
      rw [← Real.rpow_add hd_pos_r]; norm_num
    have h_simplify :
        (11 * η ^ 2 * κ ^ 2 / ((m : ℝ) * (d : ℝ) ^ (1 / 2 : ℝ)) +
            C_num * (m : ℝ) ^ 3 / (d : ℝ)) /
          ((δ ^ 2 / (128 * M'.optLam ^ 3)) * ((d : ℝ) ^ (1 / 2 : ℝ))⁻¹) =
        11 * 128 * (η ^ 2 / δ ^ 2) * (M'.optLam ^ 3 / (m : ℝ)) * κ ^ 2 +
          128 * C_num * ((m : ℝ) ^ 3 / (d : ℝ) ^ (1 / 2 : ℝ)) * (M'.optLam ^ 3 / δ ^ 2) := by
      conv_lhs => lhs; rhs; rw [hd_split]
      have hδ_ne : δ ≠ 0 := hδ_pos.ne'
      have hlam_ne : M'.optLam ≠ 0 := M'.optLam_pos.ne'
      have hm_ne : (m : ℝ) ≠ 0 := hm_pos.ne'
      field_simp
    have hηδ_sq : η ^ 2 / δ ^ 2 ≤ 2 / lamMin ^ 2 := by
      have h1m : (9 / 10 : ℝ) ≤ 1 - lamMin := by
        have : lamMin ≤ 1 / 900 := by
          calc lamMin ≤ 1 / (9 * (m : ℝ)) := hlamMin_hi
            _ ≤ 1 / 900 := by gcongr; linarith only [hm100_r]
        linarith only [this]
      have hratio_ηδ : η / δ ≤ (10 / 9 : ℝ) / lamMin := by
        rw [hη_def, hδ_def]
        have hk_ne : (k : ℝ) ≠ 0 := by positivity
        have h1m_pos : 0 < 1 - lamMin := by linarith only [h1m]
        have h_eq : ((k : ℝ) * lamMin)⁻¹ / ((1 - lamMin) / ((k : ℝ) - 1)) =
            (((k : ℝ) - 1) / (k : ℝ)) * (1 - lamMin)⁻¹ * lamMin⁻¹ := by
          field_simp
        rw [h_eq]
        have hk_sub_le : ((k : ℝ) - 1) / (k : ℝ) ≤ 1 :=
          div_le_one_of_le₀ (by linarith only []) (by positivity)
        have h1m_inv : (1 - lamMin)⁻¹ ≤ 10 / 9 := by
          rw [inv_eq_one_div, div_le_div_iff₀ h1m_pos (by norm_num)]; linarith only [h1m]
        calc (((k : ℝ) - 1) / (k : ℝ)) * (1 - lamMin)⁻¹ * lamMin⁻¹
            ≤ 1 * (10 / 9 : ℝ) * lamMin⁻¹ := by gcongr
          _ = (10 / 9 : ℝ) / lamMin := by ring
      have hηδ_nn : 0 ≤ η / δ := div_nonneg hη_pos.le hδ_pos.le
      calc η ^ 2 / δ ^ 2 = (η / δ) ^ 2 := by ring
        _ ≤ ((10 / 9 : ℝ) / lamMin) ^ 2 := pow_le_pow_left₀ hηδ_nn hratio_ηδ 2
        _ = (100 / 81 : ℝ) / lamMin ^ 2 := by ring
        _ ≤ 2 / lamMin ^ 2 := by gcongr; norm_num
    have hm_inv_lt : (m : ℝ)⁻¹ ≤ 4 * M'.optLam := by
      rw [hopt', inv_eq_one_div, div_le_iff₀ hm_pos]
      have h1 := (div_lt_iff₀' (by positivity : 0 < 4 * (m : ℝ))).mp hlamStar_lo
      linarith only [h1]
    have hterm1 : 11 * 128 * (η ^ 2 / δ ^ 2) * (M'.optLam ^ 3 / (m : ℝ)) * κ ^ 2 ≤
        11264 * κ ^ 2 * lowDimTau M'.σ σMin n q := by
      rw [hτ_eq]
      have h_mul : 11 * 128 * (η ^ 2 / δ ^ 2) * (M'.optLam ^ 3 * (m : ℝ)⁻¹) * κ ^ 2 ≤
          11 * 128 * (2 / lamMin ^ 2) * (M'.optLam ^ 3 * (4 * M'.optLam)) * κ ^ 2 := by
        have hopt3_nn : 0 ≤ M'.optLam ^ 3 := pow_nonneg M'.optLam_pos.le 3
        gcongr
      calc 11 * 128 * (η ^ 2 / δ ^ 2) * (M'.optLam ^ 3 / (m : ℝ)) * κ ^ 2
          = 11 * 128 * (η ^ 2 / δ ^ 2) * (M'.optLam ^ 3 * (m : ℝ)⁻¹) * κ ^ 2 := by ring
        _ ≤ 11 * 128 * (2 / lamMin ^ 2) * (M'.optLam ^ 3 * (4 * M'.optLam)) * κ ^ 2 := h_mul
        _ = 11264 * κ ^ 2 * (M'.optLam ^ 4 / lamMin ^ 2) := by ring
    have hd_sqrt_eq : (d : ℝ) ^ (1 / 2 : ℝ) = (m : ℝ) ^ 4 * (m : ℝ) ^ (1 / 2 : ℝ) := by
      rw [hd_eq]; push_cast
      rw [← Real.rpow_natCast (m : ℝ) 9, ← Real.rpow_mul hm_pos.le,
        ← Real.rpow_natCast (m : ℝ) 4, ← Real.rpow_add hm_pos]
      congr 1; norm_num
    have hratio_m3d : (m : ℝ) ^ 3 / (d : ℝ) ^ (1 / 2 : ℝ) =
        ((m : ℝ) * (m : ℝ) ^ (1 / 2 : ℝ))⁻¹ := by
      rw [hd_sqrt_eq]
      have hm_ne : (m : ℝ) ≠ 0 := hm_pos.ne'
      have hm_sqrt_ne : (m : ℝ) ^ (1 / 2 : ℝ) ≠ 0 := (Real.rpow_pos_of_pos hm_pos _).ne'
      field_simp
    have hopt_δ : M'.optLam ^ 3 / δ ^ 2 ≤ 54000 / (m : ℝ) := by
      rw [hopt']
      have hnum : lamStar ^ 3 ≤ (1 / (3 * (m : ℝ))) ^ 3 :=
        pow_le_pow_left₀ hlamStar_pos.le hlamStar_hi.le 3
      have hden : (1 / (1200 * (m : ℝ))) ^ 2 ≤ δ ^ 2 :=
        pow_le_pow_left₀ (by positivity) hδ_lo 2
      have hdiv : lamStar ^ 3 / δ ^ 2 ≤
          (1 / (3 * (m : ℝ))) ^ 3 / (1 / (1200 * (m : ℝ))) ^ 2 :=
        div_le_div₀ (by positivity) hnum (by positivity) hden
      have hm_ne : (m : ℝ) ≠ 0 := hm_pos.ne'
      have hconst : (1 / (3 * (m : ℝ))) ^ 3 / (1 / (1200 * (m : ℝ))) ^ 2 ≤
          54000 / (m : ℝ) := by
        calc (1 / (3 * (m : ℝ))) ^ 3 / (1 / (1200 * (m : ℝ))) ^ 2
            = (160000 / 3 : ℝ) / (m : ℝ) := by field_simp; norm_num
          _ ≤ 54000 / (m : ℝ) := by gcongr; norm_num
      exact hdiv.trans hconst
    have hm_sq_tau : 1 / (m : ℝ) ^ 2 ≤ 4 * lowDimTau M'.σ σMin n q := by
      have := mul_le_mul_of_nonneg_left hτ_lo (by norm_num : (0 : ℝ) ≤ 4)
      calc 1 / (m : ℝ) ^ 2 = 4 * (1 / (4 * (m : ℝ) ^ 2)) := by ring
        _ ≤ 4 * lowDimTau M'.σ σMin n q := this
    have hterm2 : 128 * C_num * ((m : ℝ) ^ 3 / (d : ℝ) ^ (1 / 2 : ℝ)) *
          (M'.optLam ^ 3 / δ ^ 2) ≤
        (C_rem / (m : ℝ) ^ (1 / 2 : ℝ)) * lowDimTau M'.σ σMin n q := by
      calc 128 * C_num * ((m : ℝ) ^ 3 / (d : ℝ) ^ (1 / 2 : ℝ)) * (M'.optLam ^ 3 / δ ^ 2)
          ≤ 128 * C_num * ((m : ℝ) * (m : ℝ) ^ (1 / 2 : ℝ))⁻¹ * (54000 / (m : ℝ)) := by
            rw [hratio_m3d]
            exact mul_le_mul_of_nonneg_left hopt_δ (by positivity)
        _ = (128 * C_num * 54000 / (m : ℝ) ^ (1 / 2 : ℝ)) * (1 / (m : ℝ) ^ 2) := by
            have hm_ne : (m : ℝ) ≠ 0 := hm_pos.ne'
            have hm_sqrt_ne : (m : ℝ) ^ (1 / 2 : ℝ) ≠ 0 := (Real.rpow_pos_of_pos hm_pos _).ne'
            field_simp
        _ ≤ (128 * C_num * 54000 / (m : ℝ) ^ (1 / 2 : ℝ)) *
              (4 * lowDimTau M'.σ σMin n q) := by gcongr
        _ = (C_rem / (m : ℝ) ^ (1 / 2 : ℝ)) * lowDimTau M'.σ σMin n q := by
            dsimp [C_rem]; ring
    exact (hratio.trans_eq h_simplify).trans
      ((add_le_add hterm1 hterm2).trans_eq (by ring))
  have hτ_pos : 0 < lowDimTau M'.σ σMin n q := by
    rw [lowDimTau_apply]
    have hσ_pos' : 0 < M'.σ := M'.hσ
    positivity
  have hC_rem_lt : C_rem / (m : ℝ) ^ (1 / 2 : ℝ) < C / 2 := hm_C
  have hsum_coeff : 11264 * κ ^ 2 + C_rem / (m : ℝ) ^ (1 / 2 : ℝ) < C :=
    by linarith only [hκ_sq, hC_rem_lt]
  have hrhs_coeff : C < (C / scaledDist δ M'.optLam Γ ^ 2) *
      (1 - (4 * (k : ℝ) * σMin ^ 2 / (M'.σ ^ 4 * κ)) ^ (α⁻¹ - 1) /
        (n : ℝ) ^ (q * (α⁻¹ - α) - α⁻¹ + 1)) := by
    rw [hdist_eq, show C / (1 / 2 : ℝ) ^ 2 = 4 * C by ring]
    nlinarith only [hC, hrem_lt_half]
  have hlt1 : M'.relSuboptimality (gdGrid η k) (uniformRidgeGrid lamMin k) <
      C * lowDimTau M'.σ σMin n q :=
    hrel_ub.trans_lt (mul_lt_mul_of_pos_right hsum_coeff hτ_pos)
  have hlt2 : C * lowDimTau M'.σ σMin n q <
      (C / scaledDist δ M'.optLam Γ ^ 2) *
        (1 - (4 * (k : ℝ) * σMin ^ 2 / (M'.σ ^ 4 * κ)) ^ (α⁻¹ - 1) /
          (n : ℝ) ^ (q * (α⁻¹ - α) - α⁻¹ + 1)) *
        lowDimTau M'.σ σMin n q :=
    mul_lt_mul_of_pos_right hrhs_coeff hτ_pos
  have hmain_lt := hlt1.trans hlt2
  exact ⟨by norm_num, by norm_num, by norm_num, by norm_num,
    hσMin_pos, hσMin_lt, hlamMin_dn, hψ', hk2, hk_gt, htwo_div_k,
    hopt'.symm ▸ (by linarith only [hlamMin_half, hlamStar_pos] : lamMin ≤ lamStar),
    hopt'.symm ▸ hlamStar_le1, hδ_def, hη_def, hΓ, hr_pow_q, hd_pow_q, hn_cond1, hn_cond2,
    heig', hj_le, by norm_num, by norm_num, hopt'.symm ▸ hopt_grid,
    by omega, by omega, hκ0, hκ1, by rw [hopt', hinv_eq, Int.cast_natCast],
    hrem_pos, hmain_lt⟩

private lemma low_dim_lbcor_of_params {C κ : ℝ} {m : ℕ}
    (hC : 0 < C) (hκ0 : 0 < κ) (hκ_le20 : κ ≤ 1 / 20) (hκ_sq : 11264 * κ ^ 2 < C / 2)
    (hm100 : 100 ≤ m) (hm_rem : 16000 / κ < (m : ℝ))
    (hm_C : (128 * (4 * 112 ^ 2 + 43) * 216000 : ℝ) / (m : ℝ) ^ (1 / 2 : ℝ) < C / 2) :
    ∃ (n d : ℕ) (_ : NeZero n) (_ : NeZero d)
      (M : LinearRegressionModel n d ((Fin d → ℝ) × (Fin n → ℝ)))
      (σMin lamMin δ η q α : ℝ) (k j : ℕ) (ℓ : ℤ) (eps κ' : ℝ) (Γ : Finset ℝ),
      0 < α ∧ α < 1 ∧ 1 / (α + 1) < q ∧ q < 1 ∧
      0 < σMin ∧ σMin < M.σ / Real.sqrt 2 ∧
      lamMin = σMin ^ 2 * (d : ℝ) / (n : ℝ) ∧ M.ψ = 1 ∧
      2 ≤ k ∧ 2 * (n : ℝ) ^ (1 - q) / σMin ^ 2 < (k : ℝ) ∧
      2 / (k : ℝ) < lamMin ∧ lamMin ≤ M.optLam ∧ M.optLam ≤ 1 ∧
      δ = (1 - lamMin) / (k - 1 : ℝ) ∧ η = (k * lamMin)⁻¹ ∧
      Γ = (Finset.range k).image (fun m : ℕ => lamMin + (m : ℝ) * δ) ∧
      (M.sampleCov.rank : ℝ) = (n : ℝ) ^ q ∧ (d : ℝ) = (n : ℝ) ^ q ∧
      max ((4 : ℝ) ^ (1 / (q * (1 - α))))
        (((4 : ℝ) ^ (1 / (1 - α)) * M.σ ^ (-2 / α)) ^ (α / (q * (1 + α) - 1))) ≤ (n : ℝ) ∧
      σMin ^ (2 / (1 - q)) ≤ (n : ℝ) ∧
      (∀ i : Fin M.sampleCov.rank, M.posEigenvalues i = ((i : ℕ) + 1 : ℝ) ^ (-α)) ∧
      j ≤ k - 2 ∧ 0 < eps ∧ eps < 1 ∧ M.optLam = lamMin + ((j : ℝ) + eps) * δ ∧
      0 ≤ ℓ ∧ ℓ ≤ (k : ℤ) - 1 ∧
      0 < κ' ∧ κ' < 1 ∧ (η * M.optLam)⁻¹ = (ℓ : ℝ) + κ' ∧
      0 < 1 - (4 * (k : ℝ) * σMin ^ 2 / (M.σ ^ 4 * κ')) ^ (α⁻¹ - 1) /
        (n : ℝ) ^ (q * (α⁻¹ - α) - α⁻¹ + 1) ∧
      M.relSuboptimality (gdGrid η k) (uniformRidgeGrid lamMin k) <
        (C / scaledDist δ M.optLam Γ ^ 2) *
          (1 - (4 * (k : ℝ) * σMin ^ 2 / (M.σ ^ 4 * κ')) ^ (α⁻¹ - 1) /
            (n : ℝ) ^ (q * (α⁻¹ - α) - α⁻¹ + 1)) *
          lowDimTau M.σ σMin n q := by
  have hκ1 : κ < 1 := by linarith only [hκ_le20]
  obtain ⟨lamMin, lamStar, δ, η, hlamMin_pos, hlamMin_half, hlamMin_lo, hlamMin_hi,
    hlamStar_pos, hlamStar_le1, hlamStar_lo, hlamStar_hi, hδ_def, hδ_pos, hδ_lo, _,
    hδ_le_opt, hopt_grid, hη_def, hη_pos, hη_le, hkη, hinv_eq⟩ :=
    low_dim_grid_ratio hκ0 hκ1 hm100
  have hm_pos : (0 : ℝ) < m := by positivity
  let n : ℕ := m ^ 10
  let d : ℕ := m ^ 9
  let k : ℕ := 1000 * m
  let ℓ : ℕ := 300 * m
  let Γ : Finset ℝ := (Finset.range k).image fun idx : ℕ => lamMin + (idx : ℝ) * δ
  have hn_nz : NeZero n := ⟨pow_ne_zero 10 (by omega)⟩
  have hd_nz : NeZero d := ⟨pow_ne_zero 9 (by omega)⟩
  have hdn : d ≤ n := Nat.pow_le_pow_right (by omega) (by omega)
  let σ : ℝ := Real.sqrt ((m : ℝ) * lamStar)
  let σMin : ℝ := Real.sqrt ((m : ℝ) * lamMin)
  have hσ_pos : 0 < σ := Real.sqrt_pos.mpr (by positivity)
  have hσMin_pos : 0 < σMin := Real.sqrt_pos.mpr (by positivity)
  have hσ_sq : σ ^ 2 = (m : ℝ) * lamStar := Real.sq_sqrt (by positivity)
  have hσMin_sq : σMin ^ 2 = (m : ℝ) * lamMin := Real.sq_sqrt (by positivity)
  let s : Fin d → ℝ := fun i => ((i : ℕ) + 1 : ℝ) ^ (-(1 / 2 : ℝ))
  have hs_pos : ∀ i : Fin d, 0 < s i := fun i => by dsimp [s]; positivity
  have hs_anti : Antitone s := fun i j hij =>
    Real.rpow_le_rpow_of_nonpos (by positivity)
      (by linarith [show (i : ℝ) ≤ j from Nat.cast_le.mpr hij]) (by norm_num)
  let X : Matrix (Fin n) (Fin d) ℝ := rectDiagDesign n d s
  let M := gaussianLinearModel n d X σ 1 hσ_pos one_pos
  have hrank : M.sampleCov.rank = d := rectDiag_gaussian_rank n d hdn s hs_pos σ hσ_pos
  have heig : ∀ i : Fin M.sampleCov.rank,
      M.posEigenvalues i = ((i : ℕ) + 1 : ℝ) ^ (-(1 / 2 : ℝ)) :=
    fun i => rectDiag_gaussian_posEigenvalues n d hdn s hs_pos hs_anti σ hσ_pos i
  have hdn_ratio : (d : ℝ) / (n : ℝ) = (m : ℝ)⁻¹ := by
    dsimp [d, n]; push_cast
    rw [show (m : ℝ) ^ 10 = (m : ℝ) ^ 9 * (m : ℝ) by ring, mul_comm ((m : ℝ) ^ 9),
      div_mul_cancel_right₀ (by positivity)]
  have hopt_eq : M.optLam = lamStar := by
    change σ ^ 2 * (d : ℝ) / (1 * (n : ℝ)) = lamStar
    rw [one_mul, mul_div_assoc, hdn_ratio, hσ_sq]; field_simp
  exact ⟨n, d, hn_nz, hd_nz, M, σMin, lamMin, δ, η, 9 / 10, 1 / 2, k, 200, (ℓ : ℤ), 1 / 2,
    κ, Γ, low_dim_abstract_bounds M hC hκ0 hκ1 hκ_sq hm100 hm_rem hm_C rfl rfl rfl rfl
      hlamMin_pos hlamMin_half hlamMin_lo hlamMin_hi hlamStar_pos hlamStar_le1 hlamStar_lo
      hlamStar_hi hδ_def hδ_pos hδ_lo hδ_le_opt hopt_grid hη_def hη_pos hη_le hkη hinv_eq rfl
      hσ_pos hσ_sq hσMin_pos hσMin_sq hrank heig hopt_eq rfl rfl⟩

/-- Genuine rectangular diagonal Gaussian counterexample (`n = m^{10}`, `d = r = m^9`,
`q = 9/10`, `α = 1/2`) showing that for every constant `C > 0`, the printed lower bound
`(lbcor)` in Corollary `cor:LowDimensional` (without `min (1 - κ) κ ^ 2` and `2 / (1 - α)`) fails
while all standing and local hypotheses of `cor:LowDimensional` and `thm:mainGDvsRidge_Lower`
hold. -/
theorem low_dim_lbcor_counterexample :
    ∀ C : ℝ, 0 < C →
    ∃ (n d : ℕ) (_ : NeZero n) (_ : NeZero d)
      (M : LinearRegressionModel n d ((Fin d → ℝ) × (Fin n → ℝ)))
      (σMin lamMin δ η q α : ℝ) (k j : ℕ) (ℓ : ℤ) (eps κ : ℝ) (Γ : Finset ℝ),
      0 < α ∧ α < 1 ∧ 1 / (α + 1) < q ∧ q < 1 ∧
      0 < σMin ∧ σMin < M.σ / Real.sqrt 2 ∧
      lamMin = σMin ^ 2 * (d : ℝ) / (n : ℝ) ∧ M.ψ = 1 ∧
      2 ≤ k ∧ 2 * (n : ℝ) ^ (1 - q) / σMin ^ 2 < (k : ℝ) ∧
      2 / (k : ℝ) < lamMin ∧ lamMin ≤ M.optLam ∧ M.optLam ≤ 1 ∧
      δ = (1 - lamMin) / (k - 1 : ℝ) ∧ η = (k * lamMin)⁻¹ ∧
      Γ = (Finset.range k).image (fun m : ℕ => lamMin + (m : ℝ) * δ) ∧
      (M.sampleCov.rank : ℝ) = (n : ℝ) ^ q ∧ (d : ℝ) = (n : ℝ) ^ q ∧
      max ((4 : ℝ) ^ (1 / (q * (1 - α))))
        (((4 : ℝ) ^ (1 / (1 - α)) * M.σ ^ (-2 / α)) ^ (α / (q * (1 + α) - 1))) ≤ (n : ℝ) ∧
      σMin ^ (2 / (1 - q)) ≤ (n : ℝ) ∧
      (∀ i : Fin M.sampleCov.rank, M.posEigenvalues i = ((i : ℕ) + 1 : ℝ) ^ (-α)) ∧
      j ≤ k - 2 ∧ 0 < eps ∧ eps < 1 ∧ M.optLam = lamMin + ((j : ℝ) + eps) * δ ∧
      0 ≤ ℓ ∧ ℓ ≤ (k : ℤ) - 1 ∧
      0 < κ ∧ κ < 1 ∧ (η * M.optLam)⁻¹ = (ℓ : ℝ) + κ ∧
      0 < 1 - (4 * (k : ℝ) * σMin ^ 2 / (M.σ ^ 4 * κ)) ^ (α⁻¹ - 1) /
        (n : ℝ) ^ (q * (α⁻¹ - α) - α⁻¹ + 1) ∧
      M.relSuboptimality (gdGrid η k) (uniformRidgeGrid lamMin k) <
        (C / scaledDist δ M.optLam Γ ^ 2) *
          (1 - (4 * (k : ℝ) * σMin ^ 2 / (M.σ ^ 4 * κ)) ^ (α⁻¹ - 1) /
            (n : ℝ) ^ (q * (α⁻¹ - α) - α⁻¹ + 1)) *
          lowDimTau M.σ σMin n q := by
  intro C hC
  let κ : ℝ := min (1 / 20) (Real.sqrt (C / 30000))
  have hκ0 : 0 < κ := lt_min (by norm_num) (Real.sqrt_pos.mpr (by positivity))
  have hκ_le20 : κ ≤ 1 / 20 := min_le_left _ _
  have hκ_sq : 11264 * κ ^ 2 < C / 2 := by
    have h1 : κ ≤ Real.sqrt (C / 30000) := min_le_right _ _
    have h2 : κ ^ 2 ≤ C / 30000 := by
      have hsq := pow_le_pow_left₀ hκ0.le h1 2
      rwa [Real.sq_sqrt (by positivity)] at hsq
    linarith
  let C_rem : ℝ := 128 * (4 * 112 ^ 2 + 43) * 216000
  let m : ℕ := max 100 (max (Nat.ceil (16000 / κ) + 1) (Nat.ceil ((2 * C_rem / C) ^ 2) + 1))
  have hm100 : 100 ≤ m := le_max_left _ _
  have hm_rem : 16000 / κ < (m : ℝ) := by
    have h1 : Nat.ceil (16000 / κ) + 1 ≤ m := (le_max_left _ _).trans (le_max_right 100 _)
    have h2 : 16000 / κ ≤ Nat.ceil (16000 / κ) := Nat.le_ceil _
    have h3 : (Nat.ceil (16000 / κ) : ℝ) < m :=
      by exact_mod_cast (by omega : Nat.ceil (16000 / κ) < m)
    exact h2.trans_lt h3
  have hm_C : C_rem / (m : ℝ) ^ (1 / 2 : ℝ) < C / 2 := by
    have h1 : Nat.ceil ((2 * C_rem / C) ^ 2) + 1 ≤ m :=
      (le_max_right _ _).trans (le_max_right 100 _)
    have h2 : (2 * C_rem / C) ^ 2 < (m : ℝ) := by
      have ha : (2 * C_rem / C) ^ 2 ≤ Nat.ceil ((2 * C_rem / C) ^ 2) := Nat.le_ceil _
      have hb : (Nat.ceil ((2 * C_rem / C) ^ 2) : ℝ) < m := by
        exact_mod_cast (by omega : Nat.ceil ((2 * C_rem / C) ^ 2) < m)
      exact ha.trans_lt hb
    have h3 : 2 * C_rem / C < (m : ℝ) ^ (1 / 2 : ℝ) := by
      have hsq := Real.sqrt_lt_sqrt (by positivity) h2
      rwa [Real.sqrt_sq (by positivity), Real.sqrt_eq_rpow] at hsq
    rw [div_lt_iff₀ (by positivity)] at h3
    rw [div_lt_iff₀ (by positivity)]
    linarith
  exact low_dim_lbcor_of_params hC hκ0 hκ_le20 hκ_sq hm100 hm_rem hm_C

end Papers.arxiv_2108_11872
