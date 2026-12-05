module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: The Khai Nguyen, Ha H. Nguyen, Ebrahim
   Bedeer, "Concurrent Transmission and Multiuser Detection of LoRa Signals", arXiv:2111.10022
   (v1), https://arxiv.org/abs/2111.10022. Original paper copyright (c) 2021 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2111_10022.NonCoherentML
public import Papers.arxiv_2111_10022.PowerControl
public import Papers.arxiv_2111_10022.StageOneDetection
public import Papers.arxiv_2111_10022.SystemModel
public import Papers.arxiv_2111_10022.TwoStageDetection

/-!
# Source Statement Discrepancies and Standing-Domain Counterexamples

This module proves compiling counterexamples on realistic multiuser `LoRaSystem` instances
(`M = 128`, `SF = 7`, `N_u = 2`, `L = 2`, `N_t ≥ 2`, `p_g > 0`, `ε > 0`) for the eight compiled
statement discrepancies in The Khai Nguyen, Ha H. Nguyen, and Ebrahim Bedeer,
*Concurrent Transmission and Multiuser Detection of LoRa Signals* (`arXiv:2111.10022v1`), as
documented in `README.md#formalization-notes`.

## Main declarations

- `Papers.arxiv_2111_10022.erratum_eq11_log_likelihood_constant`: disproves the printed additive
  constant `1 / (N_t - 1)!` in `Eq. (11)` (`main.tex:173`) against `-L M ln((N_t - 1)!)`.
- `Papers.arxiv_2111_10022.erratum_eq21_missing_Nt_scaling`: disproves the unscaled inactive-bin
  argument `U_0 / σ^2` in `Eq. (21)` (``, `main.tex:294`) against the exact
  `N_t U_0 / σ^2` law of `Υ[k]` (`Eq. (13)`).
- `Papers.arxiv_2111_10022.erratum_eq22_active_bin_index`: disproves the printed numerator
  `U_0 - L μ_g` in the `q`-th product factor of `Eq. (22)` (``, `main.tex:305`) against
  `U_0 - L μ_q` (`Eq. (20)`).
- `Papers.arxiv_2111_10022.erratum_line322_mean_var_order` and
  `Papers.arxiv_2111_10022.erratum_eq24_multi_gateway_lower_bound`: disprove the `μ_g` vs `σ_g^2`
  order-equivalence claim (`main.tex:322`) and the unconditional lower-bound inequality `Eq. (24)`
  (`main.tex:326–330`) for `L = 2` gateways.
- `Papers.arxiv_2111_10022.erratum_eqs41_45_46_missing_plus_three`: shows on a multiuser
  `LoRaSystem` that dropping `+ 3` from the tangent denominators in `Eqs. (41), (45), (46)`
  (`main.tex:488, 509, 517`) admits points violating `IsOP2Feasible`.
- `Papers.arxiv_2111_10022.erratum_eqs42_44_45_46_sigma_exponent`: shows on a multiuser
  `LoRaSystem` with `σ^2 = 4` (`σ = 2`) that writing `σ` instead of `σ^2` in
  `Eqs. (42), (44)–(46)` (`main.tex:494, 503, 511, 519`) admits points violating `IsOP2Feasible`
  (and shows `Eq. (43)` is an upper bound rather than a lower bound on `Eq. (42)`).
- `Papers.arxiv_2111_10022.erratum_eqs46_47_48_pair_theta_and_self_term`: shows on a multiuser
  `LoRaSystem` that omitting the factor `2` in `θ_{g,g',ℓ}^{(2,κ)}` (`Eqs. (47)–(48)`,
  `main.tex:524, 529`) and omitting `(p_{g'})^2 ∑ M^2 β_{g',ℓ}^2` in `Eq. (46)` (`main.tex:518`)
  admits points violating `IsOP2Feasible` even at `α = 1` with `+ 3` and `σ^2` intact.
- `Papers.arxiv_2111_10022.erratum_remark1_optimal_solution_infeasible`: proves on a multiuser
  `LoRaSystem` with `ε = 128 > 0` that `𝒪𝒫_3^(κ)` at `α = 2` (`Eq. (48)`) has a unique optimal
  solution `((fun _ ↦ 1), 5945 / 1849)` and that **every** optimal solution of `𝒪𝒫_3^(κ)` violates
  `IsOP2Feasible` (`Remark 1`, `main.tex:527–536`).

## Source correspondence

- `main.tex`: `Eq. (11)` (`line 173`), `Eq. (21)` (`line 294`),
  `Eq. (22)` (`line 305`), `line 322` and `Eq. (24)` (`lines 326–330`), `Eqs. (41)–(48)` (`lines
  488–530`), and `Remark 1` / `𝒪𝒫_3^(κ)` (`lines 527–536`).

## Formalization Notes

- See the eight verified items above and `README.md#formalization-notes`.
-/

public section

open scoped BigOperators Finset

namespace Papers.arxiv_2111_10022

/-! ### Standing-Domain Multiuser `LoRaSystem` Witnesses (`M = 128`, `N_u = 2`, `L = 2`) -/

/-- Multiuser `LoRaSystem` with `M = 128` (`SF = 7`), `N_u = 2`, `L = 2`, `N_t = 3`, transmit
powers `p = ![1, 2]`, unit large-scale fading, and unit noise variance. -/
noncomputable def errataSystemNt3 : LoRaSystem where
  M := 128
  hM := by decide
  Nu := 2
  hNu := by decide
  L := 2
  hL := by decide
  Nt := 3
  hNt := by decide
  p := ![1, 2]
  hp := fun g ↦ by fin_cases g <;> norm_num
  β := fun _ _ ↦ 1
  hβ := fun _ _ ↦ zero_lt_one
  σSq := 1
  hσSq := zero_lt_one

/-- Multiuser `LoRaSystem` with `M = 128` (`SF = 7`), `N_u = 2`, `L = 2`, `N_t = 2`, transmit
powers `p = ![1, 2]`, unit large-scale fading, and unit noise variance. -/
noncomputable def errataDistinctPowerSystem : LoRaSystem where
  M := 128
  hM := by decide
  Nu := 2
  hNu := by decide
  L := 2
  hL := by decide
  Nt := 2
  hNt := by decide
  p := ![1, 2]
  hp := fun g ↦ by fin_cases g <;> norm_num
  β := fun _ _ ↦ 1
  hβ := fun _ _ ↦ zero_lt_one
  σSq := 1
  hσSq := zero_lt_one

/-- Multiuser `LoRaSystem` with `M = 128`, `N_u = 2`, `L = 2`, `N_t = 2`, `p = ![1, 1]`, unit
noise variance, and asymmetric two-gateway channels refuting `μ_g`/`σ_g^2` order equivalence. -/
noncomputable def errataOrderSystem : LoRaSystem where
  M := 128
  hM := by decide
  Nu := 2
  hNu := by decide
  L := 2
  hL := by decide
  Nt := 2
  hNt := by decide
  p := fun _ ↦ 1
  hp := fun _ ↦ zero_le_one
  β := fun g l ↦ if g.1 = 0 then (if l.1 = 0 then 1 / 128 else 255 / 128) else 129 / 128
  hβ := fun g l ↦ by fin_cases g <;> fin_cases l <;> norm_num
  σSq := 1
  hσSq := zero_lt_one

/-- Multiuser `LoRaSystem` with `M = 4`, `N_u = 2`, `L = 2`, `N_t = 2`, `p = ![1, 1]`, unit
noise variance, and high-variance second-user channel refuting `Eq. (24)` for `L = 2`. -/
noncomputable def errataLowerBoundSystem : LoRaSystem where
  M := 4
  hM := by decide
  Nu := 2
  hNu := by decide
  L := 2
  hL := by decide
  Nt := 2
  hNt := by decide
  p := fun _ ↦ 1
  hp := fun _ ↦ zero_le_one
  β := fun g l ↦ if g.1 = 0 then 1 else (if l.1 = 0 then 1 / 4 else 12)
  hβ := fun g l ↦ by fin_cases g <;> fin_cases l <;> norm_num
  σSq := 1
  hσSq := zero_lt_one

/-- Multiuser `LoRaSystem` with `M = 128`, `N_u = 2`, `L = 2`, `N_t = 2`, `p = ![1, 1]`, unit
fading, and unit noise variance. -/
noncomputable def errataSymmetricSystem : LoRaSystem where
  M := 128
  hM := by decide
  Nu := 2
  hNu := by decide
  L := 2
  hL := by decide
  Nt := 2
  hNt := by decide
  p := fun _ ↦ 1
  hp := fun _ ↦ zero_le_one
  β := fun _ _ ↦ 1
  hβ := fun _ _ ↦ zero_lt_one
  σSq := 1
  hσSq := zero_lt_one

/-- Multiuser `LoRaSystem` with `M = 128`, `N_u = 2`, `L = 2`, `N_t = 2`, `p = ![1, 1]`, unit
fading, and noise variance `σ^2 = 4` (`σ = 2`). -/
noncomputable def errataNoiseFourSystem : LoRaSystem where
  M := 128
  hM := by decide
  Nu := 2
  hNu := by decide
  L := 2
  hL := by decide
  Nt := 2
  hNt := by decide
  p := fun _ ↦ 1
  hp := fun _ ↦ zero_le_one
  β := fun _ _ ↦ 1
  hβ := fun _ _ ↦ zero_lt_one
  σSq := 4
  hσSq := by norm_num

/-- Multiuser `LoRaSystem` with `M = 128`, `N_u = 2`, `L = 2`, `N_t = 2`, `p = ![1, 1]`,
anti-correlated gateway channels `β_0 = ![7/4, 1/4]`, `β_1 = ![1/4, 7/4]`, and `σ^2 = 1`. -/
noncomputable def errataAntiCorrelatedSystem : LoRaSystem where
  M := 128
  hM := by decide
  Nu := 2
  hNu := by decide
  L := 2
  hL := by decide
  Nt := 2
  hNt := by decide
  p := fun _ ↦ 1
  hp := fun _ ↦ zero_le_one
  β := fun g l ↦ if g.1 = l.1 then 7 / 4 else 1 / 4
  hβ := fun g l ↦ by fin_cases g <;> fin_cases l <;> norm_num
  σSq := 1
  hσSq := zero_lt_one

private lemma sum_two_of_eq {n : ℕ} (hn : n = 2) (f : Fin n → ℝ) :
    (∑ x : Fin n, f x) = f ⟨0, by omega⟩ + f ⟨1, by omega⟩ := by
  subst hn
  rw [Fin.sum_univ_two]
  rfl

/-! ### 1. Additive Constant in Log-Likelihood (`Eq. (11)`, `main.tex:173`) -/

/-- Counterexample on `errataSystemNt3` (`M = 128, N_u = 2, L = 2, N_t = 3`) showing that the
exact log-likelihood differs from `1 / (N_t - 1)! + mlMetric` because `-L M ln((N_t - 1)!) =
-256 ln 2 < 0 < 1 / 2 = 1 / (N_t - 1)!`. -/
theorem erratum_eq11_log_likelihood_constant :
    let r : Fin errataSystemNt3.L → Fin errataSystemNt3.M → ℝ := fun _ _ ↦ 1
    let m : Fin errataSystemNt3.Nu → Fin errataSystemNt3.M :=
      fun g ↦ if g.1 = 0 then ⟨0, errataSystemNt3.hM⟩ else ⟨1, by decide⟩
    Real.log (jointLikelihood errataSystemNt3 r m) =
        -256 * Real.log 2 + mlMetric errataSystemNt3 r m ∧
      Real.log (jointLikelihood errataSystemNt3 r m) ≠
        1 / (((errataSystemNt3.Nt - 1).factorial : ℝ)) + mlMetric errataSystemNt3 r m := by
  dsimp only
  let r : Fin errataSystemNt3.L → Fin errataSystemNt3.M → ℝ := fun _ _ ↦ 1
  let m : Fin errataSystemNt3.Nu → Fin errataSystemNt3.M :=
    fun g ↦ if g.1 = 0 then ⟨0, errataSystemNt3.hM⟩ else ⟨1, by decide⟩
  have hlog := log_jointLikelihood_eq_exactLogLikelihood (sys := errataSystemNt3)
    (r := r) (fun _ _ ↦ zero_lt_one) m
  rw [exactLogLikelihood_eq_const_add_mlMetric] at hlog
  have hconst :
      -((errataSystemNt3.L : ℝ) * (errataSystemNt3.M : ℝ)) *
          Real.log (((errataSystemNt3.Nt - 1).factorial : ℝ)) =
        -256 * Real.log 2 := by
    change -((2 : ℝ) * (128 : ℝ)) * Real.log (((3 - 1).factorial : ℝ)) = -256 * Real.log 2
    norm_num
  have hfac : (1 : ℝ) / (((errataSystemNt3.Nt - 1).factorial : ℝ)) = 1 / 2 := by
    change (1 : ℝ) / (((3 - 1).factorial : ℝ)) = 1 / 2
    norm_num
  rw [hconst] at hlog
  refine ⟨hlog, ?_⟩
  rw [hlog, hfac]
  have hlog2 : 0 < Real.log 2 := Real.log_pos one_lt_two
  intro heq
  linarith

/-! ### 2. Missing `N_t` Normalization Factor in Inactive-Bin CDF (`Eq. (21)`, `main.tex:294`) -/

/-- Counterexample on `errataDistinctPowerSystem` (`M = 128, N_u = 2, L = 2, N_t = 2, σ^2 = 1`) at
threshold `U_0 = 2`: the unscaled expression `printedInactiveBinBelowProb` is strictly smaller than
the exact `N_t`-scaled probability `inactiveBinBelowProb` of `totalBinPower`. -/
theorem erratum_eq21_missing_Nt_scaling :
    printedInactiveBinBelowProb errataDistinctPowerSystem 2 <
      inactiveBinBelowProb errataDistinctPowerSystem 2 ∧
    printedInactiveBinBelowProb errataDistinctPowerSystem 2 ≠
      inactiveBinBelowProb errataDistinctPowerSystem 2 := by
  rw [printedInactiveBinBelowProb_def, inactiveBinBelowProb_def]
  have hs : (0 : ℝ) < ((errataDistinctPowerSystem.Nt * errataDistinctPowerSystem.L : ℕ) : ℝ) := by
    change (0 : ℝ) < ((2 * 2 : ℕ) : ℝ)
    norm_num
  have hstrict := TauCeti.strictMonoOn_regularizedGamma hs
  have hlt_arg :
      (2 : ℝ) / errataDistinctPowerSystem.σSq <
        (errataDistinctPowerSystem.Nt : ℝ) * 2 / errataDistinctPowerSystem.σSq := by
    change (2 : ℝ) / 1 < (2 : ℝ) * 2 / 1
    norm_num
  have hlt := hstrict
    (show (0 : ℝ) ≤ 2 / errataDistinctPowerSystem.σSq by
      change (0 : ℝ) ≤ 2 / 1; norm_num)
    (show (0 : ℝ) ≤ (errataDistinctPowerSystem.Nt : ℝ) * 2 / errataDistinctPowerSystem.σSq by
      change (0 : ℝ) ≤ (2 : ℝ) * 2 / 1; norm_num)
    hlt_arg
  exact ⟨hlt, hlt.ne⟩

/-! ### 3. Active-Bin Mean Index Typo (`Eq. (22)`, ``, `main.tex:305`) -/

/-- Counterexample on `errataDistinctPowerSystem` (`M = 128, N_u = 2, L = 2, N_t = 2, p = ![1, 2]`)
at `U_0 = 300`: `L μ_0 = 258 < 300 < 514 = L μ_1`, so substituting `μ_g` (`g = 0`) for `μ_q`
(`q = 1`) flips `activeBinExceedProb` across `1 / 2`. -/
theorem erratum_eq22_active_bin_index :
    let sys := errataDistinctPowerSystem
    let g : Fin sys.Nu := ⟨0, sys.hNu⟩
    let q : Fin sys.Nu := ⟨1, by decide⟩
    let U0 : ℝ := 300
    (sys.L : ℝ) * avgActiveBinMean sys g = 258 ∧
      (sys.L : ℝ) * avgActiveBinMean sys q = 514 ∧
      (1 / 2) - (1 / 2) * TauCeti.Real.erf
          ((U0 - (sys.L : ℝ) * avgActiveBinMean sys g) /
            Real.sqrt (2 * (sys.L : ℝ) * avgActiveBinVar sys q / (sys.Nt : ℝ))) < 1 / 2 ∧
      1 / 2 < activeBinExceedProb sys q U0 ∧
      activeBinExceedProb sys q U0 ≠
        (1 / 2) - (1 / 2) * TauCeti.Real.erf
          ((U0 - (sys.L : ℝ) * avgActiveBinMean sys g) /
            Real.sqrt (2 * (sys.L : ℝ) * avgActiveBinVar sys q / (sys.Nt : ℝ))) := by
  dsimp only
  let sys := errataDistinctPowerSystem
  let g : Fin sys.Nu := ⟨0, sys.hNu⟩
  let q : Fin sys.Nu := ⟨1, by decide⟩
  have hmean0 : (sys.L : ℝ) * avgActiveBinMean sys g = 258 := by
    rw [avgActiveBinMean_def, sum_two_of_eq (rfl : sys.L = 2), singleEdBinPower_def,
      singleEdBinPower_def]
    change (2 : ℝ) * (1 / 2 * ((128 * 1 * 1 + 1) + (128 * 1 * 1 + 1))) = 258
    norm_num
  have hmean1 : (sys.L : ℝ) * avgActiveBinMean sys q = 514 := by
    rw [avgActiveBinMean_def, sum_two_of_eq (rfl : sys.L = 2), singleEdBinPower_def,
      singleEdBinPower_def]
    change (2 : ℝ) * (1 / 2 * ((128 * 1 * 2 + 1) + (128 * 1 * 2 + 1))) = 514
    norm_num
  have hden : 0 < Real.sqrt (2 * (sys.L : ℝ) * avgActiveBinVar sys q / (sys.Nt : ℝ)) :=
    Real.sqrt_pos.mpr (div_pos (mul_pos (mul_pos zero_lt_two (Nat.cast_pos.mpr sys.hL))
      (avgActiveBinVar_pos sys q)) (Nat.cast_pos.mpr sys.hNt))
  have hlt0 :
      (1 / 2) - (1 / 2) * TauCeti.Real.erf
        ((300 - (sys.L : ℝ) * avgActiveBinMean sys g) /
          Real.sqrt (2 * (sys.L : ℝ) * avgActiveBinVar sys q / (sys.Nt : ℝ))) < 1 / 2 := by
    rw [hmean0]
    have hpos_arg : 0 < (300 - 258) /
        Real.sqrt (2 * (sys.L : ℝ) * avgActiveBinVar sys q / (sys.Nt : ℝ)) :=
      div_pos (by norm_num) hden
    linarith [TauCeti.Real.erf_pos hpos_arg]
  have hgt1 : 1 / 2 < activeBinExceedProb sys q 300 := by
    rw [activeBinExceedProb_def, hmean1]
    have hneg_arg : (300 - 514) /
        Real.sqrt (2 * (sys.L : ℝ) * avgActiveBinVar sys q / (sys.Nt : ℝ)) < 0 :=
      div_neg_of_neg_of_pos (by norm_num) hden
    have herf_neg : TauCeti.Real.erf ((300 - 514) /
        Real.sqrt (2 * (sys.L : ℝ) * avgActiveBinVar sys q / (sys.Nt : ℝ))) < 0 := by
      simpa [TauCeti.Real.erf_zero] using TauCeti.Real.strictMono_erf hneg_arg
    linarith
  exact ⟨hmean0, hmean1, hlt0, hgt1, by linarith⟩

/-! ### 4. Multi-Gateway Ordering (`main.tex:322`) and Lower-Bound Failure (`Eq. (24)`) -/

/-- Counterexample on `errataOrderSystem` (`M = 128, N_u = 2, L = 2, N_t = 2, p = ![1, 1]`)
showing that `μ_0 < μ_1` while `σ_0^2 > σ_1^2`, refuting the equivalence of `μ_g` and `σ_g^2`
orderings for `L ≥ 2`. -/
theorem erratum_line322_mean_var_order :
    let sys := errataOrderSystem
    let g0 : Fin sys.Nu := ⟨0, sys.hNu⟩
    let g1 : Fin sys.Nu := ⟨1, by decide⟩
    avgActiveBinMean sys g0 = 129 ∧
      avgActiveBinMean sys g1 = 130 ∧
      avgActiveBinVar sys g0 = 32770 ∧
      avgActiveBinVar sys g1 = 16900 ∧
      avgActiveBinMean sys g0 < avgActiveBinMean sys g1 ∧
      avgActiveBinVar sys g1 < avgActiveBinVar sys g0 := by
  dsimp only
  let sys := errataOrderSystem
  let g0 : Fin sys.Nu := ⟨0, sys.hNu⟩
  let g1 : Fin sys.Nu := ⟨1, by decide⟩
  have hm0 : avgActiveBinMean sys g0 = 129 := by
    rw [avgActiveBinMean_def, sum_two_of_eq (rfl : sys.L = 2), singleEdBinPower_def,
      singleEdBinPower_def]
    change (1 / (2 : ℝ)) * ((128 * (1 / 128) * 1 + 1) + (128 * (255 / 128) * 1 + 1)) = 129
    norm_num
  have hm1 : avgActiveBinMean sys g1 = 130 := by
    rw [avgActiveBinMean_def, sum_two_of_eq (rfl : sys.L = 2), singleEdBinPower_def,
      singleEdBinPower_def]
    change (1 / (2 : ℝ)) * ((128 * (129 / 128) * 1 + 1) + (128 * (129 / 128) * 1 + 1)) = 130
    norm_num
  have hv0 : avgActiveBinVar sys g0 = 32770 := by
    rw [avgActiveBinVar_def, sum_two_of_eq (rfl : sys.L = 2), singleEdBinPower_def,
      singleEdBinPower_def]
    change (1 / (2 : ℝ)) * ((128 * (1 / 128) * 1 + 1) ^ 2 + (128 * (255 / 128) * 1 + 1) ^ 2) =
      32770
    norm_num
  have hv1 : avgActiveBinVar sys g1 = 16900 := by
    rw [avgActiveBinVar_def, sum_two_of_eq (rfl : sys.L = 2), singleEdBinPower_def,
      singleEdBinPower_def]
    change (1 / (2 : ℝ)) * ((128 * (129 / 128) * 1 + 1) ^ 2 + (128 * (129 / 128) * 1 + 1) ^ 2) =
      16900
    norm_num
  refine ⟨hm0, hm1, hv0, hv1, ?_, ?_⟩ <;> linarith

private lemma sum_filter_lt_const {α : Type*} [Fintype α]
    (p : α → Prop) [DecidablePred p] (f : α → ℝ) (c : ℝ)
    (hle : ∀ x, p x → f x ≤ c) {x0 : α} (hx0 : p x0) (hlt : f x0 < c) :
    (∑ x ∈ Finset.univ.filter p, f x) < ∑ _ ∈ Finset.univ.filter p, c := by
  have h1 : ∀ x ∈ Finset.univ.filter p, f x ≤ c :=
    fun x hx ↦ hle x (Finset.mem_filter.mp hx).2
  have hle_sum : (∑ x ∈ Finset.univ.filter p, f x) ≤ ∑ _ ∈ Finset.univ.filter p, c :=
    Finset.sum_le_sum h1
  have hne_sum : (∑ x ∈ Finset.univ.filter p, f x) ≠ ∑ _ ∈ Finset.univ.filter p, c := by
    intro heq
    have hx0_mem : x0 ∈ Finset.univ.filter p := Finset.mem_filter.mpr ⟨Finset.mem_univ x0, hx0⟩
    exact hlt.ne (((Finset.sum_eq_sum_iff_of_le h1).mp heq) x0 hx0_mem)
  exact lt_of_le_of_ne hle_sum hne_sum

/-- Counterexample on `errataLowerBoundSystem` (`M = 4, N_u = 2, L = 2, N_t = 2, p = ![1, 1]`) at
`i = 1` and `P_th = 2 > 0`: `probCorrectOfCount sys 1 2 < probCorrectLowerBoundOfCount sys 1 2`,
refuting the multi-gateway lower-bound inequality for `L = 2`. -/
theorem erratum_eq24_multi_gateway_lower_bound :
    probCorrectOfCount errataLowerBoundSystem 1 2 <
      probCorrectLowerBoundOfCount errataLowerBoundSystem 1 2 := by
  let sys := errataLowerBoundSystem
  let g0 : Fin sys.Nu := ⟨0, sys.hNu⟩
  let g1 : Fin sys.Nu := ⟨1, by decide⟩
  have hm0 : avgActiveBinMean sys g0 = 5 := by
    rw [avgActiveBinMean_def, sum_two_of_eq (rfl : sys.L = 2), singleEdBinPower_def,
      singleEdBinPower_def]
    change (1 / (2 : ℝ)) * ((4 * 1 * 1 + 1) + (4 * 1 * 1 + 1)) = 5
    norm_num
  have hm1 : avgActiveBinMean sys g1 = 51 / 2 := by
    rw [avgActiveBinMean_def, sum_two_of_eq (rfl : sys.L = 2), singleEdBinPower_def,
      singleEdBinPower_def]
    change (1 / (2 : ℝ)) * ((4 * (1 / 4) * 1 + 1) + (4 * 12 * 1 + 1)) = 51 / 2
    norm_num
  have hv0 : avgActiveBinVar sys g0 = 25 := by
    rw [avgActiveBinVar_def, sum_two_of_eq (rfl : sys.L = 2), singleEdBinPower_def,
      singleEdBinPower_def]
    change (1 / (2 : ℝ)) * ((4 * 1 * 1 + 1) ^ 2 + (4 * 1 * 1 + 1) ^ 2) = 25
    norm_num
  have hNu2 : sys.Nu = 2 := rfl
  have hord0 : activeBinOrder sys ⟨0, sys.hNu⟩ = g0 := by
    by_contra hne
    have h1 : activeBinOrder sys ⟨0, sys.hNu⟩ = g1 := by
      have hx : (activeBinOrder sys ⟨0, sys.hNu⟩).1 < 2 := by
        simpa [hNu2] using (activeBinOrder sys ⟨0, sys.hNu⟩).2
      have hval : (activeBinOrder sys ⟨0, sys.hNu⟩).1 = 0 ∨
          (activeBinOrder sys ⟨0, sys.hNu⟩).1 = 1 := by omega
      rcases hval with h0 | h1
      · exact absurd (Fin.ext h0) hne
      · exact Fin.ext h1
    have hinj := (activeBinOrder sys).injective
    have h0_at_1 : activeBinOrder sys ⟨1, by decide⟩ = g0 := by
      have hx : (activeBinOrder sys ⟨1, by decide⟩).1 < 2 := by
        simpa [hNu2] using (activeBinOrder sys ⟨1, by decide⟩).2
      have hval : (activeBinOrder sys ⟨1, by decide⟩).1 = 0 ∨
          (activeBinOrder sys ⟨1, by decide⟩).1 = 1 := by omega
      rcases hval with h0 | h1'
      · exact Fin.ext h0
      · exfalso
        have heq : (⟨0, sys.hNu⟩ : Fin sys.Nu) = ⟨1, by decide⟩ :=
          hinj (h1.trans (Fin.ext h1').symm)
        exact absurd (congr_arg Fin.val heq) (by decide)
    have hle : avgActiveBinMean sys (activeBinOrder sys ⟨0, sys.hNu⟩) ≤
        avgActiveBinMean sys (activeBinOrder sys ⟨1, by decide⟩) :=
      activeBinOrder_monotone sys (show (⟨0, sys.hNu⟩ : Fin sys.Nu) ≤ ⟨1, by decide⟩ by decide)
    rw [h1, h0_at_1, hm1, hm0] at hle
    linarith
  have hlowest : lowestMeanSet sys 1 = {g0} := by
    rw [lowestMeanSet_def]
    have hfilt : (Finset.univ.filter fun j : Fin sys.Nu ↦ (j : ℕ) < 1) = {⟨0, sys.hNu⟩} := by
      ext j
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton, Fin.ext_iff]
      omega
    rw [hfilt, Finset.image_singleton, hord0]
  have hinact_pos : 0 < (inactiveBinBelowProb sys 2) ^ (sys.M - 1) := by
    refine pow_pos ?_ _
    rw [inactiveBinBelowProb_def]
    exact TauCeti.regularizedGamma_pos
      (by change (0 : ℝ) < ((2 * 2 : ℕ) : ℝ); norm_num)
      (by change (0 : ℝ) < (2 : ℝ) * 2 / 1; norm_num)
  have htuple_lt : ∀ m : Fin sys.Nu → Fin sys.M, #(Finset.univ.image m) = 1 →
      probCorrectOfTuple sys m 2 < probCorrectLowerBoundOfCount sys 1 2 := by
    intro m hm
    obtain ⟨k0, hk0⟩ := Finset.card_eq_one.mp hm
    have hall : ∀ g : Fin sys.Nu, m g = k0 := by
      intro g
      have hmem : m g ∈ Finset.univ.image m := Finset.mem_image_of_mem m (Finset.mem_univ g)
      rw [hk0, Finset.mem_singleton] at hmem
      exact hmem
    have hact_univ : activeUsers m k0 = Finset.univ := by
      ext g
      rw [mem_activeUsers]
      exact ⟨fun _ ↦ Finset.mem_univ g, fun _ ↦ hall g⟩
    have hmean_comb : totalBinPowerMean sys m k0 = 59 := by
      rw [totalBinPowerMean_def, sum_two_of_eq (rfl : sys.L = 2), expectedBinPower_def,
        expectedBinPower_def, hact_univ, sum_two_of_eq (rfl : sys.Nu = 2),
        sum_two_of_eq (rfl : sys.Nu = 2)]
      dsimp only [sys]
      dsimp [errataLowerBoundSystem]
      norm_num
    have hvar_comb : totalBinPowerVar sys m k0 = 2845 / 2 := by
      rw [totalBinPowerVar_def, sum_two_of_eq (rfl : sys.L = 2), expectedBinPower_def,
        expectedBinPower_def, hact_univ, sum_two_of_eq (rfl : sys.Nu = 2),
        sum_two_of_eq (rfl : sys.Nu = 2)]
      dsimp only [sys]
      dsimp [errataLowerBoundSystem]
      norm_num
    rw [probCorrectOfTuple_def, probCorrectLowerBoundOfCount_def, hm, hk0, hlowest,
      Finset.prod_singleton, Finset.prod_singleton]
    refine mul_lt_mul_of_pos_left ?_ hinact_pos
    rw [activeBinExceedProb_Tuple_def, activeBinExceedProb_def, hmean_comb, hvar_comb, hm0, hv0]
    have hL_nt : 2 * (sys.L : ℝ) * 25 / (sys.Nt : ℝ) = 50 := by
      change (2 : ℝ) * 2 * 25 / 2 = 50
      norm_num
    have hL_m0 : (sys.L : ℝ) * 5 = 10 := by
      change (2 : ℝ) * 5 = 10
      norm_num
    rw [hL_nt, hL_m0]
    have harg_lt :
        (2 - 10) / Real.sqrt 50 < (2 - 59) / Real.sqrt (2 * (2845 / 2)) := by
      have hsq1 : (0 : ℝ) < Real.sqrt 50 := Real.sqrt_pos.mpr (by norm_num)
      have hsq2 : (0 : ℝ) < Real.sqrt 2845 := Real.sqrt_pos.mpr (by norm_num)
      have hsimp : (2 : ℝ) * (2845 / 2) = 2845 := by norm_num
      rw [hsimp, div_lt_div_iff₀ hsq1 hsq2]
      have h1 : (8 : ℝ) * Real.sqrt 2845 > 57 * Real.sqrt 50 := by
        have hsq_ineq : (57 * Real.sqrt 50) ^ 2 < (8 * Real.sqrt 2845) ^ 2 := by
          rw [mul_pow, mul_pow, Real.sq_sqrt (by norm_num), Real.sq_sqrt (by norm_num)]
          norm_num
        exact lt_of_pow_lt_pow_left₀ 2 (by positivity) hsq_ineq
      linarith
    have herf := TauCeti.Real.strictMono_erf harg_lt
    linarith
  rw [probCorrectOfCount_def]
  let S := Finset.univ.filter fun m : Fin sys.Nu → Fin sys.M ↦ #(Finset.univ.image m) = 1
  have hS_pos : 0 < #S := by
    have hcard_eq := card_tuples_with_image_card sys.Nu sys.M 1
    change #S = _ at hcard_eq
    rw [hcard_eq, ← surjTupleCount_eq_card_surjective]
    exact Nat.mul_pos (surjTupleCount_pos (by decide) (by decide)) (Nat.choose_pos (by decide))
  have hS_ne : #S ≠ 0 := hS_pos.ne'
  change (if #S = 0 then 0 else (∑ m ∈ S, probCorrectOfTuple sys m 2) / (#S : ℝ)) < _
  rw [ite_eq_right_iff.mpr fun h ↦ absurd h hS_ne]
  have hS_real : (0 : ℝ) < (#S : ℝ) := Nat.cast_pos.mpr hS_pos
  rw [div_lt_iff₀ hS_real]
  let m0 : Fin sys.Nu → Fin sys.M := fun _ ↦ ⟨0, sys.hM⟩
  have hm0_card : #(Finset.univ.image m0) = 1 := by
    have himg : Finset.univ.image m0 = {⟨0, sys.hM⟩} := by
      ext k
      simp only [Finset.mem_image, Finset.mem_univ, true_and, Finset.mem_singleton, m0]
      exact ⟨fun ⟨_, h⟩ ↦ h.symm, fun h ↦ ⟨⟨0, sys.hNu⟩, h.symm⟩⟩
    rw [himg, Finset.card_singleton]
  calc
    (∑ m ∈ S, probCorrectOfTuple sys m 2)
      < ∑ _ ∈ S, probCorrectLowerBoundOfCount sys 1 2 :=
        sum_filter_lt_const (fun m : Fin sys.Nu → Fin sys.M ↦ #(Finset.univ.image m) = 1)
          (fun m ↦ probCorrectOfTuple sys m 2)
          (probCorrectLowerBoundOfCount sys 1 2)
          (fun m hm ↦ (htuple_lt m hm).le) hm0_card (htuple_lt m0 hm0_card)
    _ = probCorrectLowerBoundOfCount sys 1 2 * (#S : ℝ) := by
        rw [Finset.sum_const, nsmul_eq_mul, mul_comm]

private lemma pair_eq_zero_one {n : ℕ} (hn : n = 2) {g g' : Fin n} (hlt : g < g') :
    g = ⟨0, by omega⟩ ∧ g' = ⟨1, by omega⟩ := by
  have h1 : g.1 < g'.1 := hlt
  have h2 : g.1 < 2 := by omega
  have h3 : g'.1 < 2 := by omega
  exact ⟨Fin.ext (by dsimp; omega), Fin.ext (by dsimp; omega)⟩

private lemma symmetric_inv_jaccard (hp : ∀ _ : Fin errataSymmetricSystem.Nu, 0 ≤ (1 : ℝ)) :
    (jaccardSingle (withPowers errataSymmetricSystem (fun _ ↦ 1) hp)
        ⟨0, errataSymmetricSystem.hNu⟩ ⟨1, show 1 < 2 by decide⟩)⁻¹ = 1 ∧
      (jaccardPair (withPowers errataSymmetricSystem (fun _ ↦ 1) hp)
        ⟨0, errataSymmetricSystem.hNu⟩ ⟨1, show 1 < 2 by decide⟩)⁻¹ = 49537 / 33153 := by
  let sys := errataSymmetricSystem
  let g0 : Fin sys.Nu := ⟨0, sys.hNu⟩
  let g1 : Fin sys.Nu := ⟨1, show 1 < 2 by decide⟩
  have hs0 :
      singleEdBinPower (withPowers sys (fun _ ↦ 1) hp) g0 ⟨0, (withPowers sys _ hp).hL⟩ = 129 := by
    erw [singleEdBinPower_def]; change (128 : ℝ) * 1 * 1 + 1 = 129; norm_num
  have hs1 :
      singleEdBinPower (withPowers sys (fun _ ↦ 1) hp) g0 ⟨1, show 1 < 2 by decide⟩ = 129 := by
    erw [singleEdBinPower_def]; change (128 : ℝ) * 1 * 1 + 1 = 129; norm_num
  have ht0 :
      singleEdBinPower (withPowers sys (fun _ ↦ 1) hp) g1 ⟨0, (withPowers sys _ hp).hL⟩ = 129 := by
    erw [singleEdBinPower_def]; change (128 : ℝ) * 1 * 1 + 1 = 129; norm_num
  have ht1 :
      singleEdBinPower (withPowers sys (fun _ ↦ 1) hp) g1 ⟨1, show 1 < 2 by decide⟩ = 129 := by
    erw [singleEdBinPower_def]; change (128 : ℝ) * 1 * 1 + 1 = 129; norm_num
  have hp0 :
      pairEdBinPower (withPowers sys (fun _ ↦ 1) hp) g0 g1 ⟨0, (withPowers sys _ hp).hL⟩ = 257 := by
    erw [pairEdBinPower_def]; change (128 : ℝ) * 1 * 1 + 128 * 1 * 1 + 1 = 257; norm_num
  have hp1 :
      pairEdBinPower (withPowers sys (fun _ ↦ 1) hp) g0 g1 ⟨1, show 1 < 2 by decide⟩ = 257 := by
    erw [pairEdBinPower_def]; change (128 : ℝ) * 1 * 1 + 128 * 1 * 1 + 1 = 257; norm_num
  refine ⟨?_, ?_⟩
  · erw [jaccardSingle_eq_sum (withPowers sys (fun _ ↦ 1) hp) g0 g1, inv_div]
    rw [sum_two_of_eq (rfl : (withPowers sys _ hp).L = 2),
      sum_two_of_eq (rfl : (withPowers sys _ hp).L = 2),
      sum_two_of_eq (rfl : (withPowers sys _ hp).L = 2)]
    erw [hs0, hs1, ht0, ht1]
    norm_num
  · erw [jaccardPair_eq_sum (withPowers sys (fun _ ↦ 1) hp) g0 g1, inv_div]
    rw [sum_two_of_eq (rfl : (withPowers sys _ hp).L = 2),
      sum_two_of_eq (rfl : (withPowers sys _ hp).L = 2),
      sum_two_of_eq (rfl : (withPowers sys _ hp).L = 2)]
    erw [hp0, hp1, ht0, ht1]
    norm_num

private lemma noiseFour_inv_jaccard (hp : ∀ _ : Fin errataNoiseFourSystem.Nu, 0 ≤ (1 : ℝ)) :
    (jaccardSingle (withPowers errataNoiseFourSystem (fun _ ↦ 1) hp)
        ⟨0, errataNoiseFourSystem.hNu⟩ ⟨1, show 1 < 2 by decide⟩)⁻¹ = 1 ∧
      (jaccardPair (withPowers errataNoiseFourSystem (fun _ ↦ 1) hp)
        ⟨0, errataNoiseFourSystem.hNu⟩ ⟨1, show 1 < 2 by decide⟩)⁻¹ = 3169 / 2145 := by
  let sys := errataNoiseFourSystem
  let g0 : Fin sys.Nu := ⟨0, sys.hNu⟩
  let g1 : Fin sys.Nu := ⟨1, show 1 < 2 by decide⟩
  have hs0 :
      singleEdBinPower (withPowers sys (fun _ ↦ 1) hp) g0 ⟨0, (withPowers sys _ hp).hL⟩ = 132 := by
    erw [singleEdBinPower_def]; change (128 : ℝ) * 1 * 1 + 4 = 132; norm_num
  have hs1 :
      singleEdBinPower (withPowers sys (fun _ ↦ 1) hp) g0 ⟨1, show 1 < 2 by decide⟩ = 132 := by
    erw [singleEdBinPower_def]; change (128 : ℝ) * 1 * 1 + 4 = 132; norm_num
  have ht0 :
      singleEdBinPower (withPowers sys (fun _ ↦ 1) hp) g1 ⟨0, (withPowers sys _ hp).hL⟩ = 132 := by
    erw [singleEdBinPower_def]; change (128 : ℝ) * 1 * 1 + 4 = 132; norm_num
  have ht1 :
      singleEdBinPower (withPowers sys (fun _ ↦ 1) hp) g1 ⟨1, show 1 < 2 by decide⟩ = 132 := by
    erw [singleEdBinPower_def]; change (128 : ℝ) * 1 * 1 + 4 = 132; norm_num
  have hp0 :
      pairEdBinPower (withPowers sys (fun _ ↦ 1) hp) g0 g1 ⟨0, (withPowers sys _ hp).hL⟩ = 260 := by
    erw [pairEdBinPower_def]; change (128 : ℝ) * 1 * 1 + 128 * 1 * 1 + 4 = 260; norm_num
  have hp1 :
      pairEdBinPower (withPowers sys (fun _ ↦ 1) hp) g0 g1 ⟨1, show 1 < 2 by decide⟩ = 260 := by
    erw [pairEdBinPower_def]; change (128 : ℝ) * 1 * 1 + 128 * 1 * 1 + 4 = 260; norm_num
  refine ⟨?_, ?_⟩
  · erw [jaccardSingle_eq_sum (withPowers sys (fun _ ↦ 1) hp) g0 g1, inv_div]
    rw [sum_two_of_eq (rfl : (withPowers sys _ hp).L = 2),
      sum_two_of_eq (rfl : (withPowers sys _ hp).L = 2),
      sum_two_of_eq (rfl : (withPowers sys _ hp).L = 2)]
    erw [hs0, hs1, ht0, ht1]
    norm_num
  · erw [jaccardPair_eq_sum (withPowers sys (fun _ ↦ 1) hp) g0 g1, inv_div]
    rw [sum_two_of_eq (rfl : (withPowers sys _ hp).L = 2),
      sum_two_of_eq (rfl : (withPowers sys _ hp).L = 2),
      sum_two_of_eq (rfl : (withPowers sys _ hp).L = 2)]
    erw [hp0, hp1, ht0, ht1]
    norm_num

private lemma symmetric_op2_feasible :
    IsOP2Feasible errataSymmetricSystem 1 128 (fun _ ↦ 1) 1 := by
  let sys := errataSymmetricSystem
  rw [isOP2Feasible_iff]
  refine ⟨fun _ ↦ zero_le_one, ?_, zero_lt_one, ?_⟩
  · rw [isPowerBudgetFeasible_iff]
    refine ⟨fun _ ↦ ⟨zero_le_one, le_rfl⟩, fun g ↦ ?_⟩
    rw [sum_two_of_eq (rfl : sys.L = 2)]
    change (128 : ℝ) ≤ (1 / (2 * 1)) * ((128 : ℝ) * 1 * 1 + 128 * 1 * 1)
    norm_num
  · intro g g' hlt
    obtain ⟨hg0, hg1⟩ := pair_eq_zero_one (rfl : sys.Nu = 2) hlt
    rw [hg0, hg1]
    erw [(symmetric_inv_jaccard _).1, (symmetric_inv_jaccard _).2]
    norm_num

private lemma noiseFour_op2_feasible :
    IsOP2Feasible errataNoiseFourSystem 1 32 (fun _ ↦ 1) 1 := by
  let sys := errataNoiseFourSystem
  rw [isOP2Feasible_iff]
  refine ⟨fun _ ↦ zero_le_one, ?_, zero_lt_one, ?_⟩
  · rw [isPowerBudgetFeasible_iff]
    refine ⟨fun _ ↦ ⟨zero_le_one, le_rfl⟩, fun g ↦ ?_⟩
    rw [sum_two_of_eq (rfl : sys.L = 2)]
    change (32 : ℝ) ≤ (1 / (2 * 4)) * ((128 : ℝ) * 1 * 1 + 128 * 1 * 1)
    norm_num
  · intro g g' hlt
    obtain ⟨hg0, hg1⟩ := pair_eq_zero_one (rfl : sys.Nu = 2) hlt
    rw [hg0, hg1]
    erw [(noiseFour_inv_jaccard _).1, (noiseFour_inv_jaccard _).2]
    norm_num

/-! ### 5. Omitted `+ 3` Shift in SCA Denominators (`Eqs. (41), (45), (46)`) -/

/-- Counterexample on `errataSymmetricSystem` (`M = 128, N_u = 2, L = 2, N_t = 2, σ^2 = 1`,
`p_max = 1, ε = 128`): `(pPrev = fun _ ↦ 1, lamPrev = 1)` is `𝒪𝒫_2`-feasible, and at
`(p = fun _ ↦ 1, lam = 3/2)` the unshifted tangent constraint (dropping `+ 3` in the denominator)
is satisfied whereas `¬ IsOP2Feasible` because `J_{0,1}^{-1} = 1 < 3/2`. -/
theorem erratum_eqs41_45_46_missing_plus_three :
    let p0 : Fin errataSymmetricSystem.Nu → ℝ := fun _ ↦ 1
    let g0 : Fin errataSymmetricSystem.Nu := ⟨0, errataSymmetricSystem.hNu⟩
    let g1 : Fin errataSymmetricSystem.Nu := ⟨1, by decide⟩
    let sys0 := withPowers errataSymmetricSystem p0 fun _ ↦ zero_le_one
    IsOP2Feasible errataSymmetricSystem 1 128 p0 1 ∧
      (∑ l : Fin errataSymmetricSystem.L,
        ((2 * thetaSingle sys0 g0 g1 l / (1 : ℝ)) * thetaSingle sys0 g0 g1 l -
          ((thetaSingle sys0 g0 g1 l) ^ 2 / (1 : ℝ) ^ 2) * (3 / 2 : ℝ))) ≥
        (p0 g0 * p0 g1 / 4) * (p0 g0 / p0 g0 + p0 g1 / p0 g1) ^ 2 *
            (∑ l : Fin errataSymmetricSystem.L,
              (errataSymmetricSystem.M : ℝ) ^ 2 *
                errataSymmetricSystem.β g0 l * errataSymmetricSystem.β g1 l) +
          ∑ l : Fin errataSymmetricSystem.L, errataSymmetricSystem.σSq *
            ((errataSymmetricSystem.M : ℝ) * errataSymmetricSystem.β g0 l * p0 g0 +
              (errataSymmetricSystem.M : ℝ) * errataSymmetricSystem.β g1 l * p0 g1 +
              errataSymmetricSystem.σSq) ∧
      ¬ IsOP2Feasible errataSymmetricSystem 1 128 p0 (3 / 2) := by
  dsimp only
  refine ⟨symmetric_op2_feasible, ?_, ?_⟩
  · have hth : ∀ l : Fin errataSymmetricSystem.L,
        thetaSingle (withPowers errataSymmetricSystem (fun _ ↦ 1) fun _ ↦ zero_le_one)
          ⟨0, errataSymmetricSystem.hNu⟩ ⟨1, by decide⟩ l = 258 := by
      intro l
      erw [thetaSingle_def]
      change (128 : ℝ) * 1 * 1 + 128 * 1 * 1 + 2 * 1 = 258
      norm_num
    rw [sum_two_of_eq (rfl : errataSymmetricSystem.L = 2),
      sum_two_of_eq (rfl : errataSymmetricSystem.L = 2),
      sum_two_of_eq (rfl : errataSymmetricSystem.L = 2)]
    erw [hth, hth]
    dsimp [errataSymmetricSystem]
    norm_num
  · intro hfeas
    obtain ⟨hp', _, _, hjac⟩ :=
      (isOP2Feasible_iff errataSymmetricSystem 1 128 (fun _ ↦ 1) (3 / 2)).mp hfeas
    have hle := (hjac ⟨0, errataSymmetricSystem.hNu⟩ ⟨1, by decide⟩ (by decide)).1
    erw [(symmetric_inv_jaccard hp').1] at hle
    linarith

/-! ### 6. Printed `σ` vs `σ^2` in `Eqs. (42), (44)–(46)` and `"lower bound"` Wording -/

/-- Counterexample on `errataNoiseFourSystem` (`M = 128, N_u = 2, L = 2, N_t = 2, σ^2 = 4`,
`σ = 2, p_max = 1, ε = 32`): `(pPrev = fun _ ↦ 1, lamPrev = 1)` is `𝒪𝒫_2`-feasible, and at
`(p = fun _ ↦ 1, lam = 21/20)` the shifted LHS (`34412.4`) exceeds the printed `σ` RHS (`33800`)
while falling below the true `σ^2` RHS (`34848`), so the printed `σ` constraint admits a point
violating `IsOP2Feasible`. Moreover, at `p = (1, 2)`, the weighted AM-GM expression is strictly
greater than `p_0 p_1` (an upper bound, not a lower bound). -/
theorem erratum_eqs42_44_45_46_sigma_exponent :
    let sys := errataNoiseFourSystem
    let p0 : Fin sys.Nu → ℝ := fun _ ↦ 1
    let g0 : Fin sys.Nu := ⟨0, sys.hNu⟩
    let g1 : Fin sys.Nu := ⟨1, by decide⟩
    let hp0 : ∀ g, 0 ≤ p0 g := fun _ ↦ zero_le_one
    let sys0 := withPowers sys p0 hp0
    let σ : ℝ := Real.sqrt sys.σSq
    IsOP2Feasible sys 1 32 p0 1 ∧
      (∑ l : Fin sys.L,
        ((2 * thetaSingle sys0 g0 g1 l / (1 + 3 : ℝ)) * thetaSingle sys0 g0 g1 l -
          ((thetaSingle sys0 g0 g1 l) ^ 2 / (1 + 3 : ℝ) ^ 2) * (21 / 20 + 3 : ℝ))) ≥
        (p0 g0 * p0 g1 / 4) * (p0 g0 / p0 g0 + p0 g1 / p0 g1) ^ 2 *
            (∑ l : Fin sys.L, (sys.M : ℝ) ^ 2 * sys.β g0 l * sys.β g1 l) +
          ∑ l : Fin sys.L, σ *
            ((sys.M : ℝ) * sys.β g0 l * p0 g0 + (sys.M : ℝ) * sys.β g1 l * p0 g1 + σ) ∧
      ¬ IsOP2Feasible sys 1 32 p0 (21 / 20) ∧
      (1 : ℝ) * 2 < (1 * 1 / 4 : ℝ) * (1 / 1 + 2 / 1) ^ 2 := by
  dsimp only
  refine ⟨noiseFour_op2_feasible, ?_, ?_, by norm_num⟩
  · let sys := errataNoiseFourSystem
    let p0 : Fin sys.Nu → ℝ := fun _ ↦ 1
    let g0 : Fin sys.Nu := ⟨0, sys.hNu⟩
    let g1 : Fin sys.Nu := ⟨1, by decide⟩
    have hσ : Real.sqrt sys.σSq = 2 := by
      rw [show sys.σSq = (2 : ℝ) ^ 2 by dsimp [sys, errataNoiseFourSystem]; norm_num]
      exact Real.sqrt_sq (by norm_num)
    have hth : ∀ l : Fin sys.L,
        thetaSingle (withPowers sys p0 fun _ ↦ zero_le_one) g0 g1 l = 264 := by
      intro l
      erw [thetaSingle_def]
      change (128 : ℝ) * 1 * 1 + 128 * 1 * 1 + 2 * 4 = 264
      norm_num
    rw [hσ, sum_two_of_eq (rfl : sys.L = 2), sum_two_of_eq (rfl : sys.L = 2),
      sum_two_of_eq (rfl : sys.L = 2), hth, hth]
    dsimp [errataNoiseFourSystem]
    norm_num
  · intro hfeas
    obtain ⟨hp', _, _, hjac⟩ :=
      (isOP2Feasible_iff errataNoiseFourSystem 1 32 (fun _ ↦ 1) (21 / 20)).mp hfeas
    have hle := (hjac ⟨0, errataNoiseFourSystem.hNu⟩ ⟨1, by decide⟩ (by decide)).1
    erw [(noiseFour_inv_jaccard hp').1] at hle
    linarith

/-! ### 7. Missing Factor `2` in `θ^{(2,κ)}` and Missing Self-Term in `Eq. (46)` -/

/-- Counterexample on `errataAntiCorrelatedSystem` (`M = 128, N_u = 2, L = 2, N_t = 2, σ^2 = 1`,
`p_max = 1, ε = 128, α = 1`): `(pPrev = fun _ ↦ 1, lamPrev = 1)` is `𝒪𝒫_2`-feasible, and at
`(p = fun _ ↦ 1, lam = 2)` — even after restoring `+ 3` and `σ^2` — using the unscaled
`θ^{(2,κ)} = M β_{g,ℓ} p_g + M β_{g',ℓ} p_{g'} + 2 σ^2` and omitting `(p_{g'})^2 ∑ M^2 β_{g',ℓ}^2`
accepts `(fun _ ↦ 1, 2)` (`24961.5 ≥ 14850`), whereas `(J_{0,1}^{(2)})^{-1} = 58753 / 33153 < 2`
so `¬ IsOP2Feasible`. -/
theorem erratum_eqs46_47_48_pair_theta_and_self_term :
    let sys := errataAntiCorrelatedSystem
    let p0 : Fin sys.Nu → ℝ := fun _ ↦ 1
    let g0 : Fin sys.Nu := ⟨0, sys.hNu⟩
    let g1 : Fin sys.Nu := ⟨1, by decide⟩
    let hp0 : ∀ g, 0 ≤ p0 g := fun _ ↦ zero_le_one
    let sys0 := withPowers sys p0 hp0
    let printedTheta2 : Fin sys.L → ℝ := fun l ↦
      (sys.M : ℝ) * sys.β g0 l * p0 g0 + (sys.M : ℝ) * sys.β g1 l * p0 g1 + 2 * sys.σSq
    IsOP2Feasible sys 1 128 p0 1 ∧
      printedTheta2 ⟨0, sys.hL⟩ ≠ thetaPair sys0 g0 g1 ⟨0, sys.hL⟩ ∧
      (∑ l : Fin sys.L,
        ((2 * printedTheta2 l / (1 + 3 : ℝ)) * printedTheta2 l -
          ((printedTheta2 l) ^ 2 / (1 + 3 : ℝ) ^ 2) * (2 + 3 : ℝ))) ≥
        (p0 g0 * p0 g1 / 4) * (p0 g0 / p0 g0 + p0 g1 / p0 g1) ^ 2 *
            (∑ l : Fin sys.L, (sys.M : ℝ) ^ 2 * sys.β g0 l * sys.β g1 l) +
          ∑ l : Fin sys.L, sys.σSq *
            ((sys.M : ℝ) * sys.β g0 l * p0 g0 + (sys.M : ℝ) * sys.β g1 l * p0 g1 + sys.σSq) ∧
      ¬ IsOP2Feasible sys 1 128 p0 2 := by
  dsimp only
  let sys := errataAntiCorrelatedSystem
  let p0 : Fin sys.Nu → ℝ := fun _ ↦ 1
  let g0 : Fin sys.Nu := ⟨0, sys.hNu⟩
  let g1 : Fin sys.Nu := ⟨1, by decide⟩
  let l0 : Fin sys.L := ⟨0, sys.hL⟩
  let l1 : Fin sys.L := ⟨1, by decide⟩
  have hj1_any : ∀ hp : ∀ g, 0 ≤ p0 g,
      (jaccardSingle (withPowers sys p0 hp) g0 g1)⁻¹ = 4921 / 825 := by
    intro hp
    have hs00 : singleEdBinPower (withPowers sys p0 hp) g0 l0 = 225 := by
      erw [singleEdBinPower_def]; change (128 : ℝ) * (7 / 4) * 1 + 1 = 225; norm_num
    have hs01 : singleEdBinPower (withPowers sys p0 hp) g0 l1 = 33 := by
      erw [singleEdBinPower_def]; change (128 : ℝ) * (1 / 4) * 1 + 1 = 33; norm_num
    have hs10 : singleEdBinPower (withPowers sys p0 hp) g1 l0 = 33 := by
      erw [singleEdBinPower_def]; change (128 : ℝ) * (1 / 4) * 1 + 1 = 33; norm_num
    have hs11 : singleEdBinPower (withPowers sys p0 hp) g1 l1 = 225 := by
      erw [singleEdBinPower_def]; change (128 : ℝ) * (7 / 4) * 1 + 1 = 225; norm_num
    erw [jaccardSingle_eq_sum (withPowers sys p0 hp) g0 g1, inv_div]
    rw [sum_two_of_eq (rfl : (withPowers sys p0 hp).L = 2),
      sum_two_of_eq (rfl : (withPowers sys p0 hp).L = 2),
      sum_two_of_eq (rfl : (withPowers sys p0 hp).L = 2)]
    erw [hs00, hs01, hs10, hs11]
    norm_num
  have hj2_any : ∀ hp : ∀ g, 0 ≤ p0 g,
      (jaccardPair (withPowers sys p0 hp) g0 g1)⁻¹ = 58753 / 33153 := by
    intro hp
    have hs10 : singleEdBinPower (withPowers sys p0 hp) g1 l0 = 33 := by
      erw [singleEdBinPower_def]; change (128 : ℝ) * (1 / 4) * 1 + 1 = 33; norm_num
    have hs11 : singleEdBinPower (withPowers sys p0 hp) g1 l1 = 225 := by
      erw [singleEdBinPower_def]; change (128 : ℝ) * (7 / 4) * 1 + 1 = 225; norm_num
    have hp_0 : pairEdBinPower (withPowers sys p0 hp) g0 g1 l0 = 257 := by
      erw [pairEdBinPower_def]
      change (128 : ℝ) * (7 / 4) * 1 + 128 * (1 / 4) * 1 + 1 = 257
      norm_num
    have hp_1 : pairEdBinPower (withPowers sys p0 hp) g0 g1 l1 = 257 := by
      erw [pairEdBinPower_def]
      change (128 : ℝ) * (1 / 4) * 1 + 128 * (7 / 4) * 1 + 1 = 257
      norm_num
    erw [jaccardPair_eq_sum (withPowers sys p0 hp) g0 g1, inv_div]
    rw [sum_two_of_eq (rfl : (withPowers sys p0 hp).L = 2),
      sum_two_of_eq (rfl : (withPowers sys p0 hp).L = 2),
      sum_two_of_eq (rfl : (withPowers sys p0 hp).L = 2)]
    erw [hp_0, hp_1, hs10, hs11]
    norm_num
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [isOP2Feasible_iff]
    refine ⟨fun _ ↦ zero_le_one, ?_, zero_lt_one, ?_⟩
    · rw [isPowerBudgetFeasible_iff]
      refine ⟨fun _ ↦ ⟨zero_le_one, le_rfl⟩, fun g ↦ ?_⟩
      rw [sum_two_of_eq (rfl : sys.L = 2)]
      fin_cases g
      · change (128 : ℝ) ≤ (1 / (2 * 1)) * ((128 : ℝ) * (7 / 4) * 1 + 128 * (1 / 4) * 1)
        norm_num
      · change (128 : ℝ) ≤ (1 / (2 * 1)) * ((128 : ℝ) * (1 / 4) * 1 + 128 * (7 / 4) * 1)
        norm_num
    · intro g g' hlt
      obtain ⟨hg0, hg1⟩ := pair_eq_zero_one (rfl : sys.Nu = 2) hlt
      rw [hg0, hg1, hj1_any _, hj2_any _]
      norm_num
  · erw [thetaPair_def]
    change (128 : ℝ) * (7 / 4) * 1 + 128 * (1 / 4) * 1 + 2 * 1 ≠
      128 * (7 / 4) * 1 + 2 * 128 * (1 / 4) * 1 + 2 * 1
    norm_num
  · rw [sum_two_of_eq (rfl : sys.L = 2), sum_two_of_eq (rfl : sys.L = 2),
      sum_two_of_eq (rfl : sys.L = 2)]
    change ((2 * ((128 : ℝ) * (7 / 4) * 1 + 128 * (1 / 4) * 1 + 2 * 1) / (1 + 3)) *
          (128 * (7 / 4) * 1 + 128 * (1 / 4) * 1 + 2 * 1) -
        ((128 * (7 / 4) * 1 + 128 * (1 / 4) * 1 + 2 * 1) ^ 2 / (1 + 3) ^ 2) * (2 + 3)) +
      ((2 * (128 * (1 / 4) * 1 + 128 * (7 / 4) * 1 + 2 * 1) / (1 + 3)) *
          (128 * (1 / 4) * 1 + 128 * (7 / 4) * 1 + 2 * 1) -
        ((128 * (1 / 4) * 1 + 128 * (7 / 4) * 1 + 2 * 1) ^ 2 / (1 + 3) ^ 2) * (2 + 3)) ≥
      ((1 : ℝ) * 1 / 4) * (1 / 1 + 1 / 1) ^ 2 *
          (128 ^ 2 * (7 / 4) * (1 / 4) + 128 ^ 2 * (1 / 4) * (7 / 4)) +
        (1 * (128 * (7 / 4) * 1 + 128 * (1 / 4) * 1 + 1) +
          1 * (128 * (1 / 4) * 1 + 128 * (7 / 4) * 1 + 1))
    norm_num
  · intro hfeas
    obtain ⟨hp', _, _, hjac⟩ := (isOP2Feasible_iff sys 1 128 p0 2).mp hfeas
    have hle := (hjac g0 g1 (by decide)).2
    rw [hj2_any hp'] at hle
    linarith

/-! ### 8. Optimal Solution of `𝒪𝒫_3^(κ)` for `α > 1` Violating `𝒪𝒫_2` (`Remark 1`) -/

/-- Counterexample on `errataAntiCorrelatedSystem` with strictly positive SNR threshold `ε = 128`,
power budget `p_max = 1`, feasible previous iterate `(pPrev = fun _ ↦ 1, lamPrev = 1)`, and scaling
factor `α = 2 > 1`:
1. `(pPrev, lamPrev)` is feasible for `𝒪𝒫_2`;
2. `(fun _ ↦ 1, 5945 / 1849)` is the unique optimal solution of `𝒪𝒫_3^(κ)` at `α = 2`;
3. every optimal solution `(pStar, lamStar)` of `𝒪𝒫_3^(κ)` at `α = 2` violates `IsOP2Feasible`. -/
theorem erratum_remark1_optimal_solution_infeasible :
    let sys := errataAntiCorrelatedSystem
    let p0 : Fin sys.Nu → ℝ := fun _ ↦ 1
    let lamOpt : ℝ := 5945 / 1849
    IsOP2Feasible sys 1 128 p0 1 ∧
      IsOP3Feasible sys 1 128 2 p0 1 p0 lamOpt ∧
      (∀ p' lam', IsOP3Feasible sys 1 128 2 p0 1 p' lam' → p' = p0 ∧ lam' ≤ lamOpt) ∧
      (∀ pStar lamStar,
        IsOP3Feasible sys 1 128 2 p0 1 pStar lamStar →
        (∀ p' lam', IsOP3Feasible sys 1 128 2 p0 1 p' lam' → lam' ≤ lamStar) →
        ¬ IsOP2Feasible sys 1 128 pStar lamStar) := by
  dsimp only
  let sys := errataAntiCorrelatedSystem
  let p0 : Fin sys.Nu → ℝ := fun _ ↦ 1
  let lamOpt : ℝ := 5945 / 1849
  let g0 : Fin sys.Nu := ⟨0, sys.hNu⟩
  let g1 : Fin sys.Nu := ⟨1, by decide⟩
  let l0 : Fin sys.L := ⟨0, sys.hL⟩
  let l1 : Fin sys.L := ⟨1, by decide⟩
  have hp0 : ∀ g, 0 ≤ p0 g := fun _ ↦ zero_le_one
  have hp0_pos : ∀ g, 0 < p0 g := fun _ ↦ zero_lt_one
  have hprev_op2 : IsOP2Feasible sys 1 128 p0 1 :=
    erratum_eqs46_47_48_pair_theta_and_self_term.1
  have hth1_0 : ∀ hp : ∀ g, 0 ≤ p0 g,
      thetaSingle (withPowers sys p0 hp) g0 g1 l0 = 258 := by
    intro hp
    erw [thetaSingle_def]
    change (128 : ℝ) * (7 / 4) * 1 + 128 * (1 / 4) * 1 + 2 * 1 = 258
    norm_num
  have hth1_1 : ∀ hp : ∀ g, 0 ≤ p0 g,
      thetaSingle (withPowers sys p0 hp) g0 g1 l1 = 258 := by
    intro hp
    erw [thetaSingle_def]
    change (128 : ℝ) * (1 / 4) * 1 + 128 * (7 / 4) * 1 + 2 * 1 = 258
    norm_num
  have hth2_0 : ∀ hp : ∀ g, 0 ≤ p0 g,
      thetaPair (withPowers sys p0 hp) g0 g1 l0 = 290 := by
    intro hp
    erw [thetaPair_def]
    change (128 : ℝ) * (7 / 4) * 1 + 2 * 128 * (1 / 4) * 1 + 2 * 1 = 290
    norm_num
  have hth2_1 : ∀ hp : ∀ g, 0 ≤ p0 g,
      thetaPair (withPowers sys p0 hp) g0 g1 l1 = 482 := by
    intro hp
    erw [thetaPair_def]
    change (128 : ℝ) * (1 / 4) * 1 + 2 * 128 * (7 / 4) * 1 + 2 * 1 = 482
    norm_num
  have hj2_any : ∀ hp : ∀ g, 0 ≤ p0 g,
      (jaccardPair (withPowers sys p0 hp) g0 g1)⁻¹ = 58753 / 33153 := by
    intro hp
    have hs10 : singleEdBinPower (withPowers sys p0 hp) g1 l0 = 33 := by
      erw [singleEdBinPower_def]; change (128 : ℝ) * (1 / 4) * 1 + 1 = 33; norm_num
    have hs11 : singleEdBinPower (withPowers sys p0 hp) g1 l1 = 225 := by
      erw [singleEdBinPower_def]; change (128 : ℝ) * (7 / 4) * 1 + 1 = 225; norm_num
    have hp_0 : pairEdBinPower (withPowers sys p0 hp) g0 g1 l0 = 257 := by
      erw [pairEdBinPower_def]
      change (128 : ℝ) * (7 / 4) * 1 + 128 * (1 / 4) * 1 + 1 = 257
      norm_num
    have hp_1 : pairEdBinPower (withPowers sys p0 hp) g0 g1 l1 = 257 := by
      erw [pairEdBinPower_def]
      change (128 : ℝ) * (1 / 4) * 1 + 128 * (7 / 4) * 1 + 1 = 257
      norm_num
    erw [jaccardPair_eq_sum (withPowers sys p0 hp) g0 g1, inv_div]
    rw [sum_two_of_eq (rfl : (withPowers sys p0 hp).L = 2),
      sum_two_of_eq (rfl : (withPowers sys p0 hp).L = 2),
      sum_two_of_eq (rfl : (withPowers sys p0 hp).L = 2)]
    erw [hp_0, hp_1, hs10, hs11]
    norm_num
  have hbud_unique : ∀ p' : Fin sys.Nu → ℝ, IsPowerBudgetFeasible sys 1 128 p' → p' = p0 := by
    intro p' hbud
    rw [isPowerBudgetFeasible_iff] at hbud
    funext g
    have hupper : p' g ≤ 1 := (hbud.1 g).2
    have hsnr := hbud.2 g
    rw [sum_two_of_eq (rfl : sys.L = 2)] at hsnr
    fin_cases g
    · change (128 : ℝ) ≤ (1 / (2 * 1)) *
        (128 * (7 / 4) * p' ⟨0, by decide⟩ + 128 * (1 / 4) * p' ⟨0, by decide⟩) at hsnr
      linarith [hupper, hsnr]
    · change (128 : ℝ) ≤ (1 / (2 * 1)) *
        (128 * (1 / 4) * p' ⟨1, by decide⟩ + 128 * (7 / 4) * p' ⟨1, by decide⟩) at hsnr
      linarith [hupper, hsnr]
  have hop3_opt : IsOP3Feasible sys 1 128 2 p0 1 p0 lamOpt := by
    rw [isOP3Feasible_iff]
    have hbud0 : IsPowerBudgetFeasible sys 1 128 p0 := by
      obtain ⟨_, hb, _, _⟩ := (isOP2Feasible_iff sys 1 128 p0 1).mp hprev_op2
      exact hb
    refine ⟨hp0, hp0, hp0_pos, zero_lt_one, hbud0, by norm_num [lamOpt], ?_⟩
    intro g g' hlt
    obtain ⟨hg0, hg1⟩ := pair_eq_zero_one (rfl : sys.Nu = 2) hlt
    rw [hg0, hg1]
    dsimp only [g0, g1]
    constructor
    · rw [sum_two_of_eq (rfl : sys.L = 2), sum_two_of_eq (rfl : sys.L = 2),
        sum_two_of_eq (rfl : sys.L = 2)]
      erw [hth1_0 hp0, hth1_1 hp0]
      change ((2 * (258 : ℝ) / (1 + 3)) * 258 - (258 ^ 2 / (1 + 3) ^ 2) * (lamOpt + 3)) +
          ((2 * 258 / (1 + 3)) * 258 - (258 ^ 2 / (1 + 3) ^ 2) * (lamOpt + 3)) ≥
        ((1 : ℝ) * 1 / 4) * (1 / 1 + 1 / 1) ^ 2 *
            (128 ^ 2 * (7 / 4) * (1 / 4) + 128 ^ 2 * (1 / 4) * (7 / 4)) +
          (1 * (128 * (7 / 4) * 1 + 128 * (1 / 4) * 1 + 1) +
            1 * (128 * (1 / 4) * 1 + 128 * (7 / 4) * 1 + 1))
      norm_num [lamOpt]
    · rw [sum_two_of_eq (rfl : sys.L = 2), sum_two_of_eq (rfl : sys.L = 2),
        sum_two_of_eq (rfl : sys.L = 2), sum_two_of_eq (rfl : sys.L = 2)]
      erw [hth2_0 hp0, hth2_1 hp0]
      change ((2 * (2 * (290 : ℝ)) / (1 + 3)) * (2 * 290) -
            ((2 * 290) ^ 2 / (1 + 3) ^ 2) * (lamOpt + 3)) +
          ((2 * (2 * 482) / (1 + 3)) * (2 * 482) -
            ((2 * 482) ^ 2 / (1 + 3) ^ 2) * (lamOpt + 3)) ≥
        ((1 : ℝ) * 1 / 4) * (1 / 1 + 1 / 1) ^ 2 *
            (128 ^ 2 * (7 / 4) * (1 / 4) + 128 ^ 2 * (1 / 4) * (7 / 4)) +
          1 ^ 2 * (128 ^ 2 * (1 / 4) ^ 2 + 128 ^ 2 * (7 / 4) ^ 2) +
          (1 * (128 * (7 / 4) * 1 + 2 * 128 * (1 / 4) * 1 + 1) +
            1 * (128 * (1 / 4) * 1 + 2 * 128 * (7 / 4) * 1 + 1))
      norm_num [lamOpt]
  have hmax : ∀ p' lam', IsOP3Feasible sys 1 128 2 p0 1 p' lam' → p' = p0 ∧ lam' ≤ lamOpt := by
    intro p' lam' hfeas
    obtain ⟨hp', hpPrev', _, _, hbud, _, hcon⟩ :=
      (isOP3Feasible_iff sys 1 128 2 p0 1 p' lam').mp hfeas
    have hp_eq : p' = p0 := hbud_unique p' hbud
    subst hp_eq
    refine ⟨rfl, ?_⟩
    have hc1 := (hcon g0 g1 (by decide)).1
    rw [sum_two_of_eq (rfl : sys.L = 2), sum_two_of_eq (rfl : sys.L = 2),
      sum_two_of_eq (rfl : sys.L = 2)] at hc1
    erw [hth1_0 hpPrev', hth1_1 hpPrev'] at hc1
    change ((2 * (258 : ℝ) / (1 + 3)) * 258 - (258 ^ 2 / (1 + 3) ^ 2) * (lam' + 3)) +
        ((2 * 258 / (1 + 3)) * 258 - (258 ^ 2 / (1 + 3) ^ 2) * (lam' + 3)) ≥
      ((1 : ℝ) * 1 / 4) * (1 / 1 + 1 / 1) ^ 2 *
          (128 ^ 2 * (7 / 4) * (1 / 4) + 128 ^ 2 * (1 / 4) * (7 / 4)) +
        (1 * (128 * (7 / 4) * 1 + 128 * (1 / 4) * 1 + 1) +
          1 * (128 * (1 / 4) * 1 + 128 * (7 / 4) * 1 + 1)) at hc1
    dsimp [lamOpt]
    linarith
  refine ⟨hprev_op2, hop3_opt, hmax, ?_⟩
  intro pStar lamStar hfeasStar hoptStar hop2Star
  obtain ⟨rfl, hle1⟩ := hmax pStar lamStar hfeasStar
  have hle2 : lamOpt ≤ lamStar := hoptStar p0 lamOpt hop3_opt
  have hlam_eq : lamStar = lamOpt := le_antisymm hle1 hle2
  subst hlam_eq
  obtain ⟨hp', _, _, hjac⟩ := (isOP2Feasible_iff sys 1 128 p0 lamOpt).mp hop2Star
  have hpair_le := (hjac g0 g1 (by decide)).2
  rw [hj2_any hp'] at hpair_le
  dsimp [lamOpt] at hpair_le
  linarith

end Papers.arxiv_2111_10022
