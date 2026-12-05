module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Lulu Fang, Lei Shang, Min Wu, "On upper and
   lower fast Knintchine spectra of continued fractions", arXiv:2110.00787,
   https://arxiv.org/abs/2110.00787. Original paper copyright (c) 2021 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2110_00787.Defs
public import Papers.arxiv_2110_00787.ProdSpectrum
public import Papers.arxiv_2110_00787.Examples
public import Papers.arxiv_2110_00787.UpperSpectrum
public import Papers.arxiv_2110_00787.LowerSpectrum

import PaperLib.Algebra.ContinuedFractions.FastKhintchine

/-!
# Main Theorems and Spectrum Examples for Fast Khintchine Spectra

Assembles the headline Hausdorff dimension theorems and spectrum separation results for
`arXiv:2110.00787` (*On upper and lower fast Knintchine spectra of continued fractions* by
Lulu Fang, Lei Shang, and Min Wu) under standard Lean axioms:

* `Papers.arxiv_2110_00787.dimH_fastKhintchineSet`: the fast Khintchine spectrum formula
  $\dim_{\mathrm{H}} E(\psi) = (1 + \beta)^{-1}$ for non-decreasing $\psi$.
* `Papers.arxiv_2110_00787.fastKhintchineSet_eq_inter`:
  $E(\psi) = \overline{E}(\psi) \cap \underline{E}(\psi)$.
* `Papers.arxiv_2110_00787.upper_and_lower_fastKhintchine_spectra`: the combined upper and lower
  fast Khintchine spectra $\dim_{\mathrm{H}} \overline{E}(\psi) = (b + 1)^{-1}$ and
  $\dim_{\mathrm{H}} \underline{E}(\psi) = (B + 1)^{-1}$ without monotonicity assumptions.
* `Papers.arxiv_2110_00787.growthRates_ordered`: $b \le B \le \beta$.
* `Papers.arxiv_2110_00787.dimH_upperFastKhintchineSet_rpow`,
  `Papers.arxiv_2110_00787.dimH_lowerFastKhintchineSet_rpow`,
  `Papers.arxiv_2110_00787.dimH_fastKhintchineSet_rpow`: polynomial spectra $\psi(n) = n^p$
  ($p > 1$), all equal to $1 / 2$.
* `Papers.arxiv_2110_00787.separationSeq_spectra`: concrete non-decreasing sequence with
  $b = 3$, $B = 4$, $\beta = 15$, giving $\dim_{\mathrm{H}} \overline{E}(\psi) = 1 / 4$,
  $\dim_{\mathrm{H}} \underline{E}(\psi) = 1 / 5$, and $\dim_{\mathrm{H}} E(\psi) = 1 / 16$.
-/

public section

open Filter GenContFract MeasureTheory Set
open scoped ENNReal NNReal Topology

namespace Papers.arxiv_2110_00787

section HeadlineSpectra

/-- Fast Khintchine Hausdorff dimension formula for a positive non-decreasing sequence `ψ` with
`ψ n / n → ∞`: `dimH (fastKhintchineSet ψ) = (1 + seqRatioGrowthRate ψ)⁻¹`. -/
theorem dimH_fastKhintchineSet {ψ : ℕ → ℝ}
    (hpos : ∀ n : ℕ, 1 ≤ n → 0 < ψ n)
    (hmono : ∀ m n : ℕ, 1 ≤ m → m ≤ n → ψ m ≤ ψ n)
    (hdiv : Tendsto (fun n : ℕ ↦ ψ n / n) atTop atTop) :
    dimH (fastKhintchineSet ψ) = (1 + seqRatioGrowthRate ψ)⁻¹ := by
  rw [fastKhintchineSet_def, seqRatioGrowthRate_def]
  exact GenContFract.dimH_fastKhintchineSet hpos hmono hdiv

/-- The fast Khintchine level set is the intersection of the upper and lower fast Khintchine
sets: $E(\psi) = \overline{E}(\psi) \cap \underline{E}(\psi)$. -/
theorem fastKhintchineSet_eq_inter (ψ : ℕ → ℝ) :
    fastKhintchineSet ψ = upperFastKhintchineSet ψ ∩ lowerFastKhintchineSet ψ := by
  ext x
  simp only [mem_fastKhintchineSet_iff, mem_inter_iff, mem_upperFastKhintchineSet_iff,
    mem_lowerFastKhintchineSet_iff]
  constructor
  · rintro ⟨hx, htend⟩
    have hereal :
        Tendsto
          (fun n : ℕ ↦ (((∑ k ∈ Finset.Icc 1 n, Real.log (cfDigit x k)) / ψ n : ℝ) : EReal))
          atTop (𝓝 ((1 : ℝ) : EReal)) :=
      EReal.tendsto_coe.mpr htend
    exact ⟨⟨hx, hereal.limsup_eq⟩, ⟨hx, hereal.liminf_eq⟩⟩
  · rintro ⟨⟨hx, hsup⟩, ⟨_, hinf⟩⟩
    refine ⟨hx, EReal.tendsto_coe.mp ?_⟩
    exact tendsto_of_le_liminf_of_limsup_le (hinf ▸ le_rfl) (hsup ▸ le_rfl)

/-- Combined upper and lower fast Khintchine spectra theorem: for any sequence `ψ : ℕ → ℝ`
that is positive on `n ≥ 1` and satisfies `ψ n / n → ∞`,
`dimH (upperFastKhintchineSet ψ) = (lowerGrowthRate ψ + 1)⁻¹` and
`dimH (lowerFastKhintchineSet ψ) = (upperGrowthRate ψ + 1)⁻¹`. -/
theorem upper_and_lower_fastKhintchine_spectra {ψ : ℕ → ℝ}
    (hpos : ∀ n : ℕ, 1 ≤ n → 0 < ψ n)
    (hdiv : Tendsto (fun n : ℕ ↦ ψ n / n) atTop atTop) :
    dimH (upperFastKhintchineSet ψ) = (lowerGrowthRate ψ + 1)⁻¹ ∧
      dimH (lowerFastKhintchineSet ψ) = (upperGrowthRate ψ + 1)⁻¹ :=
  ⟨dimH_upperFastKhintchineSet hpos hdiv, dimH_lowerFastKhintchineSet hpos hdiv⟩

/-- General ordering `b ≤ B ≤ β` of the lower exponential, upper exponential, and
consecutive-ratio growth rates for positive sequences on `n ≥ 1`. -/
theorem growthRates_ordered {ψ : ℕ → ℝ} (hpos : ∀ n : ℕ, 1 ≤ n → 0 < ψ n) :
    lowerGrowthRate ψ ≤ upperGrowthRate ψ ∧ upperGrowthRate ψ ≤ seqRatioGrowthRate ψ :=
  ⟨lowerGrowthRate_le_upperGrowthRate ψ, upperGrowthRate_le_seqRatioGrowthRate hpos⟩

end HeadlineSpectra

section PolynomialAndSeparationExamples

/-- For the polynomial function `ψ(n) = n ^ p` with `p > 1`, the upper fast Khintchine
spectrum equals `1 / 2`. -/
theorem dimH_upperFastKhintchineSet_rpow {p : ℝ} (hp : 1 < p) :
    dimH (upperFastKhintchineSet (fun n : ℕ ↦ (n : ℝ) ^ p)) = 1 / 2 := by
  rw [dimH_upperFastKhintchineSet (polyGrowth_pos (p := p)) (polyGrowth_div_nat_tendsto hp),
    lowerGrowthRate_rpow]
  norm_num

/-- For the polynomial function `ψ(n) = n ^ p` with `p > 1`, the lower fast Khintchine
spectrum equals `1 / 2`. -/
theorem dimH_lowerFastKhintchineSet_rpow {p : ℝ} (hp : 1 < p) :
    dimH (lowerFastKhintchineSet (fun n : ℕ ↦ (n : ℝ) ^ p)) = 1 / 2 := by
  rw [dimH_lowerFastKhintchineSet (polyGrowth_pos (p := p)) (polyGrowth_div_nat_tendsto hp),
    upperGrowthRate_rpow]
  norm_num

/-- For the polynomial function `ψ(n) = n ^ p` with `p > 1`, the fast Khintchine spectrum
equals `1 / 2`. -/
theorem dimH_fastKhintchineSet_rpow {p : ℝ} (hp : 1 < p) :
    dimH (fastKhintchineSet (fun n : ℕ ↦ (n : ℝ) ^ p)) = 1 / 2 := by
  rw [dimH_fastKhintchineSet (polyGrowth_pos (p := p)) (fun _ _ ↦ polyGrowth_mono (by linarith))
      (polyGrowth_div_nat_tendsto hp),
    seqRatioGrowthRate_rpow]
  norm_num

/-- Upper fast Khintchine spectrum of `separationSeq` equals `1 / 4`. -/
theorem dimH_upperFastKhintchineSet_separationSeq :
    dimH (upperFastKhintchineSet separationSeq) = 1 / 4 := by
  rw [dimH_upperFastKhintchineSet separationSeq_pos separationSeq_div_nat_tendsto,
    lowerGrowthRate_separationSeq]
  norm_num

/-- Lower fast Khintchine spectrum of `separationSeq` equals `1 / 5`. -/
theorem dimH_lowerFastKhintchineSet_separationSeq :
    dimH (lowerFastKhintchineSet separationSeq) = 1 / 5 := by
  rw [dimH_lowerFastKhintchineSet separationSeq_pos separationSeq_div_nat_tendsto,
    upperGrowthRate_separationSeq]
  norm_num

/-- Fast Khintchine spectrum of `separationSeq` equals `1 / 16`. -/
theorem dimH_fastKhintchineSet_separationSeq :
    dimH (fastKhintchineSet separationSeq) = 1 / 16 := by
  rw [dimH_fastKhintchineSet separationSeq_pos (fun _ _ ↦ separationSeq_mono)
      separationSeq_div_nat_tendsto,
    seqRatioGrowthRate_separationSeq]
  norm_num

/-- Concrete separation witness: `separationSeq` satisfies positivity, monotonicity, and
`ψ(n) / n → ∞`, while realizing `b = 3`, `B = 4`, `β = 15`, and distinct Hausdorff dimensions
`1 / 4`, `1 / 5`, and `1 / 16` for $\overline{E}(\psi)$, $\underline{E}(\psi)$, and
$E(\psi)$. -/
theorem separationSeq_spectra :
    ∃ ψ : ℕ → ℝ,
      (∀ n : ℕ, 1 ≤ n → 0 < ψ n) ∧
      (∀ m n : ℕ, 1 ≤ m → m ≤ n → ψ m ≤ ψ n) ∧
      Tendsto (fun n : ℕ ↦ ψ n / n) atTop atTop ∧
      lowerGrowthRate ψ = 3 ∧
      upperGrowthRate ψ = 4 ∧
      seqRatioGrowthRate ψ = 15 ∧
      dimH (upperFastKhintchineSet ψ) = 1 / 4 ∧
      dimH (lowerFastKhintchineSet ψ) = 1 / 5 ∧
      dimH (fastKhintchineSet ψ) = 1 / 16 :=
  ⟨separationSeq, separationSeq_pos, fun _ _ ↦ separationSeq_mono, separationSeq_div_nat_tendsto,
    lowerGrowthRate_separationSeq, upperGrowthRate_separationSeq,
    seqRatioGrowthRate_separationSeq, dimH_upperFastKhintchineSet_separationSeq,
    dimH_lowerFastKhintchineSet_separationSeq, dimH_fastKhintchineSet_separationSeq⟩

end PolynomialAndSeparationExamples

end Papers.arxiv_2110_00787
