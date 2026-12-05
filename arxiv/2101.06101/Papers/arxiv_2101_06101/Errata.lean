module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Dimitrios G. Patsatzis, "On the relation of
   the COVID-19 reproduction number to the explosive timescales: the case of Italy",
   arXiv:2101.06101 (v1), https://arxiv.org/abs/2101.06101. Original paper copyright (c) 2021
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2101_06101.Models
public import Papers.arxiv_2101_06101.NextGenerationMatrix
public import Papers.arxiv_2101_06101.SirdTimescales
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Source Discrepancies and Counterexamples (`arXiv:2101.06101v1`)

Provides compiling formal counterexamples and consistency checks for three discrepancies in
`elsarticle-template.tex`:

1. Section 3 (`Results`, line 224) and Section 3.1 (`ss:SIRD+SEIRD`, line 239) state that
   absence of explosive timescales implies `R_t < 1`. In the SIRD model, absence of explosive
   timescales is equivalent to `β (S - I) / (γ + μ) ≤ 1`, which can hold while
   `R_t^{SIRD} = β / (γ + μ) > 1` once susceptibles `S` have been depleted.
2. Appendix A (`app:Rt`, Eq. `eq:SEInsRD3`, line 433) writes the prefactor denominator as
   `\sigma + \mu` rather than `\sigma + \mu_{TP}` (compare Eq. `eq:Rt`, line 192).
3. Appendix A (`app:Rt`, Eq. `eq:SIDARTHE1`, line 447) writes the first component as
   `-S(\alpha I - \beta D - \gamma A - \delta R)`, violating total-population conservation.

## Main declarations

* `Papers.«arxiv-2101.06101».sird_absence_explosive_not_imp_rt_lt_one`: Counterexample with
  strictly positive SIRD parameters and normalized state `S + I + R + D = 1` where both
  non-zero eigenvalues have negative real part (`Re(λ₁) < 0` and `Re(λ₂) < 0`), yet
  `R_t^{SIRD} = 2 > 1`.
* `Papers.«arxiv-2101.06101».seinsrd_eq_SEInsRD3_discrepancy`: Explicit parameter witness where
  the printed denominator `σ + μ` differs from `seinsrdRt p`.
* `Papers.«arxiv-2101.06101».sidarthe_eq_SIDARTHE1_sign_discrepancy`: Explicit state witness
  showing that the minus-sign variant breaks conservation of total population.

## Source correspondence

* Section 3 (line 224), Section 3.1 (line 239), and Appendix A, Eqs. `eq:SEInsRD3` (line 433)
  and `eq:SIDARTHE1` (line 447) in `elsarticle-template.tex`.
-/

public section

namespace Papers.arxiv_2101_06101

/-- Counterexample to the converse claim in Section 3 (line 224) and Section 3.1 (line 239):
for `β = 2, γ = 1/2, μ = 1/2` and normalized state `(S, I, R, D) = (1/4, 1/8, 1/2, 1/8)`,
both eigenvalues `λ₁, λ₂` have strictly negative real part (no explosive timescales), yet
`R_t^{SIRD} = 2 > 1`. -/
theorem sird_absence_explosive_not_imp_rt_lt_one :
    ∃ (p : SIRDParams) (y : Fin 4 → ℝ),
      p.IsPositive ∧ (∑ i : Fin 4, y i = 1) ∧ (∀ i : Fin 4, 0 < y i) ∧
        (sirdEig₁ p y).re < 0 ∧ (sirdEig₂ p y).re < 0 ∧ 1 < sirdRt p := by
  let p : SIRDParams := ⟨2, 1 / 2, 1 / 2⟩
  let y : Fin 4 → ℝ := ![1 / 4, 1 / 8, 1 / 2, 1 / 8]
  have hp : p.IsPositive := by
    rw [SIRDParams.IsPositive_def]
    dsimp [p]
    norm_num
  have hI : 0 < y 1 := by simp [y]
  have hdiss : (sirdEig₁ p y).re < 0 ∧ (sirdEig₂ p y).re < 0 := by
    rw [sird_dissipative_iff_lt_one hp hI]
    dsimp [p, y]
    norm_num
  refine ⟨p, y, hp, ?_, ?_, hdiss.1, hdiss.2, ?_⟩
  · simp [y, Fin.sum_univ_four]
    norm_num
  · intro i
    fin_cases i <;> simp [y]
  · rw [sirdRt_def]
    dsimp [p]
    norm_num

/-- Verification that the printed denominator `\sigma + \mu` in Eq. `eq:SEInsRD3` (line 433)
differs from the exact NGM spectral radius `seinsrdRt p` (`\sigma / (\sigma + \mu_{TP})`). -/
theorem seinsrd_eq_SEInsRD3_discrepancy :
    let p : SEInsRDParams := ⟨2, 1, 1 / 5, 1 / 7, 1 / 50, 1 / 20, 1 / 10, 0⟩
    seinsrdRt p ≠ (p.σ / (p.σ + p.μN)) *
      ((1 - p.ss) * p.βN / (p.γ + p.μN) + p.ss * p.βS / (p.γ + p.μS)) := by
  intro p
  rw [seinsrdRt_def]
  dsimp [p]
  norm_num

/-- Verification that replacing `+` by `-` in the first component of `sidartheField`
(as printed in Eq. `eq:SIDARTHE1`, line 447) breaks population conservation (`sum ≠ 0`). -/
theorem sidarthe_eq_SIDARTHE1_sign_discrepancy :
    let p : SIDARTHEParams :=
      ⟨1, 1, 1, 1, 1 / 10, 1 / 10, 1 / 10, 1 / 10, 1 / 10, 1 / 10,
       1 / 10, 1 / 10, 1 / 10, 1 / 10, 1 / 10, 1 / 10⟩
    let y : Fin 8 → ℝ := ![1 / 2, 1 / 10, 1 / 10, 1 / 10, 1 / 10, 1 / 20, 1 / 40, 1 / 40]
    (-y 0 * (p.α * y 1 - p.β * y 2 - p.γ * y 3 - p.δ * y 4)) +
      (∑ i : Fin 7, sidartheField p y i.succ) ≠ 0 := by
  intro p y
  simp [Fin.sum_univ_seven, SIDARTHEParams.r₁_def, SIDARTHEParams.r₂_def,
    SIDARTHEParams.r₃_def, SIDARTHEParams.r₄_def, SIDARTHEParams.r₅_def, p, y]
  norm_num

end Papers.arxiv_2101_06101
