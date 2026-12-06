module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Safari Mukeru, "Some applications of the
   Menshov-Rademacher theorem", arXiv:2103.09594, https://arxiv.org/abs/2103.09594, DOI:
   https://doi.org/10.5802/crmath.225. Original paper copyright (c) 2021 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2103_09594.ParticularCases
public import TauCeti.Analysis.Sobolev.Circle.Basic
import Mathlib.Analysis.PSeries
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.MeasureTheory.Function.L2Space

/-!
# Almost-Everywhere Convergence of Trigonometric Series

Formalization of Section 5, part 1 ("Application to a.e. convergence of trigonometric series",
`main.tex:277-295`) of Safari Mukeru, *Some applications of the Menshov–Rademacher theorem*
(`arXiv:2103.09594`), under standard Lean axioms.

## Main declarations

- `Papers.«arxiv-2103.09594».trig_series_ae_convergent_of_weighted_fourier`: `μ`-almost everywhere
  convergence of a trigonometric series under the weighted double-sum condition involving the
  Fourier coefficients of `μ`.
- `Papers.«arxiv-2103.09594».corollary4_trig_series_ae_convergent`: repaired power-decay Fourier
  criterion (Corollary 4 with `0 ≤ b`) for `μ`-almost everywhere convergence of trigonometric
  series.
- `Papers.«arxiv-2103.09594».counterexample_corollary4_neg_b`: erratum counterexample showing
  that dropping `0 ≤ b` from literal Corollary 4 allows an everywhere-divergent trigonometric
  series on `(AddCircle (1 : ℝ), AddCircle.haarAddCircle)`.
- `Papers.«arxiv-2103.09594».fourier_series_ae_convergent_on_support`: `μ`-almost everywhere
  convergence of the Fourier series of `f` on the support `E` of a probability measure `μ`.
- `Papers.«arxiv-2103.09594».sobolev_fourier_series_ae_convergent_of_decay`,
  `Papers.«arxiv-2103.09594».sobolev_fourier_series_ae_convergent_on_support`, and
  `Papers.«arxiv-2103.09594».circleSobolev_fourier_series_ae_convergent_of_decay`: Sobolev `H^p(𝕋)`
  specializations deduced from Corollary 4 by choosing `b ∈ ((1 - α) / 2, p)`.
- `Papers.«arxiv-2103.09594».corollary4_nonvacuous_witness`: explicit non-vacuity witness for
  `corollary4_trig_series_ae_convergent` on `AddCircle.haarAddCircle`.
-/

public section

namespace Papers.arxiv_2103_09594

open scoped BigOperators
open MeasureTheory Filter AddCircle

/-! ### Auxiliary Fourier character and logarithmic-weight helpers -/

private lemma aesm_fourier (μ : Measure (AddCircle (1 : ℝ))) (k : ℤ) :
    AEStronglyMeasurable (fun t : AddCircle (1 : ℝ) ↦ (fourier (T := (1 : ℝ)) k t : ℂ)) μ :=
  (fourier (T := (1 : ℝ)) k).continuous.aestronglyMeasurable

private lemma memLp_fourier (μ : Measure (AddCircle (1 : ℝ))) [IsProbabilityMeasure μ] (k : ℤ) :
    MemLp (fun t : AddCircle (1 : ℝ) ↦ (fourier (T := (1 : ℝ)) k t : ℂ)) 2 μ := by
  refine MemLp.of_bound (aesm_fourier μ k) 1 (Eventually.of_forall fun t ↦ ?_)
  rw [fourier_apply, Circle.norm_coe]

private lemma integral_sq_norm_fourier (μ : Measure (AddCircle (1 : ℝ))) [IsProbabilityMeasure μ]
    (k : ℤ) :
    ∫ t : AddCircle (1 : ℝ), ‖(fourier (T := (1 : ℝ)) k t : ℂ)‖ ^ 2 ∂μ = 1 := by
  have hpt : (fun t : AddCircle (1 : ℝ) ↦ ‖(fourier (T := (1 : ℝ)) k t : ℂ)‖ ^ 2) =
      fun _ ↦ (1 : ℝ) := by
    ext t
    simp [Circle.norm_coe]
  rw [hpt]
  simp

private lemma gramEntry_fourier_pos (μ : Measure (AddCircle (1 : ℝ))) (n m : ℕ) :
    gramEntry μ (fun k t ↦ (fourier (T := (1 : ℝ)) (k : ℤ) t : ℂ)) n m =
      circleMeasureFourier μ ((n : ℤ) - (m : ℤ)) := by
  rw [gramEntry_def]
  exact gramEntry_fourier μ (n : ℤ) (m : ℤ)

private lemma gramEntry_fourier_neg (μ : Measure (AddCircle (1 : ℝ))) (n m : ℕ) :
    gramEntry μ (fun k t ↦ (fourier (T := (1 : ℝ)) (-(k : ℤ)) t : ℂ)) n m =
      circleMeasureFourier μ (-(n : ℤ) - -(m : ℤ)) := by
  rw [gramEntry_def]
  exact gramEntry_fourier μ (-(n : ℤ)) (-(m : ℤ))

private lemma circleMeasureFourier_haar_eq_zero {n : ℤ} (hn : n ≠ 0) :
    circleMeasureFourier haarAddCircle n = 0 := by
  rw [circleMeasureFourier_def]
  exact integral_eq_zero_of_add_right_eq_neg (μ := haarAddCircle)
    (fourier_add_half_inv_index hn (by norm_num : (0 : ℝ) < 1))

private lemma abs_pnat_intCast_real (n : ℕ+) : |(((n : ℕ) : ℤ) : ℝ)| = (n : ℝ) := by
  rw [Int.cast_natCast, abs_of_nonneg (Nat.cast_nonneg _)]

private lemma abs_neg_pnat_intCast_real (n : ℕ+) :
    |(((-((n : ℕ) : ℤ)) : ℤ) : ℝ)| = (n : ℝ) := by
  rw [Int.cast_neg, abs_neg, Int.cast_natCast, abs_of_nonneg (Nat.cast_nonneg _)]

private lemma pnat_sub_int_ne_zero {n m : ℕ+} (hne : n ≠ m) :
    ((n : ℕ) : ℤ) - ((m : ℕ) : ℤ) ≠ 0 := by
  intro h
  exact hne (PNat.eq (Int.ofNat.inj (sub_eq_zero.mp h)))

private lemma trigPartialSum_ae_convergent_of_oneSided
    {μ : Measure (AddCircle (1 : ℝ))} {a : ℤ → ℂ}
    (hpos : ∀ᵐ t ∂μ, ∃ S : ℂ,
      Tendsto (fun N : ℕ ↦ partialSum (fun n ↦ a (n : ℤ))
        (fun n x ↦ (fourier (T := (1 : ℝ)) (n : ℤ) x : ℂ)) N t) atTop (nhds S))
    (hneg : ∀ᵐ t ∂μ, ∃ S : ℂ,
      Tendsto (fun N : ℕ ↦ partialSum (fun n ↦ a (-(n : ℤ)))
        (fun n x ↦ (fourier (T := (1 : ℝ)) (-(n : ℤ)) x : ℂ)) N t) atTop (nhds S)) :
    ∀ᵐ t ∂μ, ∃ S : ℂ, Tendsto (fun N : ℕ ↦ trigPartialSum a N t) atTop (nhds S) := by
  filter_upwards [hpos, hneg] with t ⟨S₁, hS₁⟩ ⟨S₂, hS₂⟩
  refine ⟨a 0 + S₁ + S₂, ?_⟩
  have heq : (fun N : ℕ ↦ trigPartialSum a N t) = fun N : ℕ ↦
      a 0 + partialSum (fun n ↦ a (n : ℤ))
        (fun n x ↦ (fourier (T := (1 : ℝ)) (n : ℤ) x : ℂ)) N t +
      partialSum (fun n ↦ a (-(n : ℤ)))
        (fun n x ↦ (fourier (T := (1 : ℝ)) (-(n : ℤ)) x : ℂ)) N t := by
    ext N
    exact trigPartialSum_eq_add_oneSided a N t
  rw [heq]
  exact (tendsto_const_nhds.add hS₁).add hS₂

private lemma logb_two_sq_le_const_mul_rpow {ε : ℝ} (hε : 0 < ε) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ x : ℝ, 1 ≤ x →
      (Real.logb 2 (x + 1)) ^ 2 ≤ C * x ^ (2 * ε) := by
  have hlog2_pos : 0 < Real.log 2 := Real.log_pos (by norm_num)
  let A : ℝ := (2 : ℝ) ^ ε / (ε * Real.log 2)
  refine ⟨A ^ 2, sq_nonneg A, fun x hx ↦ ?_⟩
  have hx_pos : 0 < x := lt_of_lt_of_le zero_lt_one hx
  have hlog_nonneg : 0 ≤ Real.logb 2 (x + 1) := by
    rw [Real.logb]
    exact div_nonneg (Real.log_nonneg (by linarith)) hlog2_pos.le
  have h1 : Real.log (x + 1) ≤ (x + 1) ^ ε / ε :=
    Real.log_le_rpow_div (by linarith) hε
  have h2 : (x + 1) ^ ε ≤ (2 * x) ^ ε :=
    Real.rpow_le_rpow (by linarith) (by linarith) hε.le
  have h3 : (2 * x) ^ ε = (2 : ℝ) ^ ε * x ^ ε :=
    Real.mul_rpow (by norm_num) hx_pos.le
  have hlog_le : Real.logb 2 (x + 1) ≤ A * x ^ ε := by
    rw [Real.logb]
    have h4 : Real.log (x + 1) ≤ ((2 : ℝ) ^ ε * x ^ ε) / ε := by
      calc Real.log (x + 1)
          ≤ (x + 1) ^ ε / ε := h1
        _ ≤ (2 * x) ^ ε / ε := div_le_div_of_nonneg_right h2 hε.le
        _ = ((2 : ℝ) ^ ε * x ^ ε) / ε := by rw [h3]
    calc Real.log (x + 1) / Real.log 2
        ≤ (((2 : ℝ) ^ ε * x ^ ε) / ε) / Real.log 2 :=
          div_le_div_of_nonneg_right h4 hlog2_pos.le
      _ = A * x ^ ε := by dsimp only [A]; ring
  have hpow : (x ^ ε) ^ 2 = x ^ (2 * ε) := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul hx_pos.le]
    congr 1
    ring
  calc (Real.logb 2 (x + 1)) ^ 2
      ≤ (A * x ^ ε) ^ 2 := pow_le_pow_left₀ hlog_nonneg hlog_le 2
    _ = A ^ 2 * (x ^ ε) ^ 2 := by ring
    _ = A ^ 2 * x ^ (2 * ε) := by rw [hpow]

/-! ### Weighted double-sum criterion for trigonometric series -/

/-- If `μ` is a Borel probability measure on `AddCircle (1 : ℝ)` and the double series
`∑_{n, m ∈ ℤ} |a_n| |a_m| |μ̂(n - m)| log₂(|n| + 1) log₂(|m| + 1)` converges, then the symmetric
trigonometric partial sums `∑_{n = -N}^N a_n exp(2π i n t)` converge `μ`-almost everywhere. -/
theorem trig_series_ae_convergent_of_weighted_fourier
    {μ : Measure (AddCircle (1 : ℝ))} [IsProbabilityMeasure μ] {a : ℤ → ℂ}
    (hsum : Summable fun p : ℤ × ℤ ↦
      ‖a p.1‖ * ‖a p.2‖ * ‖circleMeasureFourier μ (p.1 - p.2)‖ *
        Real.logb 2 (|(p.1 : ℝ)| + 1) * Real.logb 2 (|(p.2 : ℝ)| + 1)) :
    ∀ᵐ t ∂μ, ∃ S : ℂ, Tendsto (fun N : ℕ ↦ trigPartialSum a N t) atTop (nhds S) := by
  let aPos : ℕ → ℂ := fun n ↦ a (n : ℤ)
  let aNeg : ℕ → ℂ := fun n ↦ a (-(n : ℤ))
  let XPos : ℕ → AddCircle (1 : ℝ) → ℂ := fun n t ↦ (fourier (T := (1 : ℝ)) (n : ℤ) t : ℂ)
  let XNeg : ℕ → AddCircle (1 : ℝ) → ℂ := fun n t ↦ (fourier (T := (1 : ℝ)) (-(n : ℤ)) t : ℂ)
  have hXPos : ∀ n : ℕ+, MemLp (XPos n) 2 μ := fun n ↦ memLp_fourier μ (n : ℤ)
  have hXNeg : ∀ n : ℕ+, MemLp (XNeg n) 2 μ := fun n ↦ memLp_fourier μ (-(n : ℤ))
  have hLPos : Summable (menshovWeight μ aPos XPos) := by
    let emb : ℕ+ × ℕ+ → ℤ × ℤ := fun p ↦ (((p.1 : ℕ) : ℤ), ((p.2 : ℕ) : ℤ))
    have hinj : Function.Injective emb := by
      intro p q hpq
      simp only [emb, Prod.mk.injEq] at hpq
      exact Prod.ext (PNat.eq (Int.ofNat.inj hpq.1)) (PNat.eq (Int.ofNat.inj hpq.2))
    refine (hsum.comp_injective hinj).congr fun p ↦ ?_
    change ‖a ((p.1 : ℕ) : ℤ)‖ * ‖a ((p.2 : ℕ) : ℤ)‖ *
        ‖circleMeasureFourier μ (((p.1 : ℕ) : ℤ) - ((p.2 : ℕ) : ℤ))‖ *
        Real.logb 2 (|(((p.1 : ℕ) : ℤ) : ℝ)| + 1) *
        Real.logb 2 (|(((p.2 : ℕ) : ℤ) : ℝ)| + 1) = menshovWeight μ aPos XPos p
    rw [menshovWeight_def, gramEntry_fourier_pos, abs_pnat_intCast_real, abs_pnat_intCast_real]
  have hLNeg : Summable (menshovWeight μ aNeg XNeg) := by
    let emb : ℕ+ × ℕ+ → ℤ × ℤ := fun p ↦ (-((p.1 : ℕ) : ℤ), -((p.2 : ℕ) : ℤ))
    have hinj : Function.Injective emb := by
      intro p q hpq
      simp only [emb, Prod.mk.injEq, neg_inj] at hpq
      exact Prod.ext (PNat.eq (Int.ofNat.inj hpq.1)) (PNat.eq (Int.ofNat.inj hpq.2))
    refine (hsum.comp_injective hinj).congr fun p ↦ ?_
    dsimp only [Function.comp_def, emb]
    rw [menshovWeight_def, gramEntry_fourier_neg,
      abs_neg_pnat_intCast_real, abs_neg_pnat_intCast_real]
  have hconvPos := (theorem1_ae_convergent_and_maximal_bound hXPos hLPos).1
  have hconvNeg := (theorem1_ae_convergent_and_maximal_bound hXNeg hLNeg).1
  exact trigPartialSum_ae_convergent_of_oneSided hconvPos hconvNeg

/-! ### Corollary 4: Power-decay Fourier criterion for trigonometric series -/

/-- **Corollary 4** (`main.tex:286-292`, Eq. (3), label: `kaziba_enyanya`, repaired with `0 ≤ b`):
power-decay Fourier convergence criterion for trigonometric series; if `μ` is a Borel probability
measure on `AddCircle (1 : ℝ)` with `‖μ̂(n)‖ ≤ K |n|^{-α}` (`K > 0`, `α ≥ 0`) for all `n ≠ 0`, and
`b ≥ 0` satisfies `b > (1 - α) / 2` with `∑_{n ∈ ℤ} |a_n|^2 |n|^{2b} (log₂(|n| + 1))^2 < ∞`, then
the symmetric trigonometric partial sums converge `μ`-almost everywhere. -/
theorem corollary4_trig_series_ae_convergent
    {μ : Measure (AddCircle (1 : ℝ))} [IsProbabilityMeasure μ] {K α b : ℝ} {a : ℤ → ℂ}
    (hK : 0 < K) (hα : 0 ≤ α) (hb0 : 0 ≤ b) (hb : (1 - α) / 2 < b)
    (hμ : ∀ n : ℤ, n ≠ 0 → ‖circleMeasureFourier μ n‖ ≤ K * |(n : ℝ)| ^ (-α))
    (ha : Summable fun n : ℤ ↦
      ‖a n‖ ^ 2 * |(n : ℝ)| ^ (2 * b) * (Real.logb 2 (|(n : ℝ)| + 1)) ^ 2) :
    ∀ᵐ t ∂μ, ∃ S : ℂ, Tendsto (fun N : ℕ ↦ trigPartialSum a N t) atTop (nhds S) := by
  let aPos : ℕ → ℂ := fun n ↦ a (n : ℤ)
  let aNeg : ℕ → ℂ := fun n ↦ a (-(n : ℤ))
  let XPos : ℕ → AddCircle (1 : ℝ) → ℂ := fun n t ↦ (fourier (T := (1 : ℝ)) (n : ℤ) t : ℂ)
  let XNeg : ℕ → AddCircle (1 : ℝ) → ℂ := fun n t ↦ (fourier (T := (1 : ℝ)) (-(n : ℤ)) t : ℂ)
  have hXPos_meas : ∀ n : ℕ+, AEStronglyMeasurable (XPos n) μ := fun n ↦ aesm_fourier μ (n : ℤ)
  have hXNeg_meas : ∀ n : ℕ+, AEStronglyMeasurable (XNeg n) μ := fun n ↦ aesm_fourier μ (-(n : ℤ))
  have hXPos_sq : ∀ n : ℕ+, ∫ t, ‖XPos n t‖ ^ 2 ∂μ = 1 :=
    fun n ↦ integral_sq_norm_fourier μ (n : ℤ)
  have hXNeg_sq : ∀ n : ℕ+, ∫ t, ‖XNeg n t‖ ^ 2 ∂μ = 1 :=
    fun n ↦ integral_sq_norm_fourier μ (-(n : ℤ))
  have hoffPos : ∀ n m : ℕ+, n ≠ m →
      ‖gramEntry μ XPos n m‖ ≤ K * |(n : ℝ) - (m : ℝ)| ^ (-α) := by
    intro n m hne
    rw [gramEntry_fourier_pos]
    have hneZ := pnat_sub_int_ne_zero hne
    have hbound := hμ (((n : ℕ) : ℤ) - ((m : ℕ) : ℤ)) hneZ
    simpa only [Int.cast_sub, Int.cast_natCast] using hbound
  have hoffNeg : ∀ n m : ℕ+, n ≠ m →
      ‖gramEntry μ XNeg n m‖ ≤ K * |(n : ℝ) - (m : ℝ)| ^ (-α) := by
    intro n m hne
    rw [gramEntry_fourier_neg]
    have hsub : -((n : ℕ) : ℤ) - -((m : ℕ) : ℤ) = -(((n : ℕ) : ℤ) - ((m : ℕ) : ℤ)) := by ring
    rw [hsub, norm_circleMeasureFourier_neg]
    have hneZ := pnat_sub_int_ne_zero hne
    have hbound := hμ (((n : ℕ) : ℤ) - ((m : ℕ) : ℤ)) hneZ
    simpa only [Int.cast_sub, Int.cast_natCast] using hbound
  have haPos : Summable fun n : ℕ+ ↦
      ‖aPos n‖ ^ 2 * (n : ℝ) ^ (2 * b) * (Real.logb 2 ((n : ℝ) + 1)) ^ 2 := by
    have hinj : Function.Injective (fun n : ℕ+ ↦ ((n : ℕ) : ℤ)) :=
      fun _ _ h ↦ PNat.eq (Int.ofNat.inj h)
    refine (ha.comp_injective hinj).congr fun n ↦ ?_
    dsimp only [Function.comp_def, aPos]
    rw [abs_pnat_intCast_real]
  have haNeg : Summable fun n : ℕ+ ↦
      ‖aNeg n‖ ^ 2 * (n : ℝ) ^ (2 * b) * (Real.logb 2 ((n : ℝ) + 1)) ^ 2 := by
    have hinj : Function.Injective (fun n : ℕ+ ↦ -((n : ℕ) : ℤ)) :=
      fun _ _ h ↦ PNat.eq (Int.ofNat.inj (neg_inj.mp h))
    refine (ha.comp_injective hinj).congr fun n ↦ ?_
    dsimp only [Function.comp_def, aNeg]
    rw [abs_neg_pnat_intCast_real]
  have hconvPos :=
    (corollary3_unit_second_moment hK hα hb0 hb hXPos_meas hXPos_sq hoffPos haPos).2
  have hconvNeg :=
    (corollary3_unit_second_moment hK hα hb0 hb hXNeg_meas hXNeg_sq hoffNeg haNeg).2
  exact trigPartialSum_ae_convergent_of_oneSided hconvPos hconvNeg

/-! ### Counterexample to literal Corollary 4 without `0 ≤ b` -/

/-- Counterexample showing that dropping `0 ≤ b` from the power-decay Fourier criterion allows
`μ = AddCircle.haarAddCircle`, `a n = 1` for `n > 0` (`0` otherwise), `K = 1`, `α = 4`, and
`b = -1`, which satisfy every literal hypothesis while the symmetric trigonometric partial sums
diverge everywhere on `AddCircle (1 : ℝ)`. -/
theorem counterexample_corollary4_neg_b :
    ∃ (a : ℤ → ℂ) (K α b : ℝ),
      0 < K ∧ 0 ≤ α ∧ (1 - α) / 2 < b ∧
      (∀ n : ℤ, n ≠ 0 →
        ‖circleMeasureFourier haarAddCircle n‖ ≤ K * |(n : ℝ)| ^ (-α)) ∧
      Summable (fun n : ℤ ↦
        ‖a n‖ ^ 2 * |(n : ℝ)| ^ (2 * b) * (Real.logb 2 (|(n : ℝ)| + 1)) ^ 2) ∧
      (∀ t : AddCircle (1 : ℝ),
        ¬ ∃ S : ℂ, Tendsto (fun N : ℕ ↦ trigPartialSum a N t) atTop (nhds S)) ∧
      ¬ ∀ᵐ t ∂haarAddCircle,
          ∃ S : ℂ, Tendsto (fun N : ℕ ↦ trigPartialSum a N t) atTop (nhds S) := by
  let a : ℤ → ℂ := fun n ↦ if 0 < n then 1 else 0
  have hμ : ∀ n : ℤ, n ≠ 0 →
      ‖circleMeasureFourier haarAddCircle n‖ ≤ (1 : ℝ) * |(n : ℝ)| ^ (-(4 : ℝ)) := by
    intro n hn
    rw [circleMeasureFourier_haar_eq_zero hn, norm_zero]
    positivity
  have ha_summ : Summable fun n : ℤ ↦
      ‖a n‖ ^ 2 * |(n : ℝ)| ^ (2 * (-1 : ℝ)) * (Real.logb 2 (|(n : ℝ)| + 1)) ^ 2 := by
    rw [summable_int_iff_summable_nat_and_neg]
    refine ⟨?_, ?_⟩
    · obtain ⟨C, hC0, hC⟩ := logb_two_sq_le_const_mul_rpow (ε := 1 / 4) (by norm_num)
      have hbase : Summable fun n : ℕ ↦ ((n : ℝ) ^ (3 / 2 : ℝ))⁻¹ :=
        Real.summable_nat_rpow_inv.mpr (by norm_num)
      refine Summable.of_nonneg_of_le (f := fun n : ℕ ↦ C * ((n : ℝ) ^ (3 / 2 : ℝ))⁻¹)
        (fun _ ↦ by positivity) (fun n ↦ ?_) (hbase.mul_left C)
      rcases Nat.eq_zero_or_pos n with rfl | hn_pos
      · simp [a]
      · have hn_ge1 : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn_pos
        have hn_rpos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn_pos
        have ha_eq : ‖a (n : ℤ)‖ ^ 2 = 1 := by simp [a, hn_pos]
        have habs : |((n : ℤ) : ℝ)| = (n : ℝ) := by
          rw [Int.cast_natCast, abs_of_nonneg (Nat.cast_nonneg _)]
        have hpow_comb : (n : ℝ) ^ (2 * (-1 : ℝ)) * (n : ℝ) ^ (2 * (1 / 4 : ℝ)) =
            ((n : ℝ) ^ (3 / 2 : ℝ))⁻¹ := by
          rw [← Real.rpow_add hn_rpos, ← Real.rpow_neg hn_rpos.le]
          congr 1
          norm_num
        rw [ha_eq, one_mul, habs]
        calc (n : ℝ) ^ (2 * (-1 : ℝ)) * (Real.logb 2 ((n : ℝ) + 1)) ^ 2
            ≤ (n : ℝ) ^ (2 * (-1 : ℝ)) * (C * (n : ℝ) ^ (2 * (1 / 4 : ℝ))) :=
              mul_le_mul_of_nonneg_left (hC (n : ℝ) hn_ge1) (by positivity)
          _ = C * ((n : ℝ) ^ (2 * (-1 : ℝ)) * (n : ℝ) ^ (2 * (1 / 4 : ℝ))) := by ring
          _ = C * ((n : ℝ) ^ (3 / 2 : ℝ))⁻¹ := by rw [hpow_comb]
    · exact summable_zero.congr fun n ↦ by simp [a]
  have htrig_eq : ∀ (N : ℕ) (t : AddCircle (1 : ℝ)),
      trigPartialSum a N t =
        partialSum (fun _ ↦ (1 : ℂ)) (fun n x ↦ (fourier (T := (1 : ℝ)) (n : ℤ) x : ℂ)) N t := by
    intro N t
    rw [trigPartialSum_eq_add_oneSided]
    have h0 : a 0 = 0 := by simp [a]
    have hpos_sum : partialSum (fun n ↦ a (n : ℤ))
        (fun n x ↦ (fourier (T := (1 : ℝ)) (n : ℤ) x : ℂ)) N t =
        partialSum (fun _ ↦ (1 : ℂ))
          (fun n x ↦ (fourier (T := (1 : ℝ)) (n : ℤ) x : ℂ)) N t := by
      rw [partialSum_def, partialSum_def]
      refine Finset.sum_congr rfl fun n hn ↦ ?_
      have hn_pos : 0 < n := Nat.lt_of_lt_of_le zero_lt_one (Finset.mem_Icc.mp hn).1
      simp [a, hn_pos]
    have hneg_sum : partialSum (fun n ↦ a (-(n : ℤ)))
        (fun n x ↦ (fourier (T := (1 : ℝ)) (-(n : ℤ)) x : ℂ)) N t = 0 := by
      rw [partialSum_def]
      refine Finset.sum_eq_zero fun n _ ↦ ?_
      simp [a]
    rw [h0, zero_add, hpos_sum, hneg_sum, add_zero]
  have hdiv_all : ∀ t : AddCircle (1 : ℝ),
      ¬ ∃ S : ℂ, Tendsto (fun N : ℕ ↦ trigPartialSum a N t) atTop (nhds S) := by
    intro t ⟨S, hS⟩
    have hdiff : Tendsto (fun N : ℕ ↦ trigPartialSum a (N + 1) t - trigPartialSum a N t)
        atTop (nhds 0) := by
      simpa [sub_self] using (hS.comp (tendsto_add_atTop_nat 1)).sub hS
    have hterm : (fun N : ℕ ↦ trigPartialSum a (N + 1) t - trigPartialSum a N t) =
        fun N : ℕ ↦ (fourier (T := (1 : ℝ)) ((N + 1 : ℕ) : ℤ) t : ℂ) := by
      ext N
      rw [htrig_eq (N + 1) t, htrig_eq N t, partialSum_succ]
      simp
    rw [hterm] at hdiff
    have hnorm0 : Tendsto (fun N : ℕ ↦ ‖(fourier (T := (1 : ℝ)) ((N + 1 : ℕ) : ℤ) t : ℂ)‖)
        atTop (nhds 0) := by
      simpa using hdiff.norm
    have hnorm1 : (fun N : ℕ ↦ ‖(fourier (T := (1 : ℝ)) ((N + 1 : ℕ) : ℤ) t : ℂ)‖) =
        fun _ ↦ (1 : ℝ) := by
      ext N
      exact Circle.norm_coe _
    rw [hnorm1] at hnorm0
    have h10 : (1 : ℝ) = 0 := tendsto_nhds_unique tendsto_const_nhds hnorm0
    norm_num at h10
  have hdiv_ae : ¬ ∀ᵐ t ∂haarAddCircle,
      ∃ S : ℂ, Tendsto (fun N : ℕ ↦ trigPartialSum a N t) atTop (nhds S) :=
    fun hae ↦ let ⟨t, ht⟩ := hae.exists; hdiv_all t ht
  exact ⟨a, 1, 4, -1, by norm_num, by norm_num, by norm_num, hμ, ha_summ, hdiv_all, hdiv_ae⟩

/-! ### Fourier series on the support of a measure and Sobolev `H^p(𝕋)` specializations -/

/-- If a Borel probability measure `μ` on `AddCircle (1 : ℝ)` is supported on `E` (`μ Eᶜ = 0`) and
satisfies `‖μ̂(n)‖ ≤ K |n|^{-α}` (`K > 0`, `α ≥ 0`) for all `n ≠ 0`, then for any function
`f : AddCircle (1 : ℝ) → ℂ` with `∑ |f̂(n)|^2 |n|^{2b} (log₂(|n| + 1))^2 < ∞` for some `b ≥ 0`
with `b > (1 - α) / 2`, the Fourier series of `f` converges `μ`-almost everywhere on `E`. -/
theorem fourier_series_ae_convergent_on_support
    {E : Set (AddCircle (1 : ℝ))} {μ : Measure (AddCircle (1 : ℝ))} [IsProbabilityMeasure μ]
    (hsupp : μ Eᶜ = 0) {K α b : ℝ} (hK : 0 < K) (hα : 0 ≤ α) (hb0 : 0 ≤ b)
    (hb : (1 - α) / 2 < b)
    (hμ : ∀ n : ℤ, n ≠ 0 → ‖circleMeasureFourier μ n‖ ≤ K * |(n : ℝ)| ^ (-α))
    {f : AddCircle (1 : ℝ) → ℂ}
    (hf : Summable fun n : ℤ ↦
      ‖fourierCoeff f n‖ ^ 2 * |(n : ℝ)| ^ (2 * b) * (Real.logb 2 (|(n : ℝ)| + 1)) ^ 2) :
    ∀ᵐ t ∂μ, t ∈ E ∧
      ∃ S : ℂ, Tendsto (fun N : ℕ ↦ trigPartialSum (fourierCoeff f) N t) atTop (nhds S) := by
  have hmem : ∀ᵐ t ∂μ, t ∈ E := ae_iff.mpr hsupp
  have hconv := corollary4_trig_series_ae_convergent hK hα hb0 hb hμ hf
  exact hmem.and hconv

/-- Sobolev `H^p(𝕋)` convergence criterion deduced from power-decay Fourier bounds: if
`0 ≤ α ≤ 1`, `p > (1 - α) / 2`, `μ` is a Borel probability measure on `AddCircle (1 : ℝ)` with
`‖μ̂(n)‖ ≤ K |n|^{-α}` (`K > 0`) for all `n ≠ 0`, and `∑ |c_n|^2 (1 + n^2)^p < ∞`, then the
symmetric trigonometric partial sums with coefficients `c` converge `μ`-almost everywhere. -/
theorem sobolev_fourier_series_ae_convergent_of_decay
    {μ : Measure (AddCircle (1 : ℝ))} [IsProbabilityMeasure μ] {K α p : ℝ}
    (hα0 : 0 ≤ α) (hα1 : α ≤ 1) (hp : (1 - α) / 2 < p) (hK : 0 < K)
    (hμ : ∀ n : ℤ, n ≠ 0 → ‖circleMeasureFourier μ n‖ ≤ K * |(n : ℝ)| ^ (-α))
    {c : ℤ → ℂ} (hc : Summable fun n : ℤ ↦ ‖c n‖ ^ 2 * (1 + (n : ℝ) ^ 2) ^ p) :
    ∀ᵐ t ∂μ, ∃ S : ℂ, Tendsto (fun N : ℕ ↦ trigPartialSum c N t) atTop (nhds S) := by
  let b : ℝ := ((1 - α) / 2 + p) / 2
  have hb_gt : (1 - α) / 2 < b := by dsimp only [b]; linarith
  have hb_lt : b < p := by dsimp only [b]; linarith
  have hb0 : 0 ≤ b := by dsimp only [b]; linarith
  have hp0 : 0 ≤ p := le_trans hb0 hb_lt.le
  have hε : 0 < p - b := sub_pos.mpr hb_lt
  obtain ⟨C, hC0, hC⟩ := logb_two_sq_le_const_mul_rpow hε
  have hweighted : Summable fun n : ℤ ↦
      ‖c n‖ ^ 2 * |(n : ℝ)| ^ (2 * b) * (Real.logb 2 (|(n : ℝ)| + 1)) ^ 2 := by
    refine Summable.of_nonneg_of_le (f := fun n : ℤ ↦ C * (‖c n‖ ^ 2 * (1 + (n : ℝ) ^ 2) ^ p))
      (fun n ↦ by positivity) (fun n ↦ ?_) (hc.mul_left C)
    by_cases hn : n = 0
    · subst hn
      simp only [Int.cast_zero, abs_zero, zero_add, Real.logb_one, ne_eq, OfNat.ofNat_ne_zero,
        not_false_eq_true, zero_pow, mul_zero]
      positivity
    · have hge1 : (1 : ℝ) ≤ |(n : ℝ)| := by
        rw [← Int.cast_abs]
        exact_mod_cast Int.one_le_abs hn
      have hnpos : (0 : ℝ) < |(n : ℝ)| := lt_of_lt_of_le zero_lt_one hge1
      have hlog_bound := hC |(n : ℝ)| hge1
      have hpow_comb : |(n : ℝ)| ^ (2 * b) * |(n : ℝ)| ^ (2 * (p - b)) = |(n : ℝ)| ^ (2 * p) := by
        rw [← Real.rpow_add hnpos]
        congr 1
        ring
      have hpow_sq : |(n : ℝ)| ^ (2 * p) = ((n : ℝ) ^ 2) ^ p := by
        rw [show (2 * p : ℝ) = (2 : ℕ) * p by norm_num, Real.rpow_mul hnpos.le,
          Real.rpow_natCast, sq_abs]
      have hle_sob : |(n : ℝ)| ^ (2 * p) ≤ (1 + (n : ℝ) ^ 2) ^ p := by
        rw [hpow_sq]
        exact Real.rpow_le_rpow (sq_nonneg _) (by linarith) hp0
      have hweight_le : |(n : ℝ)| ^ (2 * b) * (Real.logb 2 (|(n : ℝ)| + 1)) ^ 2 ≤
          C * (1 + (n : ℝ) ^ 2) ^ p := by
        calc |(n : ℝ)| ^ (2 * b) * (Real.logb 2 (|(n : ℝ)| + 1)) ^ 2
            ≤ |(n : ℝ)| ^ (2 * b) * (C * |(n : ℝ)| ^ (2 * (p - b))) :=
              mul_le_mul_of_nonneg_left hlog_bound (by positivity)
          _ = C * (|(n : ℝ)| ^ (2 * b) * |(n : ℝ)| ^ (2 * (p - b))) := by ring
          _ = C * |(n : ℝ)| ^ (2 * p) := by rw [hpow_comb]
          _ ≤ C * (1 + (n : ℝ) ^ 2) ^ p := mul_le_mul_of_nonneg_left hle_sob hC0
      calc ‖c n‖ ^ 2 * |(n : ℝ)| ^ (2 * b) * (Real.logb 2 (|(n : ℝ)| + 1)) ^ 2
          = ‖c n‖ ^ 2 * (|(n : ℝ)| ^ (2 * b) * (Real.logb 2 (|(n : ℝ)| + 1)) ^ 2) := by ring
        _ ≤ ‖c n‖ ^ 2 * (C * (1 + (n : ℝ) ^ 2) ^ p) :=
            mul_le_mul_of_nonneg_left hweight_le (sq_nonneg _)
        _ = C * (‖c n‖ ^ 2 * (1 + (n : ℝ) ^ 2) ^ p) := by ring
  exact corollary4_trig_series_ae_convergent hK hα0 hb0 hb_gt hμ hweighted

/-- Support version of `sobolev_fourier_series_ae_convergent_of_decay`: if `μ` is supported on
`E` (`μ Eᶜ = 0`), then the Sobolev `H^p(𝕋)` Fourier series converges `μ`-almost everywhere on
`E`. -/
theorem sobolev_fourier_series_ae_convergent_on_support
    {E : Set (AddCircle (1 : ℝ))} {μ : Measure (AddCircle (1 : ℝ))} [IsProbabilityMeasure μ]
    (hsupp : μ Eᶜ = 0) {K α p : ℝ} (hα0 : 0 ≤ α) (hα1 : α ≤ 1) (hp : (1 - α) / 2 < p)
    (hK : 0 < K) (hμ : ∀ n : ℤ, n ≠ 0 → ‖circleMeasureFourier μ n‖ ≤ K * |(n : ℝ)| ^ (-α))
    {c : ℤ → ℂ} (hc : Summable fun n : ℤ ↦ ‖c n‖ ^ 2 * (1 + (n : ℝ) ^ 2) ^ p) :
    ∀ᵐ t ∂μ, t ∈ E ∧ ∃ S : ℂ, Tendsto (fun N : ℕ ↦ trigPartialSum c N t) atTop (nhds S) :=
  (ae_iff.mpr hsupp).and (sobolev_fourier_series_ae_convergent_of_decay hα0 hα1 hp hK hμ hc)

/-- Sobolev `H^p(𝕋)` convergence criterion stated directly on `TauCeti.CircleSobolev p ℂ`: if
`0 ≤ α ≤ 1`, `p > (1 - α) / 2`, and `μ` is a Borel probability measure on `AddCircle (1 : ℝ)`
with `‖μ̂(n)‖ ≤ K |n|^{-α}` (`K > 0`) for all `n ≠ 0`, then the Fourier series of every
`f : TauCeti.CircleSobolev p ℂ` converges `μ`-almost everywhere. -/
theorem circleSobolev_fourier_series_ae_convergent_of_decay
    {μ : Measure (AddCircle (1 : ℝ))} [IsProbabilityMeasure μ] {K α p : ℝ}
    (hα0 : 0 ≤ α) (hα1 : α ≤ 1) (hp : (1 - α) / 2 < p) (hK : 0 < K)
    (hμ : ∀ n : ℤ, n ≠ 0 → ‖circleMeasureFourier μ n‖ ≤ K * |(n : ℝ)| ^ (-α))
    (f : TauCeti.CircleSobolev p ℂ) :
    ∀ᵐ t ∂μ, ∃ S : ℂ, Tendsto (fun N : ℕ ↦ trigPartialSum f.coeff N t) atTop (nhds S) := by
  have hp0 : 0 ≤ p := by linarith
  have hc : Summable fun n : ℤ ↦ ‖f.coeff n‖ ^ 2 * (1 + (n : ℝ) ^ 2) ^ p := by
    refine f.hasSum_norm_sq.summable.of_nonneg_of_le (fun _ ↦ by positivity) fun n ↦ ?_
    rw [TauCeti.CircleSobolev.weight_def, mul_comm (‖f.coeff n‖ ^ 2)]
    refine mul_le_mul_of_nonneg_right ?_ (sq_nonneg _)
    have hsq : 1 + (n : ℝ) ^ 2 ≤ (1 + |(n : ℝ)|) ^ 2 := by
      have habs : |(n : ℝ)| ^ 2 = (n : ℝ) ^ 2 := sq_abs (n : ℝ)
      nlinarith [abs_nonneg (n : ℝ)]
    have hpow : ((1 + |(n : ℝ)|) ^ 2) ^ p = (1 + |(n : ℝ)|) ^ (2 * p) := by
      rw [← Real.rpow_natCast (1 + |(n : ℝ)|) 2, ← Real.rpow_mul (by positivity)]
      norm_num
    rw [← hpow]
    exact Real.rpow_le_rpow (by positivity) hsq hp0
  exact sobolev_fourier_series_ae_convergent_of_decay hα0 hα1 hp hK hμ hc

/-! ### Explicit non-vacuity witness -/

/-- Explicit non-vacuity witness for `corollary4_trig_series_ae_convergent` on
`(AddCircle (1 : ℝ), AddCircle.haarAddCircle)` with `K = 1`, `α = 1 / 2`, `b = 1 / 2`, and
nontrivial nonzero positive and negative Fourier coefficients. -/
theorem corollary4_nonvacuous_witness :
    ∃ (a : ℤ → ℂ) (K α b : ℝ),
      a 1 ≠ 0 ∧ a (-1) ≠ 0 ∧
      0 < K ∧ 0 ≤ α ∧ 0 ≤ b ∧ (1 - α) / 2 < b ∧
      (∀ n : ℤ, n ≠ 0 →
        ‖circleMeasureFourier haarAddCircle n‖ ≤ K * |(n : ℝ)| ^ (-α)) ∧
      Summable (fun n : ℤ ↦
        ‖a n‖ ^ 2 * |(n : ℝ)| ^ (2 * b) * (Real.logb 2 (|(n : ℝ)| + 1)) ^ 2) ∧
      ∀ᵐ t ∂haarAddCircle,
        ∃ S : ℂ, Tendsto (fun N : ℕ ↦ trigPartialSum a N t) atTop (nhds S) := by
  let a : ℤ → ℂ := fun n ↦ if n = 1 then 1 else if n = -1 then (1 / 2 : ℂ) else 0
  have hμ : ∀ n : ℤ, n ≠ 0 →
      ‖circleMeasureFourier haarAddCircle n‖ ≤ (1 : ℝ) * |(n : ℝ)| ^ (-(1 / 2 : ℝ)) := by
    intro n hn
    rw [circleMeasureFourier_haar_eq_zero hn, norm_zero]
    positivity
  have ha_summ : Summable fun n : ℤ ↦
      ‖a n‖ ^ 2 * |(n : ℝ)| ^ (2 * (1 / 2 : ℝ)) * (Real.logb 2 (|(n : ℝ)| + 1)) ^ 2 := by
    refine summable_of_ne_finset_zero (s := {(1 : ℤ), (-1 : ℤ)}) fun n hn ↦ ?_
    have h1 : n ≠ 1 := fun h ↦ hn (Finset.mem_insert.mpr (Or.inl h))
    have h2 : n ≠ -1 := fun h ↦ hn (Finset.mem_insert.mpr (Or.inr (Finset.mem_singleton.mpr h)))
    simp [a, h1, h2]
  have hconv := corollary4_trig_series_ae_convergent (K := 1) (α := 1 / 2) (b := 1 / 2)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) hμ ha_summ
  refine ⟨a, 1, 1 / 2, 1 / 2, ?_, ?_, by norm_num, by norm_num, by norm_num, by norm_num,
    hμ, ha_summ, hconv⟩ <;> simp [a]

end Papers.arxiv_2103_09594
