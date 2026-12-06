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

public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
public import Papers.arxiv_2103_09594.Defs
public import TauCeti.Analysis.Sobolev.Circle.Basic
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.PSeries
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Integral.Lebesgue.Add
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Measure.Prod
import Papers.arxiv_2103_09594.CarlesonEndpoint

/-!
# Beurling–Salem–Zygmund Maximal Inequality and Fourier Dimension Results

Formalization of the Fourier dimension and `H^p(𝕋)` almost-everywhere convergence results in
Section 5 of Safari Mukeru, *Some applications of the Menshov–Rademacher theorem*
(`arXiv:2103.09594`, lines 297–303), proved under standard Lean axioms.

## Main declarations

- `Papers.«arxiv-2103.09594».poissonKernel`: Poisson kernel on `AddCircle (1 : ℝ)`.
- `Papers.«arxiv-2103.09594».rieszEnergyKernel`: Poisson-integrated Riesz kernel for `0 < p < 1/2`.
- `Papers.«arxiv-2103.09594».betaWeight`: Beta-integral Fourier weight of `rieszEnergyKernel`.
- `Papers.«arxiv-2103.09594».weightedDirichlet`: Sobolev-weighted symmetric Dirichlet kernel.
- `Papers.«arxiv-2103.09594».sobolev_maximal_lintegral_le`: Beurling–Salem–Zygmund maximal
  inequality in `ℝ≥0∞` for trigonometric partial sums under a Borel probability measure `μ`.
- `Papers.«arxiv-2103.09594».sobolev_fourier_series_ae_convergent_of_sq_decay`: `μ`-a.e.
  convergence of `H^p(𝕋)` trigonometric series (`0 ≤ p`) whenever `|μ̂(n)|^2 ≤ K |n|^{-β}` with
  `β > 1 - 2p`.
- `Papers.«arxiv-2103.09594».circleSobolev_fourier_series_ae_convergent_of_sq_decay`: same result
  for `0 ≤ p` formulated directly on `TauCeti.CircleSobolev p ℂ`.
- `Papers.«arxiv-2103.09594».fourier_series_ae_convergent_of_fourierDim_gt`: existence of a
  probability measure `μ` supported on `E` for which the trigonometric series converges `μ`-a.e.
  when `circleFourierDim E > 1 - 2b`.
- `Papers.«arxiv-2103.09594».not_everywhere_divergent_of_fourierDim_gt`: a trigonometric series
  with `∑ |c_n|^2 |n|^{2b} log₂(|n|+1)^2 < ∞` cannot diverge everywhere on a set of Fourier
  dimension `> 1 - 2b`.
- `Papers.«arxiv-2103.09594».not_summable_of_everywhere_divergent_on_pos_fourierDim`: contrapositive
  divergence criterion on sets of positive Fourier dimension.
- `Papers.«arxiv-2103.09594».sobolev_fourier_series_ae_convergent_of_fourierDim_gt`: Sobolev
  `H^p(𝕋)` Fourier series converge `μ`-a.e. for a probability measure supported on `E` when
  `circleFourierDim E > 1 - 2p`.
-/

public section

namespace Papers.arxiv_2103_09594

open scoped BigOperators ENNReal
open MeasureTheory Filter Topology

/-! ### Poisson kernel and Riesz energy kernel -/

/-- Nonnegative Poisson kernel on `AddCircle (1 : ℝ)` for radius `r ∈ [0, 1)`. -/
@[nolint defsWithUnderscore] noncomputable def poissonKernel (r : ℝ) (t : AddCircle (1 : ℝ)) : ℝ :=
  (1 - r ^ 2) / ‖(1 : ℂ) - (r : ℂ) * (fourier (T := (1 : ℝ)) 1 t : ℂ)‖ ^ 2

/-- Definitional unfolding lemma for `poissonKernel`. -/
theorem poissonKernel_def (r : ℝ) (t : AddCircle (1 : ℝ)) :
    poissonKernel r t =
      (1 - r ^ 2) / ‖(1 : ℂ) - (r : ℂ) * (fourier (T := (1 : ℝ)) 1 t : ℂ)‖ ^ 2 := by rfl

/-- `poissonKernel r t` is nonnegative for `r ∈ [0, 1]`. -/
theorem poissonKernel_nonneg {r : ℝ} (hr0 : 0 ≤ r) (hr1 : r ≤ 1) (t : AddCircle (1 : ℝ)) :
    0 ≤ poissonKernel r t := by
  rw [poissonKernel_def]; exact div_nonneg (by nlinarith) (sq_nonneg _)

/-- Poisson-integrated Riesz energy kernel for `0 < p < 1/2`. -/
@[nolint defsWithUnderscore]
noncomputable def rieszEnergyKernel (p : ℝ) (t : AddCircle (1 : ℝ)) : ℝ≥0∞ :=
  ∫⁻ r in Set.Ioo (0 : ℝ) 1,
    ENNReal.ofReal ((1 - r) ^ (2 * p - 1) * poissonKernel r t)

/-- Definitional unfolding lemma for `rieszEnergyKernel`. -/
theorem rieszEnergyKernel_def (p : ℝ) (t : AddCircle (1 : ℝ)) :
    rieszEnergyKernel p t =
      ∫⁻ r in Set.Ioo (0 : ℝ) 1,
        ENNReal.ofReal ((1 - r) ^ (2 * p - 1) * poissonKernel r t) := by rfl

/-- Beta-integral Fourier weight `∫_0^1 (1 - r)^{2p - 1} r^{|n|} dr`. -/
@[nolint defsWithUnderscore] noncomputable def betaWeight (p : ℝ) (n : ℤ) : ℝ :=
  ∫ r in Set.Ioo (0 : ℝ) 1, (1 - r) ^ (2 * p - 1) * r ^ n.natAbs

/-- Definitional unfolding lemma for `betaWeight`. -/
theorem betaWeight_def (p : ℝ) (n : ℤ) :
    betaWeight p n = ∫ r in Set.Ioo (0 : ℝ) 1, (1 - r) ^ (2 * p - 1) * r ^ n.natAbs := by rfl

/-- Sobolev-weighted symmetric Dirichlet kernel
`∑_{k=-L}^L (1 + k^2)^{-p} exp(2π i k t)`. -/
@[nolint defsWithUnderscore]
noncomputable def weightedDirichlet (p : ℝ) (L : ℕ) (t : AddCircle (1 : ℝ)) : ℂ :=
  ∑ k ∈ Finset.Icc (-(L : ℤ)) (L : ℤ),
    (((1 + (k : ℝ) ^ 2) ^ (-p) : ℝ) : ℂ) * (fourier (T := (1 : ℝ)) k t : ℂ)

/-- Definitional unfolding lemma for `weightedDirichlet`. -/
theorem weightedDirichlet_def (p : ℝ) (L : ℕ) (t : AddCircle (1 : ℝ)) :
    weightedDirichlet p L t =
      ∑ k ∈ Finset.Icc (-(L : ℤ)) (L : ℤ),
        (((1 + (k : ℝ) ^ 2) ^ (-p) : ℝ) : ℂ) * (fourier (T := (1 : ℝ)) k t : ℂ) := by rfl

/-! ### Fourier character and Poisson series helpers -/

private theorem norm_fourier_eq (k : ℤ) (t : AddCircle (1 : ℝ)) :
    ‖(fourier (T := (1 : ℝ)) k t : ℂ)‖ = 1 := by
  rw [fourier_apply, Circle.norm_coe]

private theorem fourier_natCast_eq_pow (k : ℕ) (t : AddCircle (1 : ℝ)) :
    (fourier (T := (1 : ℝ)) (k : ℤ) t : ℂ) = (fourier (T := (1 : ℝ)) 1 t : ℂ) ^ k := by
  induction k with
  | zero => simp
  | succ k ih => rw [Nat.cast_succ, fourier_add, ih, pow_succ]

private theorem fourier_neg_natCast_eq_pow (k : ℕ) (t : AddCircle (1 : ℝ)) :
    (fourier (T := (1 : ℝ)) (-(k : ℤ)) t : ℂ) =
      (starRingEnd ℂ (fourier (T := (1 : ℝ)) 1 t : ℂ)) ^ k := by
  rw [fourier_neg, fourier_natCast_eq_pow, map_pow]

private theorem fourier_sub_eq_mul_conj (n : ℤ) (x y : AddCircle (1 : ℝ)) :
    (fourier (T := (1 : ℝ)) n (x - y) : ℂ) =
      (fourier (T := (1 : ℝ)) n x : ℂ) * starRingEnd ℂ (fourier (T := (1 : ℝ)) n y : ℂ) := by
  rw [fourier_apply, fourier_apply, fourier_apply, smul_sub, sub_eq_add_neg,
    AddCircle.toCircle_add, AddCircle.toCircle_neg, Circle.coe_mul, Circle.coe_inv_eq_conj]

private theorem summable_int_rpow_natAbs {r : ℝ} (hr0 : 0 ≤ r) (hr1 : r < 1) :
    Summable (fun n : ℤ ↦ r ^ n.natAbs) := by
  have hnat : Summable (fun k : ℕ ↦ r ^ k) := summable_geometric_of_lt_one hr0 hr1
  rw [summable_int_iff_summable_nat_and_neg]
  exact ⟨by simpa using hnat, by simpa using hnat⟩

private theorem hasSum_poissonKernel {r : ℝ} (hr0 : 0 ≤ r) (hr1 : r < 1)
    (t : AddCircle (1 : ℝ)) :
    HasSum (fun n : ℤ ↦ (r : ℂ) ^ n.natAbs * (fourier (T := (1 : ℝ)) n t : ℂ))
      (poissonKernel r t : ℂ) := by
  set z : ℂ := (r : ℂ) * (fourier (T := (1 : ℝ)) 1 t : ℂ)
  have hz_norm : ‖z‖ = r := by
    rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg hr0, norm_fourier_eq, mul_one]
  have hz_lt : ‖z‖ < 1 := hz_norm.symm ▸ hr1
  have hzc_lt : ‖starRingEnd ℂ z‖ < 1 := by simpa using hz_lt
  have h1z : (1 : ℂ) - z ≠ 0 := fun h ↦ lt_irrefl (1 : ℝ) <| by
    have h' : z = 1 := (sub_eq_zero.mp h).symm; rwa [h', norm_one] at hz_lt
  have h1zc : (1 : ℂ) - starRingEnd ℂ z ≠ 0 := fun h ↦ lt_irrefl (1 : ℝ) <| by
    have h' : starRingEnd ℂ z = 1 := (sub_eq_zero.mp h).symm; rwa [h', norm_one] at hzc_lt
  have hsum_eq : (1 - z)⁻¹ + starRingEnd ℂ z * (1 - starRingEnd ℂ z)⁻¹ =
      (poissonKernel r t : ℂ) := by
    have hdenom : (1 - z) * (1 - starRingEnd ℂ z) = ((‖1 - z‖ ^ 2 : ℝ) : ℂ) := by
      rw [show (1 : ℂ) - starRingEnd ℂ z = starRingEnd ℂ (1 - z) by simp,
        Complex.mul_conj, Complex.normSq_eq_norm_sq]
    have hzzc : z * starRingEnd ℂ z = ((r ^ 2 : ℝ) : ℂ) := by
      rw [Complex.mul_conj, Complex.normSq_eq_norm_sq, hz_norm]
    rw [poissonKernel_def, Complex.ofReal_div, Complex.ofReal_sub, Complex.ofReal_one,
      Complex.ofReal_pow, ← hdenom]
    field_simp [h1z, h1zc]
    calc (1 - starRingEnd ℂ z) + (1 - z) * starRingEnd ℂ z
        = 1 - z * starRingEnd ℂ z := by ring
      _ = 1 - (r : ℂ) ^ 2 := by rw [hzzc]; norm_cast
  let f : ℤ → ℂ := fun n ↦ (r : ℂ) ^ n.natAbs * (fourier (T := (1 : ℝ)) n t : ℂ)
  have hpos : HasSum (fun n : ℤ ↦ if 0 ≤ n then f n else 0) (1 - z)⁻¹ := by
    refine (Function.Injective.hasSum_iff Nat.cast_injective fun n hn ↦ ?_).mp ?_
    · have hlt : ¬ (0 : ℤ) ≤ n := fun h ↦ hn ⟨n.toNat, Int.toNat_of_nonneg h⟩
      exact ite_eq_right_iff.mpr fun h ↦ (hlt h).elim
    · refine (hasSum_geometric_of_norm_lt_one hz_lt).congr_fun fun k ↦ ?_
      simp only [Function.comp_apply, Int.natCast_nonneg, ↓reduceIte, f, z,
        Int.natAbs_natCast, fourier_natCast_eq_pow, mul_pow]
  have hneg : HasSum (fun n : ℤ ↦ if n < 0 then f n else 0)
      (starRingEnd ℂ z * (1 - starRingEnd ℂ z)⁻¹) := by
    have hinj : Function.Injective (fun k : ℕ ↦ -((k + 1 : ℕ) : ℤ)) := fun _ _ h ↦ by
      dsimp only at h; omega
    refine (Function.Injective.hasSum_iff hinj fun n hn ↦ ?_).mp ?_
    · have hge : ¬ n < 0 := fun h ↦ hn ⟨(-n - 1).toNat, by dsimp only; omega⟩
      exact ite_eq_right_iff.mpr fun h ↦ (hge h).elim
    · refine ((hasSum_geometric_of_norm_lt_one hzc_lt).mul_left (starRingEnd ℂ z)).congr_fun
        fun k ↦ ?_
      have hlt : -((k + 1 : ℕ) : ℤ) < 0 := by omega
      simp only [Function.comp_apply, hlt, ↓reduceIte, f, Int.natAbs_neg, Int.natAbs_natCast,
        fourier_neg_natCast_eq_pow, z, map_mul, Complex.conj_ofReal, mul_pow, pow_succ']
      ring
  rw [← hsum_eq]
  refine (hpos.add hneg).congr_fun fun n ↦ ?_
  by_cases hn : 0 ≤ n
  · have hlt : ¬ n < 0 := by omega
    simp only [hn, hlt, ↓reduceIte, add_zero]; rfl
  · have hlt : n < 0 := by omega
    simp only [hn, hlt, ↓reduceIte, zero_add]; rfl

private theorem poissonKernel_le {r : ℝ} (hr0 : 0 ≤ r) (hr1 : r < 1) (t : AddCircle (1 : ℝ)) :
    poissonKernel r t ≤ (1 + r) / (1 - r) := by
  rw [poissonKernel_def]
  have h1r : 0 < 1 - r := by linarith
  have hlow : 1 - r ≤ ‖(1 : ℂ) - (r : ℂ) * (fourier (T := (1 : ℝ)) 1 t : ℂ)‖ := by
    have htri := norm_sub_norm_le (1 : ℂ) ((r : ℂ) * (fourier (T := (1 : ℝ)) 1 t : ℂ))
    rw [norm_one, norm_mul, Complex.norm_real, Real.norm_of_nonneg hr0, norm_fourier_eq,
      mul_one] at htri
    linarith
  calc (1 - r ^ 2) / ‖(1 : ℂ) - (r : ℂ) * (fourier (T := (1 : ℝ)) 1 t : ℂ)‖ ^ 2
      ≤ (1 - r ^ 2) / (1 - r) ^ 2 :=
        div_le_div_of_nonneg_left (by nlinarith) (by positivity) (sq_le_sq' (by linarith) hlow)
    _ = (1 + r) / (1 - r) := by field_simp [h1r.ne']; ring

private theorem measurable_poissonKernel :
    Measurable (fun q : ℝ × AddCircle (1 : ℝ) ↦ poissonKernel q.1 q.2) :=
  (measurable_const.sub (measurable_fst.pow_const 2)).div <|
    (measurable_const.sub ((Complex.continuous_ofReal.measurable.comp measurable_fst).mul
      ((fourier (T := (1 : ℝ)) 1).continuous.measurable.comp measurable_snd))).norm.pow_const 2

private theorem integral_poissonKernel_prod (μ : Measure (AddCircle (1 : ℝ)))
    [IsProbabilityMeasure μ] {r : ℝ} (hr0 : 0 ≤ r) (hr1 : r < 1) :
    ∫⁻ x, ∫⁻ y, ENNReal.ofReal (poissonKernel r (x - y)) ∂μ ∂μ =
      ∑' n : ℤ, ENNReal.ofReal (r ^ n.natAbs * ‖circleMeasureFourier μ n‖ ^ 2) := by
  have hsum_r : Summable (fun n : ℤ ↦ r ^ n.natAbs) := summable_int_rpow_natAbs hr0 hr1
  have hinner : ∀ x : AddCircle (1 : ℝ),
      ∫ y, (poissonKernel r (x - y) : ℂ) ∂μ =
        ∑' n : ℤ, (r : ℂ) ^ n.natAbs * (fourier (T := (1 : ℝ)) n x : ℂ) *
          starRingEnd ℂ (circleMeasureFourier μ n) := fun x ↦ by
    have hpt : (fun y ↦ (poissonKernel r (x - y) : ℂ)) =
        fun y ↦ ∑' n : ℤ, (r : ℂ) ^ n.natAbs * (fourier (T := (1 : ℝ)) n (x - y) : ℂ) := by
      ext y; exact (hasSum_poissonKernel hr0 hr1 (x - y)).tsum_eq.symm
    rw [hpt, ← integral_tsum_of_summable_integral_norm]
    · congr 1; ext n
      have hterm : (fun y ↦ (r : ℂ) ^ n.natAbs * (fourier (T := (1 : ℝ)) n (x - y) : ℂ)) =
          fun y ↦ ((r : ℂ) ^ n.natAbs * (fourier (T := (1 : ℝ)) n x : ℂ)) *
            starRingEnd ℂ (fourier (T := (1 : ℝ)) n y : ℂ) := by
        ext y; rw [fourier_sub_eq_mul_conj]; ring
      rw [hterm, integral_const_mul, integral_conj, circleMeasureFourier_def]
    · intro n
      refine Integrable.of_bound
        ((measurable_const.mul ((fourier (T := (1 : ℝ)) n).continuous.measurable.comp
          (measurable_const.sub measurable_id))).aestronglyMeasurable) (r ^ n.natAbs)
        (Eventually.of_forall fun y ↦ by
          rw [norm_mul, norm_pow, Complex.norm_real, Real.norm_of_nonneg hr0, norm_fourier_eq,
            mul_one])
    · convert hsum_r using 1; ext n
      simp [norm_pow, Complex.norm_real, Real.norm_of_nonneg hr0]
  have houter : ∫ x, ∫ y, (poissonKernel r (x - y) : ℂ) ∂μ ∂μ =
      ((∑' n : ℤ, r ^ n.natAbs * ‖circleMeasureFourier μ n‖ ^ 2 : ℝ) : ℂ) := by
    simp_rw [hinner]
    rw [← integral_tsum_of_summable_integral_norm]
    · rw [Complex.ofReal_tsum]
      congr 1; ext n
      have hterm : (fun x ↦ (r : ℂ) ^ n.natAbs * (fourier (T := (1 : ℝ)) n x : ℂ) *
            starRingEnd ℂ (circleMeasureFourier μ n)) =
          fun x ↦ ((r : ℂ) ^ n.natAbs * starRingEnd ℂ (circleMeasureFourier μ n)) *
            (fourier (T := (1 : ℝ)) n x : ℂ) := by ext x; ring
      rw [hterm, integral_const_mul, ← circleMeasureFourier_def]
      calc (r : ℂ) ^ n.natAbs * starRingEnd ℂ (circleMeasureFourier μ n) *
            circleMeasureFourier μ n
          = (r : ℂ) ^ n.natAbs * (circleMeasureFourier μ n *
              starRingEnd ℂ (circleMeasureFourier μ n)) := by ring
        _ = ((r ^ n.natAbs * ‖circleMeasureFourier μ n‖ ^ 2 : ℝ) : ℂ) := by
            rw [Complex.mul_conj, Complex.normSq_eq_norm_sq]; push_cast; rfl
    · intro n
      refine Integrable.of_bound
        (((measurable_const.mul (fourier (T := (1 : ℝ)) n).continuous.measurable).mul
          measurable_const).aestronglyMeasurable) (r ^ n.natAbs * ‖circleMeasureFourier μ n‖)
        (Eventually.of_forall fun x ↦ by
          simp [norm_pow, Complex.norm_real, Real.norm_of_nonneg hr0])
    · refine hsum_r.of_nonneg_of_le (fun _ ↦ integral_nonneg fun _ ↦ norm_nonneg _) fun n ↦ ?_
      have h1 : ‖circleMeasureFourier μ n‖ ≤ 1 := norm_circleMeasureFourier_le_one μ n
      have hnorm : ∫ x, ‖(r : ℂ) ^ n.natAbs * (fourier (T := (1 : ℝ)) n x : ℂ) *
            starRingEnd ℂ (circleMeasureFourier μ n)‖ ∂μ =
          r ^ n.natAbs * ‖circleMeasureFourier μ n‖ := by
        simp [norm_pow, Complex.norm_real, Real.norm_of_nonneg hr0]
      rw [hnorm]; nlinarith [pow_nonneg hr0 n.natAbs]
  have hreal : ∫ x, ∫ y, poissonKernel r (x - y) ∂μ ∂μ =
      ∑' n : ℤ, r ^ n.natAbs * ‖circleMeasureFourier μ n‖ ^ 2 := by
    refine Complex.ofReal_injective ?_
    rw [← houter]
    refine (integral_ofReal (𝕜 := ℂ)).symm.trans ?_
    congr 1; ext x; exact (integral_ofReal (𝕜 := ℂ)).symm
  have hmeas_xy : Measurable (fun q : AddCircle (1 : ℝ) × AddCircle (1 : ℝ) ↦
      poissonKernel r (q.1 - q.2)) :=
    measurable_poissonKernel.comp (measurable_const.prodMk (measurable_fst.sub measurable_snd))
  have hbd : ∀ t, ‖poissonKernel r t‖ ≤ (1 + r) / (1 - r) := fun t ↦ by
    rw [Real.norm_of_nonneg (poissonKernel_nonneg hr0 hr1.le _)]; exact poissonKernel_le hr0 hr1 _
  have hint_prod : Integrable (fun q : AddCircle (1 : ℝ) × AddCircle (1 : ℝ) ↦
      poissonKernel r (q.1 - q.2)) (μ.prod μ) :=
    Integrable.of_bound hmeas_xy.aestronglyMeasurable ((1 + r) / (1 - r))
      (Eventually.of_forall fun _ ↦ hbd _)
  have hlin_y : ∀ x : AddCircle (1 : ℝ),
      ∫⁻ y, ENNReal.ofReal (poissonKernel r (x - y)) ∂μ =
        ENNReal.ofReal (∫ y, poissonKernel r (x - y) ∂μ) := fun x ↦
    (ofReal_integral_eq_lintegral_ofReal
      (Integrable.of_bound
        (hmeas_xy.comp (measurable_const.prodMk measurable_id)).aestronglyMeasurable
        ((1 + r) / (1 - r)) (Eventually.of_forall fun _ ↦ hbd _))
      (Eventually.of_forall fun y ↦ poissonKernel_nonneg hr0 hr1.le (x - y))).symm
  simp_rw [hlin_y]
  rw [← ofReal_integral_eq_lintegral_ofReal hint_prod.integral_prod_left
    (Eventually.of_forall fun x ↦ integral_nonneg fun y ↦ poissonKernel_nonneg hr0 hr1.le (x - y)),
    hreal, ENNReal.ofReal_tsum_of_nonneg (fun _ ↦ by positivity)]
  refine hsum_r.of_nonneg_of_le (fun _ ↦ by positivity) fun n ↦
    mul_le_of_le_one_right (pow_nonneg hr0 _) (by
      have := norm_circleMeasureFourier_le_one μ n
      nlinarith [norm_nonneg (circleMeasureFourier μ n)])

/-! ### Beta weight integrability, Tonelli identity, and upper bound -/

private theorem integrableOn_beta_integrand {p : ℝ} (hp0 : 0 < p) (m : ℕ) :
    IntegrableOn (fun r : ℝ ↦ (1 - r) ^ (2 * p - 1) * r ^ m) (Set.Ioo (0 : ℝ) 1) volume := by
  have hdom_ii : IntervalIntegrable (fun r : ℝ ↦ (1 - r) ^ (2 * p - 1)) volume 0 1 := by
    have h1 : IntervalIntegrable (fun u : ℝ ↦ u ^ (2 * p - 1)) volume (1 - 1) (1 - 0) := by
      simpa using intervalIntegral.intervalIntegrable_rpow' (a := (0 : ℝ)) (b := 1)
        (r := 2 * p - 1) (by linarith)
    simpa using (h1.comp_sub_left 1).symm
  refine (((intervalIntegrable_iff_integrableOn_Ioc_of_le zero_le_one).mp hdom_ii).mono_set
      Set.Ioo_subset_Ioc_self).mono'
    (((measurable_const.sub measurable_id).pow_const (2 * p - 1)).mul
      (measurable_id.pow_const m)).aestronglyMeasurable
    ((ae_restrict_mem measurableSet_Ioo).mono fun r hr ↦ ?_)
  have h1r : 0 ≤ 1 - r := by linarith [hr.2]
  have hpow : r ^ m ≤ 1 := pow_le_one₀ hr.1.le hr.2.le
  rw [Real.norm_of_nonneg (mul_nonneg (Real.rpow_nonneg h1r _) (pow_nonneg hr.1.le m))]
  nlinarith [Real.rpow_nonneg h1r (2 * p - 1)]

/-- Elementary upper bound on the Beta weight for `0 < p < 1/2`:
`betaWeight p n ≤ (1 + 1 / (2 * p)) * (1 + |n|)^{-2p}`. -/
theorem betaWeight_le {p : ℝ} (hp0 : 0 < p) (hp1 : p < 1 / 2) (n : ℤ) :
    betaWeight p n ≤ (1 + 1 / (2 * p)) * (1 + (n.natAbs : ℝ)) ^ (-2 * p) := by
  rw [betaWeight_def]
  set m : ℕ := n.natAbs
  set h : ℝ := 1 / (1 + (m : ℝ))
  set a : ℝ := 1 - h
  have hm_pos : (0 : ℝ) < 1 + (m : ℝ) := by positivity
  have hh_pos : 0 < h := by positivity
  have hh_le : h ≤ 1 := div_le_one_of_le₀ (by linarith [Nat.cast_nonneg (α := ℝ) m]) hm_pos.le
  have ha0 : 0 ≤ a := by linarith
  have ha1 : a < 1 := by linarith
  have ha_mem : a ∈ Set.uIcc (0 : ℝ) 1 := by rw [Set.uIcc_of_le zero_le_one]; exact ⟨ha0, ha1.le⟩
  have hint_ii : IntervalIntegrable (fun r : ℝ ↦ (1 - r) ^ (2 * p - 1) * r ^ m) volume 0 1 :=
    (intervalIntegrable_iff_integrableOn_Ioc_of_le zero_le_one).mpr
      ((integrableOn_congr_set_ae Ioo_ae_eq_Ioc).mp (integrableOn_beta_integrand hp0 m))
  have hint0a := hint_ii.mono_set (Set.uIcc_subset_uIcc_left ha_mem)
  have hinta1 := hint_ii.mono_set (Set.uIcc_subset_uIcc_right ha_mem)
  rw [Measure.restrict_congr_set Ioo_ae_eq_Ioc, ← intervalIntegral.integral_of_le zero_le_one,
    ← intervalIntegral.integral_add_adjacent_intervals hint0a hinta1]
  have hpart1 : ∫ r in (0 : ℝ)..a, (1 - r) ^ (2 * p - 1) * r ^ m ≤ (1 + (m : ℝ)) ^ (-2 * p) := by
    have hle_a : ∫ r in (0 : ℝ)..a, (1 - r) ^ (2 * p - 1) * r ^ m ≤
        ∫ r in (0 : ℝ)..a, h ^ (2 * p - 1) * r ^ m :=
      intervalIntegral.integral_mono_on ha0 hint0a
        ((continuous_const.mul (continuous_pow m)).intervalIntegrable 0 a) fun r hr ↦
        mul_le_mul_of_nonneg_right (Real.rpow_le_rpow_of_nonpos hh_pos
          (by linarith [hr.2]) (by linarith)) (pow_nonneg hr.1 m)
    have hle_1 : ∫ r in (0 : ℝ)..a, h ^ (2 * p - 1) * r ^ m ≤
        ∫ r in (0 : ℝ)..1, h ^ (2 * p - 1) * r ^ m := by
      rw [intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul]
      refine mul_le_mul_of_nonneg_left ?_ (Real.rpow_nonneg hh_pos.le _)
      rw [integral_pow, integral_pow]
      exact div_le_div_of_nonneg_right
        (sub_le_sub_right (pow_le_pow_left₀ ha0 ha1.le _) _) (by positivity)
    have heval : ∫ r in (0 : ℝ)..1, h ^ (2 * p - 1) * r ^ m = (1 + (m : ℝ)) ^ (-2 * p) := by
      rw [intervalIntegral.integral_const_mul, integral_pow, one_pow, zero_pow (Nat.succ_ne_zero m),
        sub_zero, show (1 : ℝ) / ((m : ℝ) + 1) = h by simp [h, add_comm],
        ← Real.rpow_add_one hh_pos.ne', show (2 * p - 1 + 1 : ℝ) = 2 * p by ring,
        show h = (1 + (m : ℝ))⁻¹ by simp [h], Real.inv_rpow hm_pos.le,
        ← Real.rpow_neg hm_pos.le, neg_mul]
    linarith
  have hpart2 : ∫ r in a..1, (1 - r) ^ (2 * p - 1) * r ^ m ≤
      (1 / (2 * p)) * (1 + (m : ℝ)) ^ (-2 * p) := by
    have hdom_a1 : IntervalIntegrable (fun r : ℝ ↦ (1 - r) ^ (2 * p - 1)) volume a 1 := by
      have h1 : IntervalIntegrable (fun u : ℝ ↦ u ^ (2 * p - 1)) volume (1 - 1) (1 - a) := by
        simpa [a] using intervalIntegral.intervalIntegrable_rpow' (a := (0 : ℝ)) (b := h)
          (r := 2 * p - 1) (by linarith)
      simpa using (h1.comp_sub_left 1).symm
    have hle : ∫ r in a..1, (1 - r) ^ (2 * p - 1) * r ^ m ≤
        ∫ r in a..1, (1 - r) ^ (2 * p - 1) :=
      intervalIntegral.integral_mono_on ha1.le hinta1 hdom_a1 fun r hr ↦ by
        have hpow : r ^ m ≤ 1 := pow_le_one₀ (le_trans ha0 hr.1) hr.2
        nlinarith [Real.rpow_nonneg (show 0 ≤ 1 - r by linarith [hr.2]) (2 * p - 1)]
    have heval : ∫ r in a..1, (1 - r) ^ (2 * p - 1) =
        (1 / (2 * p)) * (1 + (m : ℝ)) ^ (-2 * p) := by
      have hsub := intervalIntegral.integral_comp_sub_left (fun u : ℝ ↦ u ^ (2 * p - 1)) (1 : ℝ)
        (a := a) (b := 1)
      rw [sub_self, show (1 : ℝ) - a = h by simp [a]] at hsub
      rw [hsub, integral_rpow (Or.inl (by linarith : (-1 : ℝ) < 2 * p - 1)),
        show (2 * p - 1 + 1 : ℝ) = 2 * p by ring, Real.zero_rpow (by linarith), sub_zero,
        show h = (1 + (m : ℝ))⁻¹ by simp [h], Real.inv_rpow hm_pos.le,
        ← Real.rpow_neg hm_pos.le, neg_mul]
      ring
    linarith
  linarith

/-- Exact Tonelli / Fourier energy identity for the Riesz energy kernel. -/
theorem rieszEnergy_eq_tsum_betaWeight {p : ℝ} (hp0 : 0 < p) (μ : Measure (AddCircle (1 : ℝ)))
    [IsProbabilityMeasure μ] :
    ∫⁻ x, ∫⁻ y, rieszEnergyKernel p (x - y) ∂μ ∂μ =
      ∑' n : ℤ, ENNReal.ofReal (betaWeight p n * ‖circleMeasureFourier μ n‖ ^ 2) := by
  let ν : Measure ℝ := volume.restrict (Set.Ioo (0 : ℝ) 1)
  have hmeas_K : Measurable (fun q : ℝ × (AddCircle (1 : ℝ) × AddCircle (1 : ℝ)) ↦
      ENNReal.ofReal ((1 - q.1) ^ (2 * p - 1) * poissonKernel q.1 (q.2.1 - q.2.2))) :=
    ENNReal.measurable_ofReal.comp
      (((measurable_const.sub measurable_fst).pow_const (2 * p - 1)).mul
        (measurable_poissonKernel.comp
          (measurable_fst.prodMk (measurable_snd.fst.sub measurable_snd.snd))))
  have hswap : ∫⁻ x, ∫⁻ y, rieszEnergyKernel p (x - y) ∂μ ∂μ =
      ∫⁻ r in Set.Ioo (0 : ℝ) 1,
        ∫⁻ x, ∫⁻ y, ENNReal.ofReal ((1 - r) ^ (2 * p - 1) * poissonKernel r (x - y)) ∂μ ∂μ := by
    simp_rw [rieszEnergyKernel_def]
    calc ∫⁻ x, ∫⁻ y, ∫⁻ r,
            ENNReal.ofReal ((1 - r) ^ (2 * p - 1) * poissonKernel r (x - y)) ∂ν ∂μ ∂μ
        = ∫⁻ q : AddCircle (1 : ℝ) × AddCircle (1 : ℝ), ∫⁻ r,
            ENNReal.ofReal ((1 - r) ^ (2 * p - 1) * poissonKernel r (q.1 - q.2)) ∂ν ∂(μ.prod μ) :=
          (lintegral_prod _ (Measurable.lintegral_prod_left' hmeas_K).aemeasurable).symm
      _ = ∫⁻ r, ∫⁻ q : AddCircle (1 : ℝ) × AddCircle (1 : ℝ),
            ENNReal.ofReal ((1 - r) ^ (2 * p - 1) * poissonKernel r (q.1 - q.2)) ∂(μ.prod μ) ∂ν :=
          lintegral_lintegral_swap (hmeas_K.comp measurable_swap).aemeasurable
      _ = ∫⁻ r, ∫⁻ x, ∫⁻ y,
            ENNReal.ofReal ((1 - r) ^ (2 * p - 1) * poissonKernel r (x - y)) ∂μ ∂μ ∂ν := by
          congr 1; ext r
          exact lintegral_prod _ (hmeas_K.comp (measurable_const.prodMk measurable_id)).aemeasurable
  rw [hswap]
  have hstep : ∫⁻ r in Set.Ioo (0 : ℝ) 1,
        ∫⁻ x, ∫⁻ y, ENNReal.ofReal ((1 - r) ^ (2 * p - 1) * poissonKernel r (x - y)) ∂μ ∂μ =
      ∫⁻ r in Set.Ioo (0 : ℝ) 1, ∑' n : ℤ,
        ENNReal.ofReal ((1 - r) ^ (2 * p - 1) * r ^ n.natAbs) *
          ENNReal.ofReal (‖circleMeasureFourier μ n‖ ^ 2) := by
    refine setLIntegral_congr_fun measurableSet_Ioo fun r hr ↦ ?_
    have h1r : 0 ≤ (1 - r) ^ (2 * p - 1) := Real.rpow_nonneg (by linarith [hr.2]) _
    simp_rw [ENNReal.ofReal_mul h1r, lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
    rw [integral_poissonKernel_prod μ hr.1.le hr.2, ← ENNReal.tsum_mul_left]
    congr 1; ext n
    rw [ENNReal.ofReal_mul (pow_nonneg hr.1.le _), ← mul_assoc, ← ENNReal.ofReal_mul h1r]
  rw [hstep, lintegral_tsum]
  · congr 1; ext n
    rw [lintegral_mul_const' _ _ ENNReal.ofReal_ne_top]
    have hbeta_nn : 0 ≤ betaWeight p n := by
      rw [betaWeight_def]
      exact setIntegral_nonneg measurableSet_Ioo fun r hr ↦
        mul_nonneg (Real.rpow_nonneg (by linarith [hr.2]) _) (pow_nonneg hr.1.le _)
    have hbeta : ∫⁻ r in Set.Ioo (0 : ℝ) 1,
          ENNReal.ofReal ((1 - r) ^ (2 * p - 1) * r ^ n.natAbs) =
        ENNReal.ofReal (betaWeight p n) := by
      rw [betaWeight_def]
      exact (ofReal_integral_eq_lintegral_ofReal (integrableOn_beta_integrand hp0 n.natAbs)
        ((ae_restrict_mem measurableSet_Ioo).mono fun r hr ↦
          mul_nonneg (Real.rpow_nonneg (by linarith [hr.2]) _) (pow_nonneg hr.1.le _))).symm
    rw [hbeta, ← ENNReal.ofReal_mul hbeta_nn]
  · exact fun n ↦ ((ENNReal.measurable_ofReal.comp
      (((measurable_const.sub measurable_id).pow_const (2 * p - 1)).mul
        (measurable_id.pow_const n.natAbs))).mul measurable_const).aemeasurable

/-! ### Weighted Dirichlet kernel bound via Abel summation -/

private theorem rieszEnergyKernel_top_of_one_sub_fourier_eq_zero {p : ℝ} (hp1 : p < 1 / 2)
    {t : AddCircle (1 : ℝ)} (ht : (fourier (T := (1 : ℝ)) 1 t : ℂ) = 1) :
    rieszEnergyKernel p t = ⊤ := by
  rw [rieszEnergyKernel_def]
  have hge : ∀ n : ℕ, ENNReal.ofReal ((2 : ℝ) ^ (2 * p - 2) *
        ((2 : ℝ) ^ (1 - 2 * p)) ^ (n + 2)) ≤
      ∫⁻ r in Set.Ioo (0 : ℝ) 1,
        ENNReal.ofReal ((1 - r) ^ (2 * p - 1) * poissonKernel r t) := fun n ↦ by
    set ε : ℝ := (1 / 2 : ℝ) ^ (n + 2)
    have hε_pos : 0 < ε := by positivity
    have hε_le : 2 * ε ≤ 1 / 2 := by
      have : (1 / 2 : ℝ) ^ (n + 2) ≤ (1 / 2 : ℝ) ^ 2 :=
        pow_le_pow_of_le_one (by norm_num) (by norm_num) (by omega)
      linarith
    have hsub : Set.Ioo (1 - 2 * ε) (1 - ε) ⊆ Set.Ioo (0 : ℝ) 1 := fun r hr ↦
      ⟨by linarith [hr.1], by linarith [hr.2]⟩
    calc ENNReal.ofReal ((2 : ℝ) ^ (2 * p - 2) * ((2 : ℝ) ^ (1 - 2 * p)) ^ (n + 2))
        = ENNReal.ofReal ((2 * ε) ^ (2 * p - 2)) * ENNReal.ofReal ε := by
            rw [← ENNReal.ofReal_mul (Real.rpow_nonneg (by positivity) _)]
            congr 1
            rw [Real.mul_rpow (by norm_num) hε_pos.le, mul_assoc,
              ← Real.rpow_add_one hε_pos.ne', show (2 * p - 2 + 1 : ℝ) = -(1 - 2 * p) by ring,
              Real.rpow_neg hε_pos.le, show ε = ((2 : ℝ) ^ (n + 2))⁻¹ by simp [ε],
              Real.inv_rpow (by positivity), inv_inv, ← Real.rpow_natCast,
              ← Real.rpow_mul (by norm_num), mul_comm (1 - 2 * p),
              Real.rpow_mul (by norm_num), Real.rpow_natCast]
      _ = ∫⁻ _ in Set.Ioo (1 - 2 * ε) (1 - ε), ENNReal.ofReal ((2 * ε) ^ (2 * p - 2)) := by
            rw [setLIntegral_const, Real.volume_Ioo, show (1 - ε) - (1 - 2 * ε) = ε by ring]
      _ ≤ ∫⁻ r in Set.Ioo (1 - 2 * ε) (1 - ε),
            ENNReal.ofReal ((1 - r) ^ (2 * p - 1) * poissonKernel r t) := by
            refine lintegral_mono_ae ((ae_restrict_mem measurableSet_Ioo).mono fun r hr ↦
              ENNReal.ofReal_le_ofReal ?_)
            have h1r_pos : 0 < 1 - r := by linarith [hr.2]
            have hr0 : 0 < r := by linarith [hr.1, hε_le]
            have hP_ge : (1 - r)⁻¹ ≤ poissonKernel r t := by
              rw [poissonKernel_def, ht, mul_one,
                show (1 : ℂ) - (r : ℂ) = ((1 - r : ℝ) : ℂ) by push_cast; rfl,
                Complex.norm_real, Real.norm_of_nonneg h1r_pos.le, inv_eq_one_div,
                le_div_iff₀ (by positivity)]
              have : 1 / (1 - r) * (1 - r) ^ 2 = 1 - r := by field_simp [h1r_pos.ne']
              nlinarith
            calc (2 * ε) ^ (2 * p - 2)
                ≤ (1 - r) ^ (2 * p - 2) :=
                  Real.rpow_le_rpow_of_nonpos h1r_pos (by linarith [hr.1]) (by linarith)
              _ = (1 - r) ^ (2 * p - 1) * (1 - r)⁻¹ := by
                  rw [show (2 * p - 2 : ℝ) = (2 * p - 1) + (-1) by ring,
                    Real.rpow_add h1r_pos, Real.rpow_neg_one]
              _ ≤ (1 - r) ^ (2 * p - 1) * poissonKernel r t :=
                  mul_le_mul_of_nonneg_left hP_ge (Real.rpow_nonneg h1r_pos.le _)
      _ ≤ ∫⁻ r in Set.Ioo (0 : ℝ) 1,
            ENNReal.ofReal ((1 - r) ^ (2 * p - 1) * poissonKernel r t) :=
            lintegral_mono_set hsub
  by_contra hne
  have htend : Tendsto (fun n : ℕ ↦ (2 : ℝ) ^ (2 * p - 2) *
      ((2 : ℝ) ^ (1 - 2 * p)) ^ (n + 2)) atTop atTop :=
    Filter.Tendsto.const_mul_atTop (Real.rpow_pos_of_pos (by norm_num) _)
      ((tendsto_pow_atTop_atTop_of_one_lt
        (Real.one_lt_rpow (by norm_num) (by linarith))).comp (tendsto_add_atTop_nat 2))
  obtain ⟨n, hn⟩ := (htend.eventually_gt_atTop (∫⁻ r in Set.Ioo (0 : ℝ) 1,
    ENNReal.ofReal ((1 - r) ^ (2 * p - 1) * poissonKernel r t)).toReal).exists
  linarith [(ENNReal.ofReal_le_iff_le_toReal hne).mp (hge n)]

private theorem rieszEnergyKernel_ge_of_delta_pos {p : ℝ} (hp0 : 0 < p) (hp1 : p < 1 / 2)
    (t : AddCircle (1 : ℝ))
    (hδ : 0 < ‖(1 : ℂ) - (fourier (T := (1 : ℝ)) 1 t : ℂ)‖) :
    ENNReal.ofReal ((1 / 100 : ℝ) *
        ‖(1 : ℂ) - (fourier (T := (1 : ℝ)) 1 t : ℂ)‖ ^ (2 * p - 1)) ≤
      rieszEnergyKernel p t := by
  set δ : ℝ := ‖(1 : ℂ) - (fourier (T := (1 : ℝ)) 1 t : ℂ)‖
  have hδ2 : δ ≤ 2 := (norm_sub_le _ _).trans_eq (by rw [norm_one, norm_fourier_eq]; norm_num)
  rw [rieszEnergyKernel_def]
  calc ENNReal.ofReal ((1 / 100 : ℝ) * δ ^ (2 * p - 1))
      ≤ ENNReal.ofReal ((δ / 4) ^ (2 * p - 1) * (2 / (25 * δ))) * ENNReal.ofReal (δ / 8) := by
          rw [← ENNReal.ofReal_mul (by positivity)]
          refine ENNReal.ofReal_le_ofReal ?_
          have hpow : δ ^ (2 * p - 1) ≤ (δ / 4) ^ (2 * p - 1) :=
            Real.rpow_le_rpow_of_nonpos (by linarith) (by linarith) (by linarith)
          rw [show (δ / 4) ^ (2 * p - 1) * (2 / (25 * δ)) * (δ / 8) =
              (1 / 100 : ℝ) * (δ / 4) ^ (2 * p - 1) by field_simp [hδ.ne']; ring]
          nlinarith
    _ = ∫⁻ _ in Set.Ioo (1 - δ / 4) (1 - δ / 8),
          ENNReal.ofReal ((δ / 4) ^ (2 * p - 1) * (2 / (25 * δ))) := by
          rw [setLIntegral_const, Real.volume_Ioo,
            show (1 - δ / 8) - (1 - δ / 4) = δ / 8 by ring]
    _ ≤ ∫⁻ r in Set.Ioo (1 - δ / 4) (1 - δ / 8),
          ENNReal.ofReal ((1 - r) ^ (2 * p - 1) * poissonKernel r t) := by
          refine lintegral_mono_ae ((ae_restrict_mem measurableSet_Ioo).mono fun r hr ↦
            ENNReal.ofReal_le_ofReal ?_)
          have hr0 : 0 ≤ r := by linarith [hr.1]
          have hpow : (δ / 4) ^ (2 * p - 1) ≤ (1 - r) ^ (2 * p - 1) :=
            Real.rpow_le_rpow_of_nonpos (by linarith [hr.2]) (by linarith [hr.1]) (by linarith)
          have hnorm_le : ‖(1 : ℂ) - (r : ℂ) * (fourier (T := (1 : ℝ)) 1 t : ℂ)‖ ≤ 5 * δ / 4 := by
            rw [show (1 : ℂ) - (r : ℂ) * (fourier (T := (1 : ℝ)) 1 t : ℂ) =
                ((1 - r : ℝ) : ℂ) + (r : ℂ) * (1 - (fourier (T := (1 : ℝ)) 1 t : ℂ)) by
              push_cast; ring]
            refine (norm_add_le _ _).trans ?_
            rw [Complex.norm_real, Real.norm_of_nonneg (by linarith [hr.2]), norm_mul,
              Complex.norm_real, Real.norm_of_nonneg hr0]
            nlinarith [hr.1, hr.2]
          have hP_ge : 2 / (25 * δ) ≤ poissonKernel r t := by
            rw [poissonKernel_def]
            have hden_pos : 0 < ‖(1 : ℂ) - (r : ℂ) * (fourier (T := (1 : ℝ)) 1 t : ℂ)‖ ^ 2 := by
              have htri := norm_sub_norm_le (1 : ℂ) ((r : ℂ) * (fourier (T := (1 : ℝ)) 1 t : ℂ))
              rw [norm_one, norm_mul, Complex.norm_real, Real.norm_of_nonneg hr0,
                norm_fourier_eq, mul_one] at htri
              have hpos : 0 < ‖(1 : ℂ) - (r : ℂ) * (fourier (T := (1 : ℝ)) 1 t : ℂ)‖ := by
                linarith [hr.2]
              positivity
            calc 2 / (25 * δ) = (δ / 8) / (5 * δ / 4) ^ 2 := by field_simp [hδ.ne']; ring
              _ ≤ (1 - r ^ 2) / (5 * δ / 4) ^ 2 :=
                    div_le_div_of_nonneg_right (by nlinarith [hr.1, hr.2]) (by positivity)
              _ ≤ (1 - r ^ 2) / ‖(1 : ℂ) - (r : ℂ) * (fourier (T := (1 : ℝ)) 1 t : ℂ)‖ ^ 2 :=
                    div_le_div_of_nonneg_left (by nlinarith [hr.1, hr.2]) hden_pos
                      (sq_le_sq' (by linarith [norm_nonneg ((1 : ℂ) - (r : ℂ) *
                        (fourier (T := (1 : ℝ)) 1 t : ℂ))]) hnorm_le)
          exact mul_le_mul hpow hP_ge (by positivity) (Real.rpow_nonneg (by linarith [hr.2]) _)
    _ ≤ ∫⁻ r in Set.Ioo (0 : ℝ) 1,
          ENNReal.ofReal ((1 - r) ^ (2 * p - 1) * poissonKernel r t) :=
          lintegral_mono_set fun r hr ↦ ⟨by linarith [hr.1], by linarith [hr.2]⟩

private theorem Icc_succ_eq_insert {a b : ℕ} (h : a ≤ b + 1) :
    Finset.Icc a (b + 1) = insert (b + 1) (Finset.Icc a b) := by
  ext j; simp only [Finset.mem_Icc, Finset.mem_insert]; omega

private theorem norm_geom_sum_Icc_le {u : ℂ} (hu : ‖u‖ = 1) (hδ : 0 < ‖(1 : ℂ) - u‖) (m : ℕ) :
    ‖∑ k ∈ Finset.Icc 1 m, u ^ k‖ ≤ 2 / ‖(1 : ℂ) - u‖ := by
  have htel : ((1 : ℂ) - u) * ∑ k ∈ Finset.Icc 1 m, u ^ k = u - u ^ (m + 1) := by
    induction m with
    | zero => simp
    | succ m ih =>
      rw [Icc_succ_eq_insert (by omega), Finset.sum_insert (by simp), mul_add, ih]; ring
  refine (le_div_iff₀' hδ).mpr ?_
  rw [← norm_mul, htel]
  exact (norm_sub_le _ _).trans_eq (by rw [norm_pow, hu, one_pow]; norm_num)

private theorem sum_rpow_neg_two_mul_le {p : ℝ} (hp0 : 0 < p) (hp1 : p < 1 / 2) (M : ℕ) :
    ∑ k ∈ Finset.Icc 1 M, (k : ℝ) ^ (-2 * p) ≤ (M : ℝ) ^ (1 - 2 * p) / (1 - 2 * p) := by
  set α : ℝ := 1 - 2 * p
  have hα0 : 0 < α := by linarith
  have hstep : ∀ k : ℕ, 1 ≤ k →
      (k : ℝ) ^ (-2 * p) ≤ ((k : ℝ) ^ α - ((k - 1 : ℕ) : ℝ) ^ α) / α := fun k hk ↦ by
    rw [le_div_iff₀ hα0]
    rcases eq_or_lt_of_le hk with rfl | hk2
    · simp only [Nat.cast_one, Real.one_rpow, Nat.sub_self, Nat.cast_zero,
        Real.zero_rpow hα0.ne', sub_zero]; linarith
    · have hk1_pos : (0 : ℝ) < ((k - 1 : ℕ) : ℝ) := by exact_mod_cast (show 0 < k - 1 by omega)
      have hk1_lt : ((k - 1 : ℕ) : ℝ) < (k : ℝ) := by exact_mod_cast (show k - 1 < k by omega)
      obtain ⟨c, hc, hslope⟩ := exists_hasDerivAt_eq_slope (fun y : ℝ ↦ y ^ α)
        (fun x ↦ α * x ^ (α - 1)) hk1_lt
        (ContinuousOn.rpow_const continuousOn_id fun x hx ↦
          Or.inl (lt_of_lt_of_le hk1_pos hx.1).ne')
        (fun x hx ↦ by simpa using Real.hasDerivAt_rpow_const (Or.inl (lt_trans hk1_pos hx.1).ne'))
      rw [show (k : ℝ) - ((k - 1 : ℕ) : ℝ) = 1 by
        rw [Nat.cast_sub (by omega : 1 ≤ k), Nat.cast_one]; ring, div_one] at hslope
      have hpow : (k : ℝ) ^ (-2 * p) ≤ c ^ (α - 1) := by
        rw [show α - 1 = -2 * p by ring]
        exact Real.rpow_le_rpow_of_nonpos (lt_trans hk1_pos hc.1) hc.2.le (by linarith)
      rw [← hslope]; nlinarith
  have htel : ∀ M : ℕ, ∑ k ∈ Finset.Icc 1 M, (((k : ℝ) ^ α - ((k - 1 : ℕ) : ℝ) ^ α) / α) =
      (M : ℝ) ^ α / α := fun M ↦ by
    induction M with
    | zero => simp [Real.zero_rpow hα0.ne']
    | succ M ih =>
      rw [Icc_succ_eq_insert (by omega), Finset.sum_insert (by simp), ih, Nat.add_sub_cancel]; ring
  exact (Finset.sum_le_sum fun k hk ↦ hstep k (Finset.mem_Icc.mp hk).1).trans_eq (htel M)

private theorem abel_tail_bound {w : ℕ → ℝ} {e : ℕ → ℂ} {B : ℝ}
    (hw_nonneg : ∀ k, 0 ≤ w k) (hw_anti : ∀ k, w (k + 1) ≤ w k)
    (hD : ∀ m : ℕ, ‖∑ k ∈ Finset.Icc 1 m, e k‖ ≤ B) (M L : ℕ) (hML : M < L) :
    ‖∑ k ∈ Finset.Icc (M + 1) L, (w k : ℂ) * e k‖ ≤ 2 * B * w (M + 1) := by
  let D : ℕ → ℂ := fun m ↦ ∑ k ∈ Finset.Icc 1 m, e k
  have hD_step : ∀ m : ℕ, e (m + 1) = D (m + 1) - D m := fun m ↦ by
    have hnot : m + 1 ∉ Finset.Icc 1 m := by simp only [Finset.mem_Icc]; omega
    simp only [D, Icc_succ_eq_insert (a := 1) (b := m) (by omega), Finset.sum_insert hnot]; ring
  have hIcc_ins : ∀ N, M < N → Finset.Icc (M + 1) N = insert N (Finset.Icc (M + 1) (N - 1)) :=
    fun N hMN ↦ by
      simpa [Nat.sub_add_cancel (by omega : 1 ≤ N)] using
        Icc_succ_eq_insert (a := M + 1) (b := N - 1) (by omega)
  have habel : ∀ N : ℕ, M < N →
      ∑ k ∈ Finset.Icc (M + 1) N, (w k : ℂ) * e k = (w N : ℂ) * D N - (w (M + 1) : ℂ) * D M +
          ∑ k ∈ Finset.Icc (M + 1) (N - 1), ((w k - w (k + 1) : ℝ) : ℂ) * D k := fun N hMN ↦ by
    induction N with
    | zero => omega
    | succ N ih =>
      rcases eq_or_lt_of_le (Nat.le_of_lt_succ hMN) with rfl | hlt
      · rw [Finset.Icc_self, Finset.sum_singleton, Nat.add_sub_cancel,
          Finset.Icc_eq_empty (by omega), Finset.sum_empty, add_zero, hD_step M]; ring
      · rw [Icc_succ_eq_insert (by omega), Finset.sum_insert (by simp), ih hlt, Nat.add_sub_cancel,
          hIcc_ins N hlt, Finset.sum_insert (by simp only [Finset.mem_Icc]; omega), hD_step N]
        push_cast; ring
  have htel : ∀ N : ℕ, M < N →
      ∑ k ∈ Finset.Icc (M + 1) (N - 1), (w k - w (k + 1)) = w (M + 1) - w N := fun N hMN ↦ by
    induction N with
    | zero => omega
    | succ N ih =>
      rcases eq_or_lt_of_le (Nat.le_of_lt_succ hMN) with rfl | hlt
      · simp
      · rw [Nat.add_sub_cancel, hIcc_ins N hlt,
          Finset.sum_insert (by simp only [Finset.mem_Icc]; omega), ih hlt]; ring
  rw [habel L hML]
  have ht1 : ‖(w L : ℂ) * D L‖ ≤ w L * B := by
    rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (hw_nonneg L)]
    exact mul_le_mul_of_nonneg_left (hD L) (hw_nonneg L)
  have ht2 : ‖(w (M + 1) : ℂ) * D M‖ ≤ w (M + 1) * B := by
    rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (hw_nonneg (M + 1))]
    exact mul_le_mul_of_nonneg_left (hD M) (hw_nonneg (M + 1))
  have ht3 : ‖∑ k ∈ Finset.Icc (M + 1) (L - 1), ((w k - w (k + 1) : ℝ) : ℂ) * D k‖ ≤
      (w (M + 1) - w L) * B := by
    calc _ ≤ ∑ k ∈ Finset.Icc (M + 1) (L - 1), (w k - w (k + 1)) * B :=
          (norm_sum_le _ _).trans (Finset.sum_le_sum fun k _ ↦ by
            rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (by linarith [hw_anti k])]
            exact mul_le_mul_of_nonneg_left (hD k) (by linarith [hw_anti k]))
      _ = (w (M + 1) - w L) * B := by rw [← Finset.sum_mul, htel L hML]
  linarith [norm_add_le ((w L : ℂ) * D L - (w (M + 1) : ℂ) * D M)
    (∑ k ∈ Finset.Icc (M + 1) (L - 1), ((w k - w (k + 1) : ℝ) : ℂ) * D k),
    norm_sub_le ((w L : ℂ) * D L) ((w (M + 1) : ℂ) * D M)]

/-- Uniform domination of `weightedDirichlet p L t` by `rieszEnergyKernel p t` for `0 < p < 1/2`. -/
theorem weightedDirichlet_le_rieszEnergyKernel {p : ℝ} (hp0 : 0 < p) (hp1 : p < 1 / 2) :
    ∃ C₁ : ℝ, 0 < C₁ ∧ ∀ (L : ℕ) (t : AddCircle (1 : ℝ)),
      ENNReal.ofReal ‖weightedDirichlet p L t‖ ≤ ENNReal.ofReal C₁ * rieszEnergyKernel p t := by
  have h12p : 0 < 1 - 2 * p := by linarith
  have hC₁_pos : 0 < 100 * (10 + 4 / (1 - 2 * p)) := by positivity
  refine ⟨100 * (10 + 4 / (1 - 2 * p)), hC₁_pos, fun L t ↦ ?_⟩
  set δ : ℝ := ‖(1 : ℂ) - (fourier (T := (1 : ℝ)) 1 t : ℂ)‖
  by_cases hδ0 : δ = 0
  · rw [rieszEnergyKernel_top_of_one_sub_fourier_eq_zero hp1
        (sub_eq_zero.mp (norm_eq_zero.mp hδ0)).symm,
      ENNReal.mul_top (ENNReal.ofReal_pos.mpr hC₁_pos).ne']
    exact le_top
  · have hδ : 0 < δ := lt_of_le_of_ne (norm_nonneg _) (Ne.symm hδ0)
    have hδ2 : δ ≤ 2 := (norm_sub_le _ _).trans_eq (by rw [norm_one, norm_fourier_eq]; norm_num)
    let w : ℕ → ℝ := fun k ↦ (1 + (k : ℝ) ^ 2) ^ (-p)
    let e : ℕ → ℂ := fun k ↦
      (fourier (T := (1 : ℝ)) (k : ℤ) t : ℂ) + (fourier (T := (1 : ℝ)) (-(k : ℤ)) t : ℂ)
    have hdecomp : weightedDirichlet p L t = (1 : ℂ) + ∑ k ∈ Finset.Icc 1 L, (w k : ℂ) * e k := by
      rw [weightedDirichlet_def, show Finset.Icc (-(L : ℤ)) (L : ℤ) =
          insert (0 : ℤ) (Finset.Icc (1 : ℤ) (L : ℤ) ∪ Finset.Icc (-(L : ℤ)) (-1 : ℤ)) by
        ext k; simp only [Finset.mem_Icc, Finset.mem_insert, Finset.mem_union]; omega,
        Finset.sum_insert (by simp), Finset.sum_union (Finset.disjoint_left.mpr fun k hk1 hk2 ↦ by
          simp only [Finset.mem_Icc] at hk1 hk2; omega)]
      have hpos : ∑ k ∈ Finset.Icc (1 : ℤ) (L : ℤ), (((1 + (k : ℝ) ^ 2) ^ (-p) : ℝ) : ℂ) *
            (fourier (T := (1 : ℝ)) k t : ℂ) =
          ∑ k ∈ Finset.Icc 1 L, (w k : ℂ) * (fourier (T := (1 : ℝ)) (k : ℤ) t : ℂ) :=
        (Finset.sum_nbij (fun k : ℕ ↦ (k : ℤ)) (fun _ hk ↦ by simp_all [Finset.mem_Icc])
          (fun _ _ _ _ h ↦ Int.ofNat.inj h)
          (fun k hk ↦ ⟨k.toNat, by simp only [Finset.mem_coe, Finset.mem_Icc] at hk ⊢; omega,
            by simp only [Finset.mem_coe, Finset.mem_Icc] at hk; dsimp; omega⟩)
          (fun _ _ ↦ by simp [w])).symm
      have hneg : ∑ k ∈ Finset.Icc (-(L : ℤ)) (-1 : ℤ), (((1 + (k : ℝ) ^ 2) ^ (-p) : ℝ) : ℂ) *
            (fourier (T := (1 : ℝ)) k t : ℂ) =
          ∑ k ∈ Finset.Icc 1 L, (w k : ℂ) * (fourier (T := (1 : ℝ)) (-(k : ℤ)) t : ℂ) :=
        (Finset.sum_nbij (fun k : ℕ ↦ -(k : ℤ)) (fun _ hk ↦ by simp_all [Finset.mem_Icc])
          (fun _ _ _ _ h ↦ by dsimp at h; omega)
          (fun k hk ↦ ⟨(-k).toNat, by simp only [Finset.mem_coe, Finset.mem_Icc] at hk ⊢; omega,
            by simp only [Finset.mem_coe, Finset.mem_Icc] at hk; dsimp; omega⟩)
          (fun _ _ ↦ by simp [w])).symm
      rw [hpos, hneg]
      simp only [Int.cast_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, add_zero,
        Real.one_rpow, Complex.ofReal_one, fourier_zero, mul_one, ← Finset.sum_add_distrib,
        ← mul_add, e]
    set M : ℕ := min L ⌊2 / δ⌋₊
    have hML_le : M ≤ L := Nat.min_le_left _ _
    have hsplit : ∑ k ∈ Finset.Icc 1 L, (w k : ℂ) * e k =
        (∑ k ∈ Finset.Icc 1 M, (w k : ℂ) * e k) + ∑ k ∈ Finset.Icc (M + 1) L, (w k : ℂ) * e k := by
      rw [show Finset.Icc 1 L = Finset.Icc 1 M ∪ Finset.Icc (M + 1) L by
        ext k; simp only [Finset.mem_Icc, Finset.mem_union]; omega,
        Finset.sum_union (Finset.disjoint_left.mpr fun k hk1 hk2 ↦ by
          simp only [Finset.mem_Icc] at hk1 hk2; omega)]
    have hw_le : ∀ k : ℕ, 1 ≤ k → w k ≤ (k : ℝ) ^ (-2 * p) := fun k hk ↦ by
      have hkpos : (0 : ℝ) < (k : ℝ) := by exact_mod_cast hk
      calc (1 + (k : ℝ) ^ 2) ^ (-p) ≤ ((k : ℝ) ^ 2) ^ (-p) :=
            Real.rpow_le_rpow_of_nonpos (by positivity) (by linarith) (by linarith)
        _ = (k : ℝ) ^ (-2 * p) := by
            rw [← Real.rpow_natCast (k : ℝ) 2, ← Real.rpow_mul hkpos.le]; ring_nf
    have hhead : ‖∑ k ∈ Finset.Icc 1 M, (w k : ℂ) * e k‖ ≤ (4 / (1 - 2 * p)) * δ ^ (2 * p - 1) := by
      have h1 : ‖∑ k ∈ Finset.Icc 1 M, (w k : ℂ) * e k‖ ≤
          2 * ∑ k ∈ Finset.Icc 1 M, (k : ℝ) ^ (-2 * p) := by
        rw [Finset.mul_sum]
        refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun k hk ↦ ?_)
        have he2 : ‖e k‖ ≤ 2 :=
          (norm_add_le _ _).trans_eq (by rw [norm_fourier_eq, norm_fourier_eq]; norm_num)
        have hwk : (1 + (k : ℝ) ^ 2) ^ (-p) ≤ (k : ℝ) ^ (-2 * p) :=
          hw_le k (Finset.mem_Icc.mp hk).1
        rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (Real.rpow_nonneg (by positivity) _)]
        exact (mul_le_mul hwk he2 (norm_nonneg _)
          (Real.rpow_nonneg (by positivity) _)).trans_eq (mul_comm _ 2)
      have hM_le : (M : ℝ) ≤ 2 / δ :=
        (by exact_mod_cast Nat.min_le_right L ⌊2 / δ⌋₊ : (M : ℝ) ≤ (⌊2 / δ⌋₊ : ℝ)).trans
          (Nat.floor_le (by positivity))
      have hM_pow : (M : ℝ) ^ (1 - 2 * p) ≤ 2 * δ ^ (2 * p - 1) :=
        (Real.rpow_le_rpow (Nat.cast_nonneg M) hM_le h12p.le).trans <| by
          rw [div_eq_mul_inv, Real.mul_rpow (by norm_num) (by positivity), Real.inv_rpow hδ.le,
            ← Real.rpow_neg hδ.le, show -(1 - 2 * p) = 2 * p - 1 by ring]
          have h2p : (2 : ℝ) ^ (1 - 2 * p) ≤ 2 := by
            simpa using Real.rpow_le_rpow_of_exponent_le (by norm_num : (1 : ℝ) ≤ 2)
              (by linarith : 1 - 2 * p ≤ 1)
          exact mul_le_mul_of_nonneg_right h2p (Real.rpow_nonneg hδ.le _)
      calc ‖∑ k ∈ Finset.Icc 1 M, (w k : ℂ) * e k‖
          ≤ 2 * ((M : ℝ) ^ (1 - 2 * p) / (1 - 2 * p)) := by
            linarith [sum_rpow_neg_two_mul_le hp0 hp1 M]
        _ ≤ 2 * ((2 * δ ^ (2 * p - 1)) / (1 - 2 * p)) := by gcongr
        _ = (4 / (1 - 2 * p)) * δ ^ (2 * p - 1) := by ring
    have htail : ‖∑ k ∈ Finset.Icc (M + 1) L, (w k : ℂ) * e k‖ ≤ 8 * δ ^ (2 * p - 1) := by
      by_cases hML : M < L
      · have hMeq : M = ⌊2 / δ⌋₊ := by
          have : L ≤ ⌊2 / δ⌋₊ → M = L := min_eq_left
          have : ⌊2 / δ⌋₊ ≤ L → M = ⌊2 / δ⌋₊ := min_eq_right; omega
        have hD : ∀ m : ℕ, ‖∑ k ∈ Finset.Icc 1 m, e k‖ ≤ 4 / δ := fun m ↦ by
          rw [show ∑ k ∈ Finset.Icc 1 m, e k =
              (∑ k ∈ Finset.Icc 1 m, (fourier (T := (1 : ℝ)) 1 t : ℂ) ^ k) +
              (∑ k ∈ Finset.Icc 1 m, (starRingEnd ℂ (fourier (T := (1 : ℝ)) 1 t : ℂ)) ^ k) by
            rw [← Finset.sum_add_distrib]
            exact Finset.sum_congr rfl fun k _ ↦ by
              simp only [e, fourier_natCast_eq_pow, fourier_neg_natCast_eq_pow]]
          have h1 : ‖∑ k ∈ Finset.Icc 1 m, (fourier (T := (1 : ℝ)) 1 t : ℂ) ^ k‖ ≤ 2 / δ :=
            norm_geom_sum_Icc_le (norm_fourier_eq 1 t) hδ m
          have hconj_δ : ‖(1 : ℂ) - starRingEnd ℂ (fourier (T := (1 : ℝ)) 1 t : ℂ)‖ = δ := by
            rw [show (1 : ℂ) - starRingEnd ℂ (fourier (T := (1 : ℝ)) 1 t : ℂ) =
                starRingEnd ℂ ((1 : ℂ) - (fourier (T := (1 : ℝ)) 1 t : ℂ)) by simp,
              RCLike.norm_conj]
          have h2 := norm_geom_sum_Icc_le (by rw [RCLike.norm_conj, norm_fourier_eq])
            (hconj_δ.symm ▸ hδ) m
          rw [hconj_δ] at h2
          exact (norm_add_le _ _).trans ((add_le_add h1 h2).trans_eq (by ring))
        have habel := abel_tail_bound (w := w) (fun _ ↦ Real.rpow_nonneg (by positivity) _)
          (fun k ↦ Real.rpow_le_rpow_of_nonpos (by positivity)
            (by push_cast; nlinarith [Nat.cast_nonneg (α := ℝ) k]) (by linarith)) hD M L hML
        have hM1_gt : 1 / δ ≤ ((M + 1 : ℕ) : ℝ) := by
          have := Nat.lt_floor_add_one (2 / δ)
          have : 1 / δ ≤ 2 / δ := by gcongr; norm_num
          rw [hMeq]; push_cast; linarith
        have hw_bound : w (M + 1) ≤ δ ^ (2 * p) :=
          (hw_le (M + 1) (by omega)).trans <|
            (Real.rpow_le_rpow_of_nonpos (by positivity) hM1_gt (by linarith)).trans_eq <| by
              rw [one_div, Real.inv_rpow hδ.le, ← Real.rpow_neg hδ.le]; congr 1; ring
        calc ‖∑ k ∈ Finset.Icc (M + 1) L, (w k : ℂ) * e k‖
            ≤ 2 * (4 / δ) * w (M + 1) := habel
          _ ≤ 2 * (4 / δ) * δ ^ (2 * p) := mul_le_mul_of_nonneg_left hw_bound (by positivity)
          _ = 8 * δ ^ (2 * p - 1) := by
              rw [show (2 * p - 1 : ℝ) = 2 * p + (-1) by ring, Real.rpow_add hδ,
                Real.rpow_neg_one]; ring
      · rw [Finset.Icc_eq_empty (by omega), Finset.sum_empty, norm_zero]; positivity
    have hconst1 : (1 : ℝ) ≤ 2 * δ ^ (2 * p - 1) := by
      have h2le := Real.rpow_le_rpow_of_nonpos hδ hδ2 (by linarith : 2 * p - 1 ≤ 0)
      have h2mul : (1 : ℝ) ≤ 2 * (2 : ℝ) ^ (2 * p - 1) := by
        rw [show (2 : ℝ) * (2 : ℝ) ^ (2 * p - 1) = (2 : ℝ) ^ (2 * p) by
          rw [mul_comm, ← Real.rpow_add_one (by norm_num : (2 : ℝ) ≠ 0)]; congr 1; ring]
        exact Real.one_le_rpow (by norm_num) (by linarith)
      linarith
    have htotal : ‖weightedDirichlet p L t‖ ≤ (10 + 4 / (1 - 2 * p)) * δ ^ (2 * p - 1) := by
      rw [hdecomp, hsplit]
      have htri1 := norm_add_le (1 : ℂ) ((∑ k ∈ Finset.Icc 1 M, (w k : ℂ) * e k) +
        ∑ k ∈ Finset.Icc (M + 1) L, (w k : ℂ) * e k)
      have htri2 := norm_add_le (∑ k ∈ Finset.Icc 1 M, (w k : ℂ) * e k)
        (∑ k ∈ Finset.Icc (M + 1) L, (w k : ℂ) * e k)
      rw [norm_one] at htri1; linarith
    calc ENNReal.ofReal ‖weightedDirichlet p L t‖
        ≤ ENNReal.ofReal ((10 + 4 / (1 - 2 * p)) * δ ^ (2 * p - 1)) :=
          ENNReal.ofReal_le_ofReal htotal
      _ = ENNReal.ofReal (100 * (10 + 4 / (1 - 2 * p))) *
            ENNReal.ofReal ((1 / 100 : ℝ) * δ ^ (2 * p - 1)) := by
          rw [← ENNReal.ofReal_mul hC₁_pos.le]; congr 1; ring
      _ ≤ ENNReal.ofReal (100 * (10 + 4 / (1 - 2 * p))) * rieszEnergyKernel p t := by
          gcongr; exact rieszEnergyKernel_ge_of_delta_pos hp0 hp1 t hδ

/-! ### Beurling–Salem–Zygmund maximal inequality -/

private noncomputable def argmaxPartialSum (c : ℤ → ℂ) : ℕ → AddCircle (1 : ℝ) → ℕ
  | 0, _ => 0
  | M + 1, x =>
    if ‖trigPartialSum c (argmaxPartialSum c M x) x‖ ≤ ‖trigPartialSum c (M + 1) x‖ then M + 1
    else argmaxPartialSum c M x

private theorem argmaxPartialSum_le (c : ℤ → ℂ) (M : ℕ) (x : AddCircle (1 : ℝ)) :
    argmaxPartialSum c M x ≤ M := by
  induction M with
  | zero => simp [argmaxPartialSum]
  | succ M ih => simp only [argmaxPartialSum]; split_ifs <;> omega

private theorem le_norm_trigPartialSum_argmax (c : ℤ → ℂ) (M : ℕ) (x : AddCircle (1 : ℝ))
    {k : ℕ} (hk : k ≤ M) :
    ‖trigPartialSum c k x‖ ≤ ‖trigPartialSum c (argmaxPartialSum c M x) x‖ := by
  induction M with
  | zero => obtain rfl := Nat.eq_zero_of_le_zero hk; simp [argmaxPartialSum]
  | succ M ih =>
    simp only [argmaxPartialSum]; split_ifs with h <;> rcases eq_or_lt_of_le hk with rfl | hlt
    · exact le_rfl
    · exact (ih (Nat.le_of_lt_succ hlt)).trans h
    · linarith
    · exact ih (Nat.le_of_lt_succ hlt)

private theorem measurable_trigPartialSum (c : ℤ → ℂ) (k : ℕ) :
    Measurable (fun x : AddCircle (1 : ℝ) ↦ trigPartialSum c k x) := by
  simp_rw [trigPartialSum_def]
  exact Finset.measurable_sum _ fun n _ ↦
    measurable_const.mul (fourier (T := (1 : ℝ)) n).continuous.measurable

private theorem measurable_argmaxPartialSum (c : ℤ → ℂ) (M : ℕ) :
    Measurable (argmaxPartialSum c M) ∧
      Measurable (fun x ↦ trigPartialSum c (argmaxPartialSum c M x) x) := by
  induction M with
  | zero => exact ⟨measurable_const, measurable_trigPartialSum c 0⟩
  | succ M ih =>
    have hset : MeasurableSet {x : AddCircle (1 : ℝ) |
        ‖trigPartialSum c (argmaxPartialSum c M x) x‖ ≤ ‖trigPartialSum c (M + 1) x‖} :=
      measurableSet_le ih.2.norm (measurable_trigPartialSum c (M + 1)).norm
    refine ⟨Measurable.ite hset measurable_const ih.1, ?_⟩
    have heq : (fun x ↦ trigPartialSum c (argmaxPartialSum c (M + 1) x) x) =
        Set.piecewise {x | ‖trigPartialSum c (argmaxPartialSum c M x) x‖ ≤
          ‖trigPartialSum c (M + 1) x‖} (fun x ↦ trigPartialSum c (M + 1) x)
          (fun x ↦ trigPartialSum c (argmaxPartialSum c M x) x) := by
      ext x; simp only [argmaxPartialSum, Set.piecewise, Set.mem_ofPred_eq]; split_ifs <;> rfl
    rw [heq]; exact Measurable.piecewise hset (measurable_trigPartialSum c (M + 1)) ih.2

private theorem norm_weightedDirichlet_le {p : ℝ} (hp0 : 0 < p) (L : ℕ) (t : AddCircle (1 : ℝ)) :
    ‖weightedDirichlet p L t‖ ≤ 2 * (L : ℝ) + 1 := by
  rw [weightedDirichlet_def]
  refine (norm_sum_le _ _).trans ?_
  calc ∑ k ∈ Finset.Icc (-(L : ℤ)) (L : ℤ),
        ‖(((1 + (k : ℝ) ^ 2) ^ (-p) : ℝ) : ℂ) * (fourier (T := (1 : ℝ)) k t : ℂ)‖
      ≤ ∑ _k ∈ Finset.Icc (-(L : ℤ)) (L : ℤ), (1 : ℝ) := Finset.sum_le_sum fun k _ ↦ by
        rw [norm_mul, Complex.norm_real,
          Real.norm_of_nonneg (Real.rpow_nonneg (by positivity) _), norm_fourier_eq, mul_one]
        exact Real.rpow_le_one_of_one_le_of_nonpos (by linarith [sq_nonneg (k : ℝ)]) (by linarith)
    _ = 2 * (L : ℝ) + 1 := by
        rw [Finset.sum_const, nsmul_eq_mul, mul_one, Int.card_Icc,
          show ((L : ℤ) + 1 - -(L : ℤ)).toNat = 2 * L + 1 by omega]; push_cast; ring

private theorem measurable_weightedDirichlet_of_le {α : Type*} [MeasurableSpace α]
    {p : ℝ} {M : ℕ} {L : α → ℕ} {φ : α → AddCircle (1 : ℝ)}
    (hL_meas : Measurable L) (hL_le : ∀ a, L a ≤ M) (hφ : Measurable φ) :
    Measurable (fun a ↦ weightedDirichlet p (L a) (φ a)) := by
  have heq : (fun a ↦ weightedDirichlet p (L a) (φ a)) =
      fun a ↦ ∑ k ∈ Finset.Icc (-(M : ℤ)) (M : ℤ),
        if k.natAbs ≤ L a then
          (((1 + (k : ℝ) ^ 2) ^ (-p) : ℝ) : ℂ) * (fourier (T := (1 : ℝ)) k (φ a) : ℂ)
        else 0 := by
    ext a; rw [weightedDirichlet_def]
    refine (Finset.sum_congr rfl fun k hk ↦ ?_).trans
      (Finset.sum_subset (fun k hk ↦ by simp only [Finset.mem_Icc] at hk ⊢; have := hL_le a; omega)
        fun k _ hnot ↦ ite_eq_right_iff.mpr fun h ↦
          (hnot (by simp only [Finset.mem_Icc]; omega)).elim)
    have hle : k.natAbs ≤ L a := by simp only [Finset.mem_Icc] at hk; omega
    exact (ite_eq_left_iff.mpr fun h ↦ (h hle).elim).symm
  rw [heq]
  exact Finset.measurable_sum _ fun k _ ↦
    Measurable.ite (measurableSet_le measurable_const hL_meas)
      (measurable_const.mul ((fourier (T := (1 : ℝ)) k).continuous.measurable.comp hφ))
      measurable_const

private theorem sobolev_maximal_finite_le {p : ℝ} (hp0 : 0 < p) (hp1 : p < 1 / 2)
    {C₁ : ℝ} (hC₁ : 0 < C₁)
    (hWD : ∀ (L : ℕ) (t : AddCircle (1 : ℝ)),
      ENNReal.ofReal ‖weightedDirichlet p L t‖ ≤ ENNReal.ofReal C₁ * rieszEnergyKernel p t)
    (μ : Measure (AddCircle (1 : ℝ))) [IsProbabilityMeasure μ] (c : ℤ → ℂ) (M : ℕ) :
    (∫⁻ x, (⨆ k ≤ M, ‖trigPartialSum c k x‖ₑ) ∂μ) ^ 2 ≤
      ENNReal.ofReal (C₁ * (1 + 1 / (2 * p))) *
        (∑' k : ℤ, ENNReal.ofReal (‖c k‖ ^ 2 * (1 + (k : ℝ) ^ 2) ^ p)) *
        (∑' n : ℤ, ENNReal.ofReal
          ((1 + (n.natAbs : ℝ)) ^ (-2 * p) * ‖circleMeasureFourier μ n‖ ^ 2)) := by
  let N : AddCircle (1 : ℝ) → ℕ := argmaxPartialSum c M
  let S : AddCircle (1 : ℝ) → ℂ := fun x ↦ trigPartialSum c (N x) x
  have hN_meas : Measurable N := (measurable_argmaxPartialSum c M).1
  have hS_meas : Measurable S := (measurable_argmaxPartialSum c M).2
  have hN_le : ∀ x, N x ≤ M := argmaxPartialSum_le c M
  have hS_int : Integrable (fun x ↦ ‖S x‖) μ :=
    Integrable.of_bound hS_meas.norm.aestronglyMeasurable
      (∑ k ∈ Finset.Icc (-(M : ℤ)) (M : ℤ), ‖c k‖)
      (Eventually.of_forall fun x ↦ by
        rw [Real.norm_of_nonneg (norm_nonneg _)]; simp only [S, trigPartialSum_def]
        refine (norm_sum_le _ _).trans <|
          (Finset.sum_congr rfl fun k _ ↦ by rw [norm_mul, norm_fourier_eq, mul_one]).trans_le <|
            Finset.sum_le_sum_of_subset_of_nonneg
              (fun k hk ↦ by simp only [Finset.mem_Icc] at hk ⊢; have := hN_le x; omega)
              (fun _ _ _ ↦ norm_nonneg _))
  have hsup_eq : ∫⁻ x, (⨆ k ≤ M, ‖trigPartialSum c k x‖ₑ) ∂μ = ENNReal.ofReal (∫ x, ‖S x‖ ∂μ) := by
    have hpt : ∀ x, (⨆ k ≤ M, ‖trigPartialSum c k x‖ₑ) = ENNReal.ofReal ‖S x‖ := fun x ↦
      le_antisymm
        (iSup₂_le fun k hk ↦ by
          rw [← ofReal_norm]
          exact ENNReal.ofReal_le_ofReal (le_norm_trigPartialSum_argmax c M x hk))
        (by rw [ofReal_norm]; exact le_iSup₂_of_le (N x) (hN_le x) le_rfl)
    simp_rw [hpt]
    exact (ofReal_integral_eq_lintegral_ofReal hS_int
      (Eventually.of_forall fun _ ↦ norm_nonneg _)).symm
  let g : AddCircle (1 : ℝ) → ℂ := fun x ↦
    if S x = 0 then 0 else starRingEnd ℂ (S x) / (‖S x‖ : ℂ)
  have hg_meas : Measurable g :=
    Measurable.ite (measurableSet_eq_fun hS_meas measurable_const) measurable_const
      ((Complex.continuous_conj.measurable.comp hS_meas).div
        (Complex.continuous_ofReal.measurable.comp hS_meas.norm))
  have hg_norm : ∀ x, ‖g x‖ ≤ 1 := fun x ↦ by
    simp only [g]; split_ifs with h
    · simp
    · rw [norm_div, RCLike.norm_conj, Complex.norm_real, Real.norm_of_nonneg (norm_nonneg _),
        div_self (norm_ne_zero_iff.mpr h)]
  have hgS : ∀ x, g x * S x = (‖S x‖ : ℂ) := fun x ↦ by
    simp only [g]; split_ifs with h
    · simp [h]
    · have hne : (‖S x‖ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (norm_ne_zero_iff.mpr h)
      rw [div_mul_eq_mul_div, mul_comm (starRingEnd ℂ (S x)), Complex.mul_conj,
        Complex.normSq_eq_norm_sq]; push_cast; field_simp [hne]
  let f : ℤ → AddCircle (1 : ℝ) → ℂ := fun k x ↦
    if k.natAbs ≤ N x then g x * (fourier (T := (1 : ℝ)) k x : ℂ) else 0
  have hf_int : ∀ k, Integrable (f k) μ := fun k ↦
    Integrable.of_bound
      (Measurable.ite (measurableSet_le measurable_const hN_meas)
        (hg_meas.mul (fourier (T := (1 : ℝ)) k).continuous.measurable)
        measurable_const).aestronglyMeasurable 1
      (Eventually.of_forall fun x ↦ by
        simp only [f]; split_ifs
        · rw [norm_mul, norm_fourier_eq, mul_one]; exact hg_norm x
        · simp)
  let a : ℤ → ℂ := fun k ↦ ∫ x, f k x ∂μ
  have hI_eq : ((∫ x, ‖S x‖ ∂μ : ℝ) : ℂ) = ∑ k ∈ Finset.Icc (-(M : ℤ)) (M : ℤ), c k * a k := by
    refine (integral_ofReal (𝕜 := ℂ)).symm.trans ?_
    calc ∫ x, (‖S x‖ : ℂ) ∂μ
        = ∫ x, ∑ k ∈ Finset.Icc (-(M : ℤ)) (M : ℤ), c k * f k x ∂μ :=
          integral_congr_ae (Eventually.of_forall fun x ↦ by
            dsimp only; rw [← hgS x]; simp only [S, trigPartialSum_def, Finset.mul_sum]
            refine (Finset.sum_congr rfl fun k hk ↦ ?_).trans
              (Finset.sum_subset (fun k hk ↦ by
                simp only [Finset.mem_Icc] at hk ⊢; have := hN_le x; omega) fun k _ hnot ↦ ?_)
            · have hle : k.natAbs ≤ N x := by simp only [Finset.mem_Icc] at hk; omega
              simp only [f, ite_eq_left_iff.mpr fun h ↦ (h hle).elim]; ring
            · have hgt : ¬ k.natAbs ≤ N x := fun h ↦ hnot (by simp only [Finset.mem_Icc]; omega)
              simp only [f, ite_eq_right_iff.mpr fun h ↦ (hgt h).elim, mul_zero])
      _ = ∑ k ∈ Finset.Icc (-(M : ℤ)) (M : ℤ), c k * a k := by
          rw [MeasureTheory.integral_finsetSum _ fun k _ ↦ (hf_int k).const_mul (c k)]
          exact Finset.sum_congr rfl fun k _ ↦ integral_const_mul (c k) (f k)
  have hCS : (∫ x, ‖S x‖ ∂μ) ^ 2 ≤
      (∑ k ∈ Finset.Icc (-(M : ℤ)) (M : ℤ), ‖c k‖ ^ 2 * (1 + (k : ℝ) ^ 2) ^ p) *
      (∑ k ∈ Finset.Icc (-(M : ℤ)) (M : ℤ), ‖a k‖ ^ 2 * (1 + (k : ℝ) ^ 2) ^ (-p)) := by
    have hI_nonneg : 0 ≤ ∫ x, ‖S x‖ ∂μ := integral_nonneg fun _ ↦ norm_nonneg _
    have hI_le : ∫ x, ‖S x‖ ∂μ ≤ ∑ k ∈ Finset.Icc (-(M : ℤ)) (M : ℤ),
        (‖c k‖ * (1 + (k : ℝ) ^ 2) ^ (p / 2)) * (‖a k‖ * (1 + (k : ℝ) ^ 2) ^ (-p / 2)) := by
      rw [show ∫ x, ‖S x‖ ∂μ = ‖((∫ x, ‖S x‖ ∂μ : ℝ) : ℂ)‖ by
        rw [Complex.norm_real, Real.norm_of_nonneg hI_nonneg], hI_eq]
      refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun k _ ↦ le_of_eq ?_)
      have hpos : (0 : ℝ) < 1 + (k : ℝ) ^ 2 := by positivity
      have hcancel : (1 + (k : ℝ) ^ 2) ^ (p / 2) * (1 + (k : ℝ) ^ 2) ^ (-p / 2) = 1 := by
        rw [← Real.rpow_add hpos]; ring_nf; simp
      rw [norm_mul]; linear_combination -‖c k‖ * ‖a k‖ * hcancel
    refine (sq_le_sq' (by linarith) hI_le).trans
      ((Finset.sum_mul_sq_le_sq_mul_sq _ _ _).trans_eq ?_)
    congr 1 <;> refine Finset.sum_congr rfl fun k _ ↦ ?_ <;>
    · have hpos : (0 : ℝ) < 1 + (k : ℝ) ^ 2 := by positivity
      rw [mul_pow, ← Real.rpow_natCast ((1 + (k : ℝ) ^ 2) ^ _) 2, ← Real.rpow_mul hpos.le]
      congr 2; ring
  have hFub : (((∑ k ∈ Finset.Icc (-(M : ℤ)) (M : ℤ),
          ‖a k‖ ^ 2 * (1 + (k : ℝ) ^ 2) ^ (-p)) : ℝ) : ℂ) =
      ∫ x, ∫ y, g x * starRingEnd ℂ (g y) *
        weightedDirichlet p (min (N x) (N y)) (x - y) ∂μ ∂μ := by
    have hterm : ∀ k : ℤ, ((‖a k‖ ^ 2 * (1 + (k : ℝ) ^ 2) ^ (-p) : ℝ) : ℂ) =
        ∫ x, ∫ y, (((1 + (k : ℝ) ^ 2) ^ (-p) : ℝ) : ℂ) *
          (f k x * starRingEnd ℂ (f k y)) ∂μ ∂μ := fun k ↦ by
      have ha_sq : ((‖a k‖ ^ 2 : ℝ) : ℂ) = ∫ x, ∫ y, f k x * starRingEnd ℂ (f k y) ∂μ ∂μ := by
        rw [← Complex.normSq_eq_norm_sq, ← Complex.mul_conj]
        simp only [a, integral_const_mul, integral_conj, integral_mul_const]
      rw [Complex.ofReal_mul, mul_comm, ha_sq, ← integral_const_mul]
      congr 1; ext x; exact (integral_const_mul _ _).symm
    rw [Complex.ofReal_sum]; simp_rw [hterm]
    have hint_y : ∀ (k : ℤ) x, Integrable (fun y ↦ (((1 + (k : ℝ) ^ 2) ^ (-p) : ℝ) : ℂ) *
        (f k x * starRingEnd ℂ (f k y))) μ := fun k x ↦
      ((Integrable.mono' (hf_int k).norm
        (Complex.continuous_conj.comp_aestronglyMeasurable (hf_int k).aestronglyMeasurable)
        (Eventually.of_forall fun _ ↦ by simp)).const_mul (f k x)).const_mul _
    have hint_x : ∀ k : ℤ, Integrable (fun x ↦ ∫ y, (((1 + (k : ℝ) ^ 2) ^ (-p) : ℝ) : ℂ) *
        (f k x * starRingEnd ℂ (f k y)) ∂μ) μ := fun k ↦ by
      have heq : (fun x ↦ ∫ y, (((1 + (k : ℝ) ^ 2) ^ (-p) : ℝ) : ℂ) *
            (f k x * starRingEnd ℂ (f k y)) ∂μ) =
          fun x ↦ (((1 + (k : ℝ) ^ 2) ^ (-p) : ℝ) : ℂ) *
            (f k x * starRingEnd ℂ (∫ y, f k y ∂μ)) := by
        ext x; rw [integral_const_mul, integral_const_mul, integral_conj]
      rw [heq]; exact ((hf_int k).mul_const _).const_mul _
    rw [← MeasureTheory.integral_finsetSum _ fun k _ ↦ hint_x k]
    congr 1; ext x
    rw [← MeasureTheory.integral_finsetSum _ fun k _ ↦ hint_y k x]
    congr 1; ext y
    set Lxy : ℕ := min (N x) (N y)
    rw [weightedDirichlet_def, Finset.mul_sum]; symm
    refine (Finset.sum_congr rfl fun k hk ↦ ?_).trans
      (Finset.sum_subset (fun k hk ↦ by
        simp only [Finset.mem_Icc] at hk ⊢; have := (min_le_left (N x) (N y)).trans (hN_le x)
        omega) fun k _ hnot ↦ ?_)
    · have hle : k.natAbs ≤ Lxy := by simp only [Finset.mem_Icc] at hk; omega
      have hx : k.natAbs ≤ N x := hle.trans (min_le_left _ _)
      have hy : k.natAbs ≤ N y := hle.trans (min_le_right _ _)
      simp only [f, ite_eq_left_iff.mpr fun h ↦ (h hx).elim,
        ite_eq_left_iff.mpr fun h ↦ (h hy).elim, map_mul, fourier_sub_eq_mul_conj]; ring
    · have hgt : ¬ (k.natAbs ≤ N x ∧ k.natAbs ≤ N y) := fun ⟨hx, hy⟩ ↦
        hnot (by simp only [Finset.mem_Icc]; have : k.natAbs ≤ Lxy := le_min hx hy; omega)
      by_cases hx : k.natAbs ≤ N x
      · have hy : ¬ k.natAbs ≤ N y := fun h ↦ hgt ⟨hx, h⟩
        simp [f, ite_eq_left_iff.mpr fun h ↦ (h hx).elim,
          ite_eq_right_iff.mpr fun h ↦ (hy h).elim]
      · simp [f, ite_eq_right_iff.mpr fun h ↦ (hx h).elim]
  have hWD_bd : ∀ x y, ‖‖weightedDirichlet p (min (N x) (N y)) (x - y)‖‖ ≤ 2 * (M : ℝ) + 1 :=
    fun x y ↦ by
      rw [Real.norm_of_nonneg (norm_nonneg _)]
      have hle : ((min (N x) (N y) : ℕ) : ℝ) ≤ (M : ℝ) := by
        exact_mod_cast (min_le_left (N x) (N y)).trans (hN_le x)
      linarith [norm_weightedDirichlet_le hp0 (min (N x) (N y)) (x - y)]
  have hprod_WD : Integrable (fun q : AddCircle (1 : ℝ) × AddCircle (1 : ℝ) ↦
      ‖weightedDirichlet p (min (N q.1) (N q.2)) (q.1 - q.2)‖) (μ.prod μ) :=
    Integrable.of_bound (measurable_weightedDirichlet_of_le
        ((hN_meas.comp measurable_fst).min (hN_meas.comp measurable_snd))
        (fun q ↦ (min_le_left _ _).trans (hN_le q.1))
        (measurable_fst.sub measurable_snd)).norm.aestronglyMeasurable
      (2 * (M : ℝ) + 1) (Eventually.of_forall fun q ↦ hWD_bd q.1 q.2)
  have hint_WD : ∀ x, Integrable (fun y ↦
      ‖weightedDirichlet p (min (N x) (N y)) (x - y)‖) μ := fun x ↦
    Integrable.of_bound (measurable_weightedDirichlet_of_le (measurable_const.min hN_meas)
        (fun _ ↦ (min_le_left _ _).trans (hN_le x))
        (measurable_const.sub measurable_id)).norm.aestronglyMeasurable
      (2 * (M : ℝ) + 1) (Eventually.of_forall fun y ↦ hWD_bd x y)
  have hnorm_dual : ∑ k ∈ Finset.Icc (-(M : ℤ)) (M : ℤ), ‖a k‖ ^ 2 * (1 + (k : ℝ) ^ 2) ^ (-p) ≤
      ∫ x, ∫ y, ‖weightedDirichlet p (min (N x) (N y)) (x - y)‖ ∂μ ∂μ := by
    rw [show ∑ k ∈ Finset.Icc (-(M : ℤ)) (M : ℤ), ‖a k‖ ^ 2 * (1 + (k : ℝ) ^ 2) ^ (-p) =
        ‖∫ x, ∫ y, g x * starRingEnd ℂ (g y) *
          weightedDirichlet p (min (N x) (N y)) (x - y) ∂μ ∂μ‖ by
      rw [← hFub, Complex.norm_real,
        Real.norm_of_nonneg (Finset.sum_nonneg fun _ _ ↦ by positivity)]]
    refine (norm_integral_le_integral_norm _).trans <|
      integral_mono_of_nonneg (Eventually.of_forall fun _ ↦ norm_nonneg _)
        hprod_WD.integral_prod_left (Eventually.of_forall fun x ↦
          (norm_integral_le_integral_norm _).trans <|
            integral_mono_of_nonneg (Eventually.of_forall fun _ ↦ norm_nonneg _) (hint_WD x)
              (Eventually.of_forall fun y ↦ by
                dsimp only; rw [norm_mul, norm_mul, RCLike.norm_conj]
                have hmul1 : ‖g x‖ * ‖g y‖ ≤ 1 := by
                  nlinarith [hg_norm x, hg_norm y, norm_nonneg (g x), norm_nonneg (g y)]
                nlinarith [norm_nonneg (weightedDirichlet p (min (N x) (N y)) (x - y))]))
  have hdual : ENNReal.ofReal
        (∑ k ∈ Finset.Icc (-(M : ℤ)) (M : ℤ), ‖a k‖ ^ 2 * (1 + (k : ℝ) ^ 2) ^ (-p)) ≤
      ENNReal.ofReal (C₁ * (1 + 1 / (2 * p))) * ∑' n : ℤ,
        ENNReal.ofReal ((1 + (n.natAbs : ℝ)) ^ (-2 * p) * ‖circleMeasureFourier μ n‖ ^ 2) :=
    (ENNReal.ofReal_le_ofReal hnorm_dual).trans <| by
      rw [ofReal_integral_eq_lintegral_ofReal hprod_WD.integral_prod_left
        (Eventually.of_forall fun _ ↦ integral_nonneg fun _ ↦ norm_nonneg _)]
      simp_rw [ofReal_integral_eq_lintegral_ofReal (hint_WD _)
        (Eventually.of_forall fun _ ↦ norm_nonneg _)]
      calc ∫⁻ x, ∫⁻ y, ENNReal.ofReal ‖weightedDirichlet p (min (N x) (N y)) (x - y)‖ ∂μ ∂μ
          ≤ ∫⁻ x, ∫⁻ y, ENNReal.ofReal C₁ * rieszEnergyKernel p (x - y) ∂μ ∂μ :=
            lintegral_mono fun x ↦ lintegral_mono fun y ↦ hWD (min (N x) (N y)) (x - y)
        _ = ENNReal.ofReal C₁ *
              ∑' n : ℤ, ENNReal.ofReal (betaWeight p n * ‖circleMeasureFourier μ n‖ ^ 2) := by
            simp_rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
            rw [rieszEnergy_eq_tsum_betaWeight hp0 μ]
        _ ≤ ENNReal.ofReal C₁ * ∑' n : ℤ, ENNReal.ofReal (1 + 1 / (2 * p)) * ENNReal.ofReal
              ((1 + (n.natAbs : ℝ)) ^ (-2 * p) * ‖circleMeasureFourier μ n‖ ^ 2) := by
            gcongr with n
            rw [← ENNReal.ofReal_mul (by positivity), ← mul_assoc]
            exact ENNReal.ofReal_le_ofReal
              (mul_le_mul_of_nonneg_right (betaWeight_le hp0 hp1 n) (sq_nonneg _))
        _ = ENNReal.ofReal (C₁ * (1 + 1 / (2 * p))) * ∑' n : ℤ, ENNReal.ofReal
              ((1 + (n.natAbs : ℝ)) ^ (-2 * p) * ‖circleMeasureFourier μ n‖ ^ 2) := by
            rw [ENNReal.tsum_mul_left, ← mul_assoc, ← ENNReal.ofReal_mul hC₁.le]
  rw [hsup_eq, ← ENNReal.ofReal_pow (integral_nonneg fun _ ↦ norm_nonneg _)]
  have hsum_c_le : ENNReal.ofReal
        (∑ k ∈ Finset.Icc (-(M : ℤ)) (M : ℤ), ‖c k‖ ^ 2 * (1 + (k : ℝ) ^ 2) ^ p) ≤
      ∑' k : ℤ, ENNReal.ofReal (‖c k‖ ^ 2 * (1 + (k : ℝ) ^ 2) ^ p) := by
    rw [ENNReal.ofReal_sum_of_nonneg (fun _ _ ↦ by positivity)]
    exact sum_le_tsum (Finset.Icc (-(M : ℤ)) (M : ℤ))
  calc ENNReal.ofReal ((∫ x, ‖S x‖ ∂μ) ^ 2)
      ≤ ENNReal.ofReal (∑ k ∈ Finset.Icc (-(M : ℤ)) (M : ℤ), ‖c k‖ ^ 2 * (1 + (k : ℝ) ^ 2) ^ p) *
        ENNReal.ofReal
          (∑ k ∈ Finset.Icc (-(M : ℤ)) (M : ℤ), ‖a k‖ ^ 2 * (1 + (k : ℝ) ^ 2) ^ (-p)) := by
        rw [← ENNReal.ofReal_mul (Finset.sum_nonneg fun _ _ ↦ by positivity)]
        exact ENNReal.ofReal_le_ofReal hCS
    _ ≤ (∑' k : ℤ, ENNReal.ofReal (‖c k‖ ^ 2 * (1 + (k : ℝ) ^ 2) ^ p)) *
        (ENNReal.ofReal (C₁ * (1 + 1 / (2 * p))) * ∑' n : ℤ, ENNReal.ofReal
          ((1 + (n.natAbs : ℝ)) ^ (-2 * p) * ‖circleMeasureFourier μ n‖ ^ 2)) :=
        mul_le_mul' hsum_c_le hdual
    _ = _ := by ring

/-- Beurling–Salem–Zygmund maximal inequality for trigonometric partial sums on
`AddCircle (1 : ℝ)` under an arbitrary Borel probability measure `μ`, for `0 < p < 1/2`. -/
theorem sobolev_maximal_lintegral_le {p : ℝ} (hp0 : 0 < p) (hp1 : p < 1 / 2) :
    ∃ C : ℝ, 0 < C ∧ ∀ (μ : Measure (AddCircle (1 : ℝ))) [IsProbabilityMeasure μ] (c : ℤ → ℂ),
      (∫⁻ x, (⨆ N : ℕ, ‖trigPartialSum c N x‖ₑ) ∂μ) ^ 2 ≤
        ENNReal.ofReal C *
          (∑' k : ℤ, ENNReal.ofReal (‖c k‖ ^ 2 * (1 + (k : ℝ) ^ 2) ^ p)) *
          (∑' n : ℤ, ENNReal.ofReal
            ((1 + (n.natAbs : ℝ)) ^ (-2 * p) * ‖circleMeasureFourier μ n‖ ^ 2)) := by
  obtain ⟨C₁, hC₁, hWD⟩ := weightedDirichlet_le_rieszEnergyKernel hp0 hp1
  refine ⟨C₁ * (1 + 1 / (2 * p)), by positivity, fun μ _ c ↦ ?_⟩
  set B : ℝ≥0∞ := ENNReal.ofReal (C₁ * (1 + 1 / (2 * p))) *
    (∑' k : ℤ, ENNReal.ofReal (‖c k‖ ^ 2 * (1 + (k : ℝ) ^ 2) ^ p)) *
    (∑' n : ℤ, ENNReal.ofReal
      ((1 + (n.natAbs : ℝ)) ^ (-2 * p) * ‖circleMeasureFourier μ n‖ ^ 2))
  have hM : ∀ M : ℕ, ∫⁻ x, (⨆ k ≤ M, ‖trigPartialSum c k x‖ₑ) ∂μ ≤ B ^ (1 / 2 : ℝ) := fun M ↦ by
    have h1 := ENNReal.rpow_le_rpow (sobolev_maximal_finite_le hp0 hp1 hC₁ hWD μ c M)
      (show (0 : ℝ) ≤ 1 / 2 by norm_num)
    rwa [← ENNReal.rpow_natCast _ 2, ← ENNReal.rpow_mul,
      show ((2 : ℕ) : ℝ) * (1 / 2) = 1 by norm_num, ENNReal.rpow_one] at h1
  have hsup_eq : (fun x ↦ ⨆ N : ℕ, ‖trigPartialSum c N x‖ₑ) =
      fun x ↦ ⨆ M : ℕ, ⨆ k ≤ M, ‖trigPartialSum c k x‖ₑ := by
    ext x; exact le_antisymm (iSup_le fun N ↦ le_iSup_of_le N (le_iSup₂_of_le N le_rfl le_rfl))
      (iSup_le fun _ ↦ iSup₂_le fun k _ ↦ le_iSup (fun N ↦ ‖trigPartialSum c N x‖ₑ) k)
  have hle_half : ∫⁻ x, (⨆ N : ℕ, ‖trigPartialSum c N x‖ₑ) ∂μ ≤ B ^ (1 / 2 : ℝ) := by
    rw [hsup_eq, lintegral_iSup
      (fun M ↦ Measurable.iSup fun k ↦
        Measurable.iSup fun _ ↦ (measurable_trigPartialSum c k).eNorm)
      (fun _ _ h x ↦ iSup₂_le fun k hk ↦ le_iSup₂_of_le k (hk.trans h) le_rfl)]
    exact iSup_le hM
  calc (∫⁻ x, (⨆ N : ℕ, ‖trigPartialSum c N x‖ₑ) ∂μ) ^ 2
      ≤ (B ^ (1 / 2 : ℝ)) ^ 2 := pow_le_pow_left' hle_half 2
    _ = B := by
        rw [← ENNReal.rpow_natCast _ 2, ← ENNReal.rpow_mul,
          show (1 / 2 : ℝ) * ((2 : ℕ) : ℝ) = 1 by norm_num, ENNReal.rpow_one]

/-! ### Almost-everywhere convergence of Sobolev and Fourier-dimension series -/

private theorem summable_int_inv_abs_rpow {s : ℝ} (hs : 1 < s) :
    Summable (fun n : ℤ ↦ if n = 0 then (0 : ℝ) else |(n : ℝ)| ^ (-s)) := by
  have hnat : Summable (fun k : ℕ ↦ ((k : ℝ) ^ s)⁻¹) := Real.summable_nat_rpow_inv.mpr hs
  rw [summable_int_iff_summable_nat_and_neg]
  constructor <;>
  · refine hnat.of_nonneg_of_le (fun _ ↦ by split_ifs <;> positivity) fun k ↦ ?_
    by_cases hk : k = 0
    · subst hk; simp [Real.zero_rpow (by linarith : s ≠ 0)]
    · have hkpos : (0 : ℝ) < (k : ℝ) := by exact_mod_cast Nat.pos_of_ne_zero hk
      simp [hk, abs_of_pos hkpos, Real.rpow_neg hkpos.le]

private theorem summable_mu_energy {p K β : ℝ} (hp0 : 0 < p) (hK : 0 < K)
    (hβ : 1 - 2 * p < β) {μ : Measure (AddCircle (1 : ℝ))} [IsProbabilityMeasure μ]
    (hμ : ∀ n : ℤ, n ≠ 0 → ‖circleMeasureFourier μ n‖ ^ 2 ≤ K * |(n : ℝ)| ^ (-β)) :
    Summable (fun n : ℤ ↦ (1 + (n.natAbs : ℝ)) ^ (-2 * p) * ‖circleMeasureFourier μ n‖ ^ 2) := by
  have hbase : Summable (fun n : ℤ ↦
      if n = 0 then (1 : ℝ) else K * |(n : ℝ)| ^ (-(2 * p + β))) := by
    have h1 := (summable_int_inv_abs_rpow (show 1 < 2 * p + β by linarith)).mul_left K
    have h2 : Summable (fun n : ℤ ↦ if n = 0 then (1 : ℝ) else 0) :=
      summable_of_ne_finset_zero (s := {0}) fun n hn ↦ by simp_all
    refine (h1.add h2).congr fun n ↦ by by_cases hn : n = 0 <;> simp [hn]
  refine hbase.of_nonneg_of_le (fun _ ↦ by positivity) fun n ↦ ?_
  by_cases hn : n = 0
  · subst hn; simp
  · simp only [hn, ↓reduceIte]
    have hnpos : (0 : ℝ) < |(n : ℝ)| := abs_pos.mpr (Int.cast_ne_zero.mpr hn)
    have hnatAbs : |(n : ℝ)| = (n.natAbs : ℝ) := by rw [← Int.cast_abs, ← Int.natCast_natAbs]; simp
    have hpow : (1 + (n.natAbs : ℝ)) ^ (-2 * p) ≤ |(n : ℝ)| ^ (-2 * p) :=
      Real.rpow_le_rpow_of_nonpos hnpos (by linarith) (by linarith)
    calc (1 + (n.natAbs : ℝ)) ^ (-2 * p) * ‖circleMeasureFourier μ n‖ ^ 2
        ≤ (1 + (n.natAbs : ℝ)) ^ (-2 * p) * (K * |(n : ℝ)| ^ (-β)) :=
          mul_le_mul_of_nonneg_left (hμ n hn) (by positivity)
      _ = K * ((1 + (n.natAbs : ℝ)) ^ (-2 * p) * |(n : ℝ)| ^ (-β)) := by ring
      _ ≤ K * (|(n : ℝ)| ^ (-2 * p) * |(n : ℝ)| ^ (-β)) :=
          mul_le_mul_of_nonneg_left
            (mul_le_mul_of_nonneg_right hpow (Real.rpow_nonneg hnpos.le _)) hK.le
      _ = K * |(n : ℝ)| ^ (-(2 * p + β)) := by
          rw [show -(2 * p + β) = (-2 * p) + (-β) by ring, Real.rpow_add hnpos]

private theorem tendsto_Icc_of_hasSum {E : Type*} [AddCommMonoid E] [TopologicalSpace E]
    {f : ℤ → E} {a : E} (h : HasSum f a) :
    Tendsto (fun R : ℕ ↦ ∑ k ∈ Finset.Icc (-(R : ℤ)) (R : ℤ), f k) atTop (𝓝 a) :=
  h.comp (Filter.tendsto_atTop_atTop.mpr fun s ↦ ⟨s.sup Int.natAbs, fun R hR k hk ↦ by
    have : k.natAbs ≤ R := (Finset.le_sup (f := Int.natAbs) hk).trans hR
    simp only [Finset.mem_Icc]; omega⟩)

private theorem sobolev_ae_convergent_lt_half {p K β : ℝ} (hp0 : 0 < p) (hp1 : p < 1 / 2)
    (hK : 0 < K) (hβ : 1 - 2 * p < β) {μ : Measure (AddCircle (1 : ℝ))} [IsProbabilityMeasure μ]
    (hμ : ∀ n : ℤ, n ≠ 0 → ‖circleMeasureFourier μ n‖ ^ 2 ≤ K * |(n : ℝ)| ^ (-β))
    {c : ℤ → ℂ} (hc : Summable (fun n : ℤ ↦ ‖c n‖ ^ 2 * (1 + (n : ℝ) ^ 2) ^ p)) :
    ∀ᵐ t ∂μ, ∃ s : ℂ, Tendsto (fun N ↦ trigPartialSum c N t) atTop (𝓝 s) := by
  obtain ⟨C, _, hmax⟩ := sobolev_maximal_lintegral_le hp0 hp1
  let tail : ℕ → ℤ → ℂ := fun R k ↦ if R < k.natAbs then c k else 0
  let Mfun : ℕ → AddCircle (1 : ℝ) → ℝ≥0∞ := fun R t ↦ ⨆ N : ℕ, ‖trigPartialSum (tail R) N t‖ₑ
  let E_μ : ℝ≥0∞ := ∑' n : ℤ,
    ENNReal.ofReal ((1 + (n.natAbs : ℝ)) ^ (-2 * p) * ‖circleMeasureFourier μ n‖ ^ 2)
  have hE_ne_top : E_μ ≠ ⊤ := by
    change (∑' n : ℤ, ENNReal.ofReal _) ≠ ⊤
    rw [← ENNReal.ofReal_tsum_of_nonneg (fun _ ↦ by positivity) (summable_mu_energy hp0 hK hβ hμ)]
    exact ENNReal.ofReal_ne_top
  let w : ℤ → ℝ := fun k ↦ ‖c k‖ ^ 2 * (1 + (k : ℝ) ^ 2) ^ p
  have hw_nn : ∀ k, 0 ≤ w k := fun _ ↦ by positivity
  have htail_tend : Tendsto (fun R : ℕ ↦ ∑' k : ℤ,
      ENNReal.ofReal (‖tail R k‖ ^ 2 * (1 + (k : ℝ) ^ 2) ^ p)) atTop (𝓝 0) := by
    have hdiff : ∀ R : ℕ, ∑' k : ℤ, ENNReal.ofReal (‖tail R k‖ ^ 2 * (1 + (k : ℝ) ^ 2) ^ p) =
        ENNReal.ofReal ((∑' k : ℤ, w k) - ∑ k ∈ Finset.Icc (-(R : ℤ)) (R : ℤ), w k) := fun R ↦ by
      have hs1 : Summable (fun k : ℤ ↦ if k ∈ Finset.Icc (-(R : ℤ)) (R : ℤ) then w k else 0) :=
        summable_of_ne_finset_zero (s := Finset.Icc (-(R : ℤ)) (R : ℤ)) fun k hk ↦ by simp [hk]
      have hs2 : Summable (fun k : ℤ ↦ if R < k.natAbs then w k else 0) :=
        hc.of_nonneg_of_le (fun k ↦ by split_ifs; exacts [hw_nn k, le_rfl])
          (fun k ↦ by split_ifs; exacts [le_rfl, hw_nn k])
      have hts : (∑' k : ℤ, if R < k.natAbs then w k else 0) =
          (∑' k : ℤ, w k) - ∑ k ∈ Finset.Icc (-(R : ℤ)) (R : ℤ), w k := by
        have hsum := hs1.tsum_add hs2
        have hsplit : (fun k : ℤ ↦ (if k ∈ Finset.Icc (-(R : ℤ)) (R : ℤ) then w k else 0) +
            (if R < k.natAbs then w k else 0)) = w := by
          ext k; simp only [Finset.mem_Icc]
          by_cases h : R < k.natAbs
          · simp [h, show ¬ (-(R : ℤ) ≤ k ∧ k ≤ R) by omega]
          · simp [h, show -(R : ℤ) ≤ k ∧ k ≤ R by omega]
        have hs1_eq : (∑' k : ℤ, if k ∈ Finset.Icc (-(R : ℤ)) (R : ℤ) then w k else 0) =
            ∑ k ∈ Finset.Icc (-(R : ℤ)) (R : ℤ), w k := by
          rw [tsum_eq_sum (s := Finset.Icc (-(R : ℤ)) (R : ℤ)) fun k hk ↦ by simp [hk]]
          exact Finset.sum_congr rfl fun k hk ↦ by simp [hk]
        rw [hsplit, hs1_eq] at hsum; linarith
      simp_rw [show ∀ k : ℤ, ENNReal.ofReal (‖tail R k‖ ^ 2 * (1 + (k : ℝ) ^ 2) ^ p) =
          ENNReal.ofReal (if R < k.natAbs then w k else 0) from fun k ↦ by
        simp only [tail, w]; split_ifs <;> simp]
      rw [← ENNReal.ofReal_tsum_of_nonneg (fun k ↦ by split_ifs; exacts [hw_nn k, le_rfl]) hs2, hts]
    simp_rw [hdiff]; rw [show (0 : ℝ≥0∞) = ENNReal.ofReal 0 by simp]
    refine (ENNReal.continuous_ofReal.tendsto 0).comp ?_
    have hc_w : HasSum w (∑' k : ℤ, w k) := hc.hasSum
    simpa [sub_self] using
      (tendsto_const_nhds (x := ∑' k : ℤ, w k)).sub (tendsto_Icc_of_hasSum hc_w)
  have hM_tend : Tendsto (fun R : ℕ ↦ ∫⁻ t, Mfun R t ∂μ) atTop (𝓝 0) := by
    have hbound : ∀ R : ℕ, ∫⁻ t, Mfun R t ∂μ ≤ (ENNReal.ofReal C *
        (∑' k : ℤ, ENNReal.ofReal (‖tail R k‖ ^ 2 * (1 + (k : ℝ) ^ 2) ^ p)) * E_μ) ^
          (1 / 2 : ℝ) := fun R ↦ by
      have h1 := ENNReal.rpow_le_rpow (hmax μ (tail R)) (show (0 : ℝ) ≤ 1 / 2 by norm_num)
      rwa [← ENNReal.rpow_natCast _ 2, ← ENNReal.rpow_mul,
        show ((2 : ℕ) : ℝ) * (1 / 2) = 1 by norm_num, ENNReal.rpow_one] at h1
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds ?_ (fun _ ↦ bot_le) hbound
    have h1 : Tendsto (fun R : ℕ ↦ ENNReal.ofReal C *
        ∑' k : ℤ, ENNReal.ofReal (‖tail R k‖ ^ 2 * (1 + (k : ℝ) ^ 2) ^ p)) atTop (𝓝 0) := by
      simpa [mul_zero] using ENNReal.Tendsto.const_mul htail_tend (Or.inr ENNReal.ofReal_ne_top)
    have hprod : Tendsto (fun R : ℕ ↦ ENNReal.ofReal C *
        (∑' k : ℤ, ENNReal.ofReal (‖tail R k‖ ^ 2 * (1 + (k : ℝ) ^ 2) ^ p)) * E_μ)
        atTop (𝓝 0) := by
      simpa [zero_mul] using ENNReal.Tendsto.mul_const h1 (Or.inr hE_ne_top)
    simpa only [Function.comp_def, ENNReal.zero_rpow_of_pos (show (0 : ℝ) < 1 / 2 by norm_num)]
      using ((ENNReal.continuous_rpow_const (y := (1 / 2 : ℝ))).tendsto 0).comp hprod
  choose R hR using fun m : ℕ ↦
    (hM_tend.eventually (gt_mem_nhds (ENNReal.ofReal_pos.mpr
      (show (0 : ℝ) < (1 / 2 : ℝ) ^ m by positivity)))).exists
  have hmeas_M : ∀ m : ℕ, Measurable (Mfun (R m)) := fun m ↦
    Measurable.iSup fun N ↦ (measurable_trigPartialSum (tail (R m)) N).eNorm
  have hmeas_tsum : Measurable (fun t ↦ ∑' m : ℕ, Mfun (R m) t) := by
    simp_rw [ENNReal.tsum_eq_iSup_nat]
    exact Measurable.iSup fun _ ↦ Finset.measurable_sum _ fun m _ ↦ hmeas_M m
  have htsum_lt_top : ∫⁻ t, (∑' m : ℕ, Mfun (R m) t) ∂μ < ⊤ := by
    rw [lintegral_tsum fun m ↦ (hmeas_M m).aemeasurable]
    refine lt_of_le_of_lt (tsum_le_tsum fun m ↦ (hR m).le) ?_
    rw [← ENNReal.ofReal_tsum_of_nonneg (fun _ ↦ by positivity)
      (summable_geometric_of_lt_one (by norm_num) (by norm_num))]
    exact ENNReal.ofReal_lt_top
  filter_upwards [ae_lt_top hmeas_tsum htsum_lt_top.ne] with t ht
  refine cauchySeq_tendsto_of_complete (Metric.cauchySeq_iff.mpr fun ε hε ↦ ?_)
  obtain ⟨m, hm⟩ := ((ENNReal.tendsto_atTop_zero_of_tsum_ne_top ht.ne).eventually
    (gt_mem_nhds (ENNReal.ofReal_pos.mpr (by linarith : 0 < ε / 2)))).exists
  refine ⟨R m, fun N₁ hN₁ N₂ hN₂ ↦ ?_⟩
  have hsub_eq : ∀ N : ℕ, R m ≤ N →
      trigPartialSum c N t - trigPartialSum c (R m) t = trigPartialSum (tail (R m)) N t := by
    intro N hRN; simp only [trigPartialSum_def, tail]; rw [sub_eq_iff_eq_add']
    have hsum1 : ∑ k ∈ Finset.Icc (-(R m : ℤ)) (R m : ℤ), c k * (fourier (T := (1 : ℝ)) k t : ℂ) =
        ∑ k ∈ Finset.Icc (-(N : ℤ)) (N : ℤ),
          if k ∈ Finset.Icc (-(R m : ℤ)) (R m : ℤ) then c k * (fourier (T := (1 : ℝ)) k t : ℂ)
          else 0 :=
      (Finset.sum_congr rfl fun k hk ↦ (ite_eq_left_iff.mpr fun h ↦ (h hk).elim).symm).trans
        (Finset.sum_subset (fun k hk ↦ by simp only [Finset.mem_Icc] at hk ⊢; omega)
          fun k _ hnot ↦ ite_eq_right_iff.mpr fun h ↦ (hnot h).elim)
    rw [hsum1, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    by_cases h : R m < k.natAbs
    · simp [h, show k ∉ Finset.Icc (-(R m : ℤ)) (R m : ℤ) by simp only [Finset.mem_Icc]; omega]
    · simp [h, show k ∈ Finset.Icc (-(R m : ℤ)) (R m : ℤ) by simp only [Finset.mem_Icc]; omega]
  have hbound_N : ∀ N : ℕ, ‖trigPartialSum (tail (R m)) N t‖ < ε / 2 := fun N ↦
    (ENNReal.ofReal_lt_ofReal_iff (by linarith)).mp <| by
      rw [ofReal_norm]
      exact lt_of_le_of_lt (le_iSup (fun k ↦ ‖trigPartialSum (tail (R m)) k t‖ₑ) N) hm
  rw [dist_eq_norm, show trigPartialSum c N₁ t - trigPartialSum c N₂ t =
      trigPartialSum (tail (R m)) N₁ t - trigPartialSum (tail (R m)) N₂ t by
    rw [← hsub_eq N₁ hN₁, ← hsub_eq N₂ hN₂]; ring]
  linarith [norm_sub_le (trigPartialSum (tail (R m)) N₁ t) (trigPartialSum (tail (R m)) N₂ t),
    hbound_N N₁, hbound_N N₂]

private theorem trigPartialSum_convergent_of_summable_norm {c : ℤ → ℂ}
    (hc : Summable (fun n : ℤ ↦ ‖c n‖)) (t : AddCircle (1 : ℝ)) :
    ∃ s : ℂ, Tendsto (fun N ↦ trigPartialSum c N t) atTop (𝓝 s) :=
  ⟨∑' n : ℤ, c n * (fourier (T := (1 : ℝ)) n t : ℂ), by
    simpa only [trigPartialSum_def] using tendsto_Icc_of_hasSum
      (Summable.of_norm (by simpa [norm_mul, norm_fourier_eq] using hc)).hasSum⟩

/-- Beurling–Salem–Zygmund theorem (`main.tex:302-303`): if `0 ≤ p`, `μ` is a Borel probability
measure on `AddCircle (1 : ℝ)` with `‖μ̂(n)‖^2 ≤ K |n|^{-β}` for some `β > 1 - 2p`, and
`∑ |c_n|^2 (1 + n^2)^p < ∞`, then `trigPartialSum c N t` converges `μ`-almost everywhere. -/
theorem sobolev_fourier_series_ae_convergent_of_sq_decay {p K β : ℝ} (hp0 : 0 ≤ p) (hK : 0 < K)
    (hβ : 1 - 2 * p < β) {μ : Measure (AddCircle (1 : ℝ))} [IsProbabilityMeasure μ]
    (hμ : ∀ n : ℤ, n ≠ 0 → ‖circleMeasureFourier μ n‖ ^ 2 ≤ K * |(n : ℝ)| ^ (-β))
    {c : ℤ → ℂ} (hc : Summable (fun n : ℤ ↦ ‖c n‖ ^ 2 * (1 + (n : ℝ) ^ 2) ^ p)) :
    ∀ᵐ t ∂μ, ∃ s : ℂ, Tendsto (fun N ↦ trigPartialSum c N t) atTop (𝓝 s) := by
  rcases eq_or_lt_of_le hp0 with rfl | hp_pos
  · rw [mul_zero, sub_zero] at hβ
    simp only [Real.rpow_zero, mul_one] at hc
    exact sobolev_ae_convergent_zero hK hβ hμ hc
  rcases lt_trichotomy p (1 / 2) with hlt | rfl | hgt
  · exact sobolev_ae_convergent_lt_half hp_pos hlt hK hβ hμ hc
  · set δ : ℝ := min (1 / 4) (β / 4)
    have hδ0 : 0 < δ := lt_min (by norm_num) (by linarith)
    exact sobolev_ae_convergent_lt_half (p := 1 / 2 - δ)
      (by linarith [min_le_left (1 / 4 : ℝ) (β / 4)]) (by linarith) hK
      (by linarith [min_le_right (1 / 4 : ℝ) (β / 4)]) hμ <|
      hc.of_nonneg_of_le (fun _ ↦ by positivity) fun n ↦ mul_le_mul_of_nonneg_left
        (Real.rpow_le_rpow_of_exponent_le (by linarith [sq_nonneg (n : ℝ)]) (by linarith))
        (sq_nonneg _)
  · have hsum_w : Summable (fun n : ℤ ↦ (1 + (n : ℝ) ^ 2) ^ (-p)) := by
      have hbase : Summable (fun n : ℤ ↦ if n = 0 then (1 : ℝ) else |(n : ℝ)| ^ (-(2 * p))) :=
        ((summable_int_inv_abs_rpow (show 1 < 2 * p by linarith)).add
          (summable_of_ne_finset_zero (f := fun n : ℤ ↦ if n = 0 then (1 : ℝ) else 0) (s := {0})
            fun n hn ↦ by simp_all)).congr fun n ↦ by by_cases hn : n = 0 <;> simp [hn]
      refine hbase.of_nonneg_of_le (fun _ ↦ by positivity) fun n ↦ ?_
      by_cases hn : n = 0
      · subst hn; simp
      · simp only [hn, ↓reduceIte]
        have hnpos : (0 : ℝ) < |(n : ℝ)| := abs_pos.mpr (Int.cast_ne_zero.mpr hn)
        exact (Real.rpow_le_rpow_of_nonpos (x := |(n : ℝ)| ^ 2) (by positivity)
          (by rw [sq_abs]; linarith) (by linarith)).trans_eq (by
            rw [← Real.rpow_natCast |(n : ℝ)| 2, ← Real.rpow_mul hnpos.le]; ring_nf)
    refine Eventually.of_forall <| trigPartialSum_convergent_of_summable_norm <|
      ((hc.add hsum_w).mul_left (1 / 2 : ℝ)).of_nonneg_of_le (fun _ ↦ norm_nonneg _) fun n ↦ ?_
    have hpos : (0 : ℝ) < 1 + (n : ℝ) ^ 2 := by positivity
    have h1 : ((1 + (n : ℝ) ^ 2) ^ (p / 2)) ^ 2 = (1 + (n : ℝ) ^ 2) ^ p := by
      rw [← Real.rpow_natCast _ 2, ← Real.rpow_mul hpos.le]; congr 1; ring
    have h2 : ((1 + (n : ℝ) ^ 2) ^ (-p / 2)) ^ 2 = (1 + (n : ℝ) ^ 2) ^ (-p) := by
      rw [← Real.rpow_natCast _ 2, ← Real.rpow_mul hpos.le]; congr 1; ring
    have h3 : (1 + (n : ℝ) ^ 2) ^ (p / 2) * (1 + (n : ℝ) ^ 2) ^ (-p / 2) = 1 := by
      rw [← Real.rpow_add hpos]; ring_nf; simp
    have hcalc : 0 ≤ ‖c n‖ ^ 2 * ((1 + (n : ℝ) ^ 2) ^ (p / 2)) ^ 2 +
        ((1 + (n : ℝ) ^ 2) ^ (-p / 2)) ^ 2 -
        2 * ‖c n‖ * ((1 + (n : ℝ) ^ 2) ^ (p / 2) * (1 + (n : ℝ) ^ 2) ^ (-p / 2)) := by
      nlinarith [sq_nonneg (‖c n‖ * (1 + (n : ℝ) ^ 2) ^ (p / 2) - (1 + (n : ℝ) ^ 2) ^ (-p / 2))]
    rw [h1, h2, h3, mul_one] at hcalc; linarith

/-- Beurling–Salem–Zygmund theorem stated directly on `TauCeti.CircleSobolev p ℂ` for `0 ≤ p`
(`main.tex:302-303`). -/
theorem circleSobolev_fourier_series_ae_convergent_of_sq_decay {p K β : ℝ} (hp0 : 0 ≤ p)
    (hK : 0 < K) (hβ : 1 - 2 * p < β) {μ : Measure (AddCircle (1 : ℝ))} [IsProbabilityMeasure μ]
    (hμ : ∀ n : ℤ, n ≠ 0 → ‖circleMeasureFourier μ n‖ ^ 2 ≤ K * |(n : ℝ)| ^ (-β))
    (f : TauCeti.CircleSobolev p ℂ) :
    ∀ᵐ t ∂μ, ∃ s : ℂ, Tendsto (fun N ↦ trigPartialSum f.coeff N t) atTop (𝓝 s) := by
  refine sobolev_fourier_series_ae_convergent_of_sq_decay hp0 hK hβ hμ <|
    f.hasSum_norm_sq.summable.of_nonneg_of_le (fun _ ↦ by positivity) fun n ↦ ?_
  rw [TauCeti.CircleSobolev.weight_def, mul_comm (‖f.coeff n‖ ^ 2)]
  refine mul_le_mul_of_nonneg_right ?_ (sq_nonneg _)
  exact (Real.rpow_le_rpow (y := (1 + |(n : ℝ)|) ^ 2) (by positivity)
    (by have := (sq_abs (n : ℝ)).symm; nlinarith [abs_nonneg (n : ℝ)]) hp0).trans_eq <| by
      rw [← Real.rpow_natCast (1 + |(n : ℝ)|) 2, ← Real.rpow_mul (by positivity)]; ring_nf

private theorem summable_sobolev_of_log_weighted {b : ℝ} (hb0 : 0 < b) {c : ℤ → ℂ}
    (hc : Summable (fun n : ℤ ↦
      ‖c n‖ ^ 2 * |(n : ℝ)| ^ (2 * b) * (Real.logb 2 (|(n : ℝ)| + 1)) ^ 2)) :
    Summable (fun n : ℤ ↦ ‖c n‖ ^ 2 * (1 + (n : ℝ) ^ 2) ^ b) := by
  have h0 : Summable (fun n : ℤ ↦ if n = 0 then ‖c 0‖ ^ 2 else 0) :=
    summable_of_ne_finset_zero (s := {0}) fun n hn ↦ by simp_all
  refine ((hc.mul_left ((2 : ℝ) ^ b)).add h0).of_nonneg_of_le (fun _ ↦ by positivity) fun n ↦ ?_
  by_cases hn : n = 0
  · subst hn; simp
  · simp only [hn, ↓reduceIte, add_zero]
    have habs : (1 : ℝ) ≤ |(n : ℝ)| := by
      have : 1 ≤ n.natAbs := Nat.pos_of_ne_zero (Int.natAbs_ne_zero.mpr hn)
      rw [← Int.cast_abs, ← Int.natCast_natAbs]; exact_mod_cast this
    have hlog : (1 : ℝ) ≤ Real.logb 2 (|(n : ℝ)| + 1) := by
      rw [Real.le_logb_iff_rpow_le (by norm_num : (1 : ℝ) < 2) (by linarith)]
      linarith [Real.rpow_one (2 : ℝ)]
    have hlog2 : (1 : ℝ) ≤ (Real.logb 2 (|(n : ℝ)| + 1)) ^ 2 := by nlinarith
    have h1n : 1 + (n : ℝ) ^ 2 ≤ 2 * |(n : ℝ)| ^ 2 := by
      have : (1 : ℝ) ≤ |(n : ℝ)| ^ 2 := by nlinarith
      rw [sq_abs] at this ⊢; linarith
    have hpow : (1 + (n : ℝ) ^ 2) ^ b ≤ (2 : ℝ) ^ b * |(n : ℝ)| ^ (2 * b) :=
      (Real.rpow_le_rpow (by positivity) h1n hb0.le).trans_eq <| by
        rw [Real.mul_rpow (by norm_num) (by positivity), ← Real.rpow_natCast |(n : ℝ)| 2,
          ← Real.rpow_mul (abs_nonneg _)]; ring_nf
    calc ‖c n‖ ^ 2 * (1 + (n : ℝ) ^ 2) ^ b
        ≤ (2 : ℝ) ^ b * (‖c n‖ ^ 2 * |(n : ℝ)| ^ (2 * b)) := by
          have := mul_le_mul_of_nonneg_left hpow (sq_nonneg ‖c n‖); linarith
      _ ≤ (2 : ℝ) ^ b * (‖c n‖ ^ 2 * |(n : ℝ)| ^ (2 * b) *
            (Real.logb 2 (|(n : ℝ)| + 1)) ^ 2) := by
          have hnn : 0 ≤ ‖c n‖ ^ 2 * |(n : ℝ)| ^ (2 * b) := by positivity
          exact mul_le_mul_of_nonneg_left (by nlinarith) (by positivity)

/-- Section 5 (`main.tex:300-302`): if `b ≤ 1/2`, `1 - 2b < circleFourierDim E` (which
automatically forces `0 < b` since `circleFourierDim E ≤ 1`), and
`∑ |c_n|^2 |n|^{2b} log₂(|n| + 1)^2 < ∞`, then `E` supports a Borel probability measure `μ`
for which the trigonometric series converges `μ`-almost everywhere. -/
theorem fourier_series_ae_convergent_of_fourierDim_gt {b : ℝ} (hb1 : b ≤ 1 / 2)
    {E : Set (AddCircle (1 : ℝ))} (hdim : 1 - 2 * b < circleFourierDim E) {c : ℤ → ℂ}
    (hc : Summable (fun n : ℤ ↦
      ‖c n‖ ^ 2 * |(n : ℝ)| ^ (2 * b) * (Real.logb 2 (|(n : ℝ)| + 1)) ^ 2)) :
    ∃ μ : Measure (AddCircle (1 : ℝ)), IsProbabilityMeasure μ ∧ μ Eᶜ = 0 ∧
      ∀ᵐ t ∂μ, ∃ s : ℂ, Tendsto (fun N ↦ trigPartialSum c N t) atTop (𝓝 s) := by
  have hb_pos : 0 < b := by linarith [circleFourierDim_le_one E]
  obtain ⟨β, μ, K, hβ, _, hprob, hsupp, hK, hμ⟩ :=
    exists_measure_of_lt_circleFourierDim (by linarith : 0 ≤ 1 - 2 * b) hdim
  exact ⟨μ, hprob, hsupp, sobolev_fourier_series_ae_convergent_of_sq_decay hb_pos.le hK hβ hμ
    (summable_sobolev_of_log_weighted hb_pos hc)⟩

/-- Section 5 (`main.tex:300-302`): a trigonometric series satisfying
`∑ |c_n|^2 |n|^{2b} log₂(|n| + 1)^2 < ∞` for `b ≤ 1/2` cannot diverge everywhere on a subset
`E ⊆ AddCircle (1 : ℝ)` of Fourier dimension `> 1 - 2b`. -/
theorem not_everywhere_divergent_of_fourierDim_gt {b : ℝ} (hb1 : b ≤ 1 / 2)
    {E : Set (AddCircle (1 : ℝ))} (hdim : 1 - 2 * b < circleFourierDim E) {c : ℤ → ℂ}
    (hc : Summable (fun n : ℤ ↦
      ‖c n‖ ^ 2 * |(n : ℝ)| ^ (2 * b) * (Real.logb 2 (|(n : ℝ)| + 1)) ^ 2)) :
    ∃ t ∈ E, ∃ s : ℂ, Tendsto (fun N ↦ trigPartialSum c N t) atTop (𝓝 s) := by
  obtain ⟨μ, _, hsupp, hae⟩ := fourier_series_ae_convergent_of_fourierDim_gt hb1 hdim hc
  exact ((ae_iff.mpr hsupp).and hae).exists

/-- Section 5 (`main.tex:300-301`): if a trigonometric series diverges everywhere on a set `E`
of positive Fourier dimension, then `∑ |c_n|^2 |n|^{2b} log₂(|n| + 1)^2 = ∞` for every
`b > (1 - circleFourierDim E) / 2`. -/
theorem not_summable_of_everywhere_divergent_on_pos_fourierDim {E : Set (AddCircle (1 : ℝ))}
    (hE : 0 < circleFourierDim E) {c : ℤ → ℂ}
    (hdiv : ∀ t ∈ E, ¬ ∃ s : ℂ, Tendsto (fun N ↦ trigPartialSum c N t) atTop (𝓝 s))
    {b : ℝ} (hb : (1 - circleFourierDim E) / 2 < b) :
    ¬ Summable (fun n : ℤ ↦
      ‖c n‖ ^ 2 * |(n : ℝ)| ^ (2 * b) * (Real.logb 2 (|(n : ℝ)| + 1)) ^ 2) := by
  intro hc
  have hdim' : 1 - 2 * min b (1 / 2) < circleFourierDim E := by
    rcases min_cases b (1 / 2) with ⟨h, _⟩ | ⟨h, _⟩ <;> linarith
  have hc' : Summable (fun n : ℤ ↦
      ‖c n‖ ^ 2 * |(n : ℝ)| ^ (2 * min b (1 / 2)) * (Real.logb 2 (|(n : ℝ)| + 1)) ^ 2) := by
    refine hc.of_nonneg_of_le (fun _ ↦ by positivity) fun n ↦ ?_
    by_cases hn : n = 0
    · subst hn; simp
    · have habs : (1 : ℝ) ≤ |(n : ℝ)| := by
        rw [← Int.cast_abs, ← Int.natCast_natAbs]
        exact_mod_cast Nat.pos_of_ne_zero (Int.natAbs_ne_zero.mpr hn)
      exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le
        habs (by linarith [min_le_left b (1 / 2)])) (sq_nonneg _)) (sq_nonneg _)
  obtain ⟨t, htE, hconv⟩ := not_everywhere_divergent_of_fourierDim_gt (min_le_right _ _) hdim' hc'
  exact hdiv t htE hconv

/-- Section 5 (`main.tex:294, 302-303`): for `p ≤ 1/2`, `f ∈ TauCeti.CircleSobolev p ℂ`, and
`1 - 2p < circleFourierDim E` (forcing `0 < p`), there exists a Borel probability measure `μ`
supported on `E` such that the Fourier series of `f` converges `μ`-almost everywhere. -/
theorem sobolev_fourier_series_ae_convergent_of_fourierDim_gt {p : ℝ} (hp1 : p ≤ 1 / 2)
    {E : Set (AddCircle (1 : ℝ))} (hdim : 1 - 2 * p < circleFourierDim E)
    (f : TauCeti.CircleSobolev p ℂ) :
    ∃ μ : Measure (AddCircle (1 : ℝ)), IsProbabilityMeasure μ ∧ μ Eᶜ = 0 ∧
      ∀ᵐ t ∂μ, ∃ s : ℂ, Tendsto (fun N ↦ trigPartialSum f.coeff N t) atTop (𝓝 s) := by
  have hp_pos : 0 < p := by linarith [circleFourierDim_le_one E]
  obtain ⟨β, μ, K, hβ, _, hprob, hsupp, hK, hμ⟩ :=
    exists_measure_of_lt_circleFourierDim (by linarith : 0 ≤ 1 - 2 * p) hdim
  exact ⟨μ, hprob, hsupp,
    circleSobolev_fourier_series_ae_convergent_of_sq_decay hp_pos.le hK hβ hμ f⟩

end Papers.arxiv_2103_09594
