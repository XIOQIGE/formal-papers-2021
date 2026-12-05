module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Boris Hanin, "Random neural networks in the
   infinite width limit as Gaussian processes", arXiv:2107.01562,
   https://arxiv.org/abs/2107.01562, DOI: https://doi.org/10.1214/23-aap1933. Original paper
   copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2107_01562.NetworkDefs

import PaperLib.Probability.Moments.Rosenthal
import PaperLib.Probability.Process.MetricKolmogorovChentsov
import Mathlib.Analysis.MeanInequalities

/-!
# Moment Estimates, Chaining Bounds, and Uniform Kolmogorov Increments

Elementary power-splitting and iterated Cauchy–Schwarz bounds, uniform unit-sphere moment bounds
for linear functionals of independent centered random vectors, metric-entropy chaining bounds for
suprema of random linear functionals on Lipschitz images, and uniform multi-layer moment and
Kolmogorov increment bounds for fully connected neural network pre-activations.

## Main declarations

- `Papers.«arxiv-2107.01562».split_abc_pow_le`,
  `Papers.«arxiv-2107.01562».lintegral_prod_le_prod_lintegral_two_pow`,
  `Papers.«arxiv-2107.01562».lintegral_prod_le_prod_lintegral_pow`,
  `Papers.«arxiv-2107.01562».integrable_prod_of_memLp_two_pow`,
  `Papers.«arxiv-2107.01562».integral_prod_le_prod_integral_pow`,
  `Papers.«arxiv-2107.01562».exists_integral_prod_le_prod_integral_pow`.
- `Papers.«arxiv-2107.01562».sup_unit_ball_integral_abs_inner_rpow_le_of_moment_bound`,
  `Papers.«arxiv-2107.01562».sup_unit_ball_integral_abs_inner_pow_le_of_moment_bound`,
  `Papers.«arxiv-2107.01562».sup_unit_ball_integral_abs_inner_rpow_le`,
  `Papers.«arxiv-2107.01562».sup_unit_ball_integral_abs_inner_pow_le`,
  `Papers.«arxiv-2107.01562».sup_unit_ball_integral_inner_pow_le`,
  `Papers.«arxiv-2107.01562».integral_sSup_inner_sub_pow_le`.
- `Papers.«arxiv-2107.01562».memLp_preAct_apply_netMeasure`,
  `Papers.«arxiv-2107.01562».memLp_preAct_apply_hybridNetMeasure`,
  `Papers.«arxiv-2107.01562».exists_uniform_moment_bound_netMeasure`,
  `Papers.«arxiv-2107.01562».exists_uniform_moment_bound_hybridNetMeasure`,
  `Papers.«arxiv-2107.01562».exists_uniform_kolmogorov_increment_bound_netMeasure`,
  `Papers.«arxiv-2107.01562».exists_uniform_kolmogorov_increment_bound_hybridNetMeasure`.

## Source correspondence

Formalizes Section 2.2.1 and the uniform multi-layer moment and Kolmogorov estimates used in
Sections 2.1.3 and 2.2.2 of Boris Hanin, *Random Neural Networks in the Infinite Width Limit as
Gaussian Processes* (`NN_GP.tex`): Lemma 2.7 (`split_abc_pow_le`), Lemma 2.8
(`lintegral_prod_le_prod_lintegral_pow`, `integral_prod_le_prod_integral_pow`,
`exists_integral_prod_le_prod_integral_pow`), Lemma 2.9
(`sup_unit_ball_integral_abs_inner_pow_le_of_moment_bound`,
`sup_unit_ball_integral_abs_inner_pow_le`, `sup_unit_ball_integral_inner_pow_le`), and
Lemma 2.10 (`integral_sSup_inner_sub_pow_le`).
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Filter Topology
open scoped ENNReal NNReal BigOperators

namespace Papers.arxiv_2107_01562

/-! ### Elementary power splitting -/

private lemma add_pow_le_half_sum_one_add_pow {u v : ℝ} (hu : 0 ≤ u) (hv : 0 ≤ v) (k : ℕ) :
    (u + v) ^ k ≤ (1 / 2 : ℝ) * ((1 + u) ^ (2 * k) + (1 + v) ^ (2 * k)) := by
  have hbinom : (u + v) ^ k ≤ (1 + u) ^ k * (1 + v) ^ k := by
    rw [add_pow u v k, add_pow 1 v k, Finset.mul_sum]; refine Finset.sum_le_sum fun j hj ↦ ?_
    have hpow : u ^ j ≤ (1 + u) ^ k := (pow_le_pow_left₀ hu (by linarith) j).trans
      (pow_le_pow_right₀ (by linarith) (Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)))
    calc u ^ j * v ^ (k - j) * (k.choose j : ℝ)
        ≤ (1 + u) ^ k * v ^ (k - j) * (k.choose j : ℝ) := by gcongr
      _ = (1 + u) ^ k * (1 ^ j * v ^ (k - j) * (k.choose j : ℝ)) := by rw [one_pow, one_mul]; ring
  nlinarith [hbinom, sq_nonneg ((1 + u) ^ k - (1 + v) ^ k),
    show ((1 + u) ^ k) ^ 2 = (1 + u) ^ (2 * k) by rw [← pow_mul, mul_comm],
    show ((1 + v) ^ k) ^ 2 = (1 + v) ^ (2 * k) by rw [← pow_mul, mul_comm]]

private lemma add_pow_le_two_pow_one_add_pow {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) {k : ℕ}
    (hk : 1 ≤ k) :
    (a + b) ^ k ≤ 2 ^ (2 * k - 1) * (1 + a ^ (2 * k)) + (1 / 2 : ℝ) * (1 + b) ^ (2 * k) := by
  have h1 := add_pow_le_half_sum_one_add_pow ha hb k
  have h2pow : (2 : ℝ) ^ (2 * k) = 2 * (2 : ℝ) ^ (2 * k - 1) := by
    have hsub : 2 * k - 1 + 1 = 2 * k := Nat.sub_add_cancel (by omega)
    conv_lhs => rw [← hsub, pow_succ']
  have ha_sub : (1 + a) ^ (2 * k) ≤ (2 : ℝ) ^ (2 * k) * (1 + a ^ (2 * k)) := by
    rcases le_total a 1 with ha1 | ha1
    · exact (pow_le_pow_left₀ (by linarith) (by linarith) _).trans
        (le_mul_of_one_le_right (by positivity) (by linarith [pow_nonneg ha (2 * k)]))
    · calc (1 + a) ^ (2 * k) ≤ (2 * a) ^ (2 * k) := pow_le_pow_left₀ (by linarith) (by linarith) _
        _ = (2 : ℝ) ^ (2 * k) * a ^ (2 * k) := mul_pow 2 a (2 * k)
        _ ≤ (2 : ℝ) ^ (2 * k) * (1 + a ^ (2 * k)) := by gcongr; linarith
  have ha_step : (1 / 2 : ℝ) * (1 + a) ^ (2 * k) ≤ 2 ^ (2 * k - 1) * (1 + a ^ (2 * k)) :=
    (mul_le_mul_of_nonneg_left ha_sub (by positivity)).trans_eq (by rw [h2pow]; ring)
  linarith

/-- Elementary three-term power-splitting inequality for nonnegative reals and `1 ≤ k`. -/
theorem split_abc_pow_le {a b c : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hc : 0 ≤ c) {k : ℕ} (hk : 1 ≤ k) :
    (a + b + c) ^ k ≤ 2 ^ (2 * k - 1) * (1 + a ^ (2 * k)) +
      (1 / 4 : ℝ) * ((2 + b) ^ (4 * k) + (1 + c) ^ (4 * k)) := by
  have h1 := add_pow_le_two_pow_one_add_pow ha (add_nonneg hb hc) hk
  have h2 := add_pow_le_half_sum_one_add_pow (show 0 ≤ 1 + b by linarith) hc (2 * k)
  rw [show 1 + (1 + b) = 2 + b by ring, show 2 * (2 * k) = 4 * k by ring] at h2
  rw [show 1 + (b + c) = 1 + b + c by ring] at h1; rw [add_assoc a b c]; linarith

/-! ### Iterated Cauchy–Schwarz product bounds -/

private lemma lintegral_prod_pow_two_le {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] :
    ∀ (m : ℕ) (Y : Fin (2 ^ m) → Ω → ℝ≥0∞), (∀ i, AEMeasurable (Y i) P) →
      ∫⁻ ω, ∏ i, Y i ω ∂P ≤ (∏ i, ∫⁻ ω, Y i ω ^ (2 ^ m) ∂P) ^ ((1 : ℝ) / ((2 ^ m : ℕ) : ℝ))
  | 0, Y, _ => by simp
  | m + 1, Y, hY => by
    let e : Fin (2 ^ m + 2 ^ m) ≃ Fin (2 ^ (m + 1)) := finCongr (by ring)
    let YL : Fin (2 ^ m) → Ω → ℝ≥0∞ := fun j ω ↦ Y (e (Fin.castAdd (2 ^ m) j)) ω
    let YR : Fin (2 ^ m) → Ω → ℝ≥0∞ := fun j ω ↦ Y (e (Fin.natAdd (2 ^ m) j)) ω
    let A : Ω → ℝ≥0∞ := fun ω ↦ ∏ j, YL j ω; let B : Ω → ℝ≥0∞ := fun ω ↦ ∏ j, YR j ω
    have hA : AEMeasurable A P := Finset.aemeasurable_fun_prod _ fun _ _ ↦ hY _
    have hB : AEMeasurable B P := Finset.aemeasurable_fun_prod _ fun _ _ ↦ hY _
    have hcs := ENNReal.lintegral_mul_le_Lp_mul_Lq P
      (Real.holderConjugate_iff.mpr ⟨by norm_num, by norm_num⟩ : (2 : ℝ).HolderConjugate 2) hA hB
    have hpow_half : ∀ (Z : Fin (2 ^ m) → Ω → ℝ≥0∞), (∀ j, AEMeasurable (Z j) P) →
        ∫⁻ ω, (∏ j, Z j ω) ^ (2 : ℝ) ∂P ≤
          (∏ j, ∫⁻ ω, Z j ω ^ (2 ^ (m + 1)) ∂P) ^ ((1 : ℝ) / ((2 ^ m : ℕ) : ℝ)) := fun Z hZ ↦ by
      rw [show (fun ω ↦ (∏ j : Fin (2 ^ m), Z j ω) ^ (2 : ℝ)) = fun ω ↦ ∏ j, Z j ω ^ 2 from by
        ext ω; rw [ENNReal.rpow_two, Finset.prod_pow]]
      refine (lintegral_prod_pow_two_le m (fun j ω ↦ Z j ω ^ 2)
        (fun j ↦ (hZ j).pow_const 2)).trans_eq ?_
      congr 1; refine Finset.prod_congr rfl fun j _ ↦ lintegral_congr fun ω ↦ ?_
      rw [← pow_mul, mul_comm 2 (2 ^ m), pow_succ]
    have hAL := hpow_half YL fun _ ↦ hY _; have hBR := hpow_half YR fun _ ↦ hY _
    have hexp : ((1 : ℝ) / ((2 ^ m : ℕ) : ℝ)) * (1 / 2 : ℝ) =
        (1 : ℝ) / ((2 ^ (m + 1) : ℕ) : ℝ) := by rw [pow_succ]; push_cast; ring
    calc ∫⁻ ω, ∏ i, Y i ω ∂P = ∫⁻ ω, (A * B) ω ∂P := lintegral_congr fun ω ↦ by
          rw [← Fintype.prod_equiv e (fun j ↦ Y (e j) ω) (fun i ↦ Y i ω) fun _ ↦ rfl]
          exact Fin.prod_univ_add (fun j ↦ Y (e j) ω)
      _ ≤ (∫⁻ ω, A ω ^ (2 : ℝ) ∂P) ^ (1 / 2 : ℝ) * (∫⁻ ω, B ω ^ (2 : ℝ) ∂P) ^ (1 / 2 : ℝ) := hcs
      _ ≤ ((∏ j, ∫⁻ ω, YL j ω ^ (2 ^ (m + 1)) ∂P) ^ ((1 : ℝ) / ((2 ^ m : ℕ) : ℝ))) ^
            (1 / 2 : ℝ) *
          ((∏ j, ∫⁻ ω, YR j ω ^ (2 ^ (m + 1)) ∂P) ^ ((1 : ℝ) / ((2 ^ m : ℕ) : ℝ))) ^
            (1 / 2 : ℝ) := by gcongr
      _ = ((∏ j, ∫⁻ ω, YL j ω ^ (2 ^ (m + 1)) ∂P) *
            ∏ j, ∫⁻ ω, YR j ω ^ (2 ^ (m + 1)) ∂P) ^ ((1 : ℝ) / ((2 ^ (m + 1) : ℕ) : ℝ)) := by
          rw [← ENNReal.rpow_mul, ← ENNReal.rpow_mul, hexp,
            ← ENNReal.mul_rpow_of_nonneg _ _ (by positivity)]
      _ = (∏ i, ∫⁻ ω, Y i ω ^ (2 ^ (m + 1)) ∂P) ^ ((1 : ℝ) / ((2 ^ (m + 1) : ℕ) : ℝ)) := by
          congr 1; rw [← Fin.prod_univ_add (fun j ↦ ∫⁻ ω, Y (e j) ω ^ (2 ^ (m + 1)) ∂P)]
          exact Fintype.prod_equiv e (fun j ↦ ∫⁻ ω, Y (e j) ω ^ (2 ^ (m + 1)) ∂P)
            (fun i ↦ ∫⁻ ω, Y i ω ^ (2 ^ (m + 1)) ∂P) fun _ ↦ rfl

/-- Explicit `q = 2 ^ k` Cauchy–Schwarz product moment bound in `ℝ≥0∞` under a probability
measure. -/
theorem lintegral_prod_le_prod_lintegral_two_pow {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {k : ℕ} (X : Fin k → Ω → ℝ≥0∞)
    (hX : ∀ i, AEMeasurable (X i) P) :
    ∫⁻ ω, ∏ i, X i ω ∂P ≤ (∏ i, ∫⁻ ω, X i ω ^ (2 ^ k) ∂P) ^ ((1 : ℝ) / ((2 ^ k : ℕ) : ℝ)) := by
  let e : Fin (k + (2 ^ k - k)) ≃ Fin (2 ^ k) :=
    finCongr (Nat.add_sub_of_le (Nat.lt_pow_self one_lt_two).le)
  let Y : Fin (2 ^ k) → Ω → ℝ≥0∞ := fun i ω ↦ if h : i.1 < k then X ⟨i.1, h⟩ ω else 1
  have hY : ∀ i, AEMeasurable (Y i) P := fun i ↦ by
    dsimp only [Y]; split_ifs; exacts [hX _, aemeasurable_const]
  have hYL : ∀ ω (j : Fin k), Y (e (Fin.castAdd (2 ^ k - k) j)) ω = X j ω := fun ω j ↦ by
    dsimp only [Y]; split_ifs with h
    exacts [congrArg (fun idx ↦ X idx ω) (Fin.ext rfl), absurd j.isLt h]
  have hYR : ∀ ω (j : Fin (2 ^ k - k)), Y (e (Fin.natAdd k j)) ω = 1 := fun ω j ↦ by
    have hnot : ¬ (e (Fin.natAdd k j)).1 < k := by simp [e]
    simp [Y, hnot]
  rw [show (fun ω ↦ ∏ j : Fin k, X j ω) = fun ω ↦ ∏ i : Fin (2 ^ k), Y i ω from funext fun ω ↦ by
      rw [← Fintype.prod_equiv e (fun j ↦ Y (e j) ω) (fun i ↦ Y i ω) fun _ ↦ rfl,
        Fin.prod_univ_add (fun j ↦ Y (e j) ω)]; simp [hYL, hYR],
    show ∏ j : Fin k, ∫⁻ ω, X j ω ^ (2 ^ k) ∂P = ∏ i : Fin (2 ^ k), ∫⁻ ω, Y i ω ^ (2 ^ k) ∂P
      from by rw [← Fintype.prod_equiv e (fun j ↦ ∫⁻ ω, Y (e j) ω ^ (2 ^ k) ∂P)
        (fun i ↦ ∫⁻ ω, Y i ω ^ (2 ^ k) ∂P) fun _ ↦ rfl,
      Fin.prod_univ_add (fun j ↦ ∫⁻ ω, Y (e j) ω ^ (2 ^ k) ∂P)]; simp [hYL, hYR]]
  exact lintegral_prod_pow_two_le k Y hY

/-- Iterated Cauchy–Schwarz product bound for measurable `ℝ≥0∞`-valued random variables under a
probability measure, with exponent `q` depending only on `k`. -/
theorem lintegral_prod_le_prod_lintegral_pow.{u} {k : ℕ} (hk : 1 ≤ k) :
    ∃ q : ℕ, 1 ≤ q ∧ ∀ {Ω : Type u} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
      (X : Fin k → Ω → ℝ≥0∞), (∀ i, Measurable (X i)) →
        ∫⁻ ω, ∏ i, X i ω ∂P ≤ (∏ i, ∫⁻ ω, X i ω ^ q ∂P) ^ ((1 : ℝ) / q) :=
  ⟨2 ^ k, hk.trans (Nat.lt_pow_self one_lt_two).le,
    fun _ _ X hX ↦ lintegral_prod_le_prod_lintegral_two_pow X fun i ↦ (hX i).aemeasurable⟩

/-- A finite product of `k` random variables belonging to `L^(2^k)` on a probability space is
integrable. -/
theorem integrable_prod_of_memLp_two_pow {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {k : ℕ} (X : Fin k → Ω → ℝ)
    (hX_lp : ∀ i, MemLp (X i) ((2 ^ k : ℕ) : ℝ≥0∞) P) :
    Integrable (fun ω ↦ ∏ i, X i ω) P := by
  refine ⟨Finset.aestronglyMeasurable_fun_prod Finset.univ fun i _ ↦ (hX_lp i).aestronglyMeasurable,
    ?_⟩
  have hfin : ∀ i : Fin k, ∫⁻ ω, ‖X i ω‖ₑ ^ (2 ^ k) ∂P < ⊤ := fun i ↦ by
    simpa [HasFiniteIntegral] using
      ((hX_lp i).integrable_eNorm_pow (pow_ne_zero k (by norm_num))).hasFiniteIntegral
  rw [HasFiniteIntegral, show (fun ω ↦ ‖∏ i : Fin k, X i ω‖ₑ) = fun ω ↦ ∏ i : Fin k, ‖X i ω‖ₑ
    from by ext ω; rw [Real.eNorm_eq_ofReal_abs, Finset.abs_prod,
      ENNReal.ofReal_prod_of_nonneg fun _ _ ↦ abs_nonneg _]; simp_rw [← Real.eNorm_eq_ofReal_abs]]
  exact (lintegral_prod_le_prod_lintegral_two_pow (P := P) (fun i ω ↦ ‖X i ω‖ₑ)
    (fun i ↦ (hX_lp i).aestronglyMeasurable.eNorm)).trans_lt
    (ENNReal.rpow_lt_top_of_nonneg (by positivity) (ENNReal.prod_lt_top fun i _ ↦ hfin i).ne)

/-- Explicit `q = 2 ^ k` iterated Cauchy–Schwarz product bound for Bochner integrals of nonnegative
`L^(2^k)` random variables on a probability space. -/
theorem integral_prod_le_prod_integral_pow {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {k : ℕ} (hk : 1 ≤ k) (X : Fin k → Ω → ℝ)
    (hX_nn : ∀ i ω, 0 ≤ X i ω) (hX_lp : ∀ i, MemLp (X i) ((2 ^ k : ℕ) : ℝ≥0∞) P) :
    ∫ ω, ∏ i, X i ω ∂P ≤ (∏ i, ∫ ω, X i ω ^ (2 ^ k) ∂P) ^ ((1 : ℝ) / ((2 ^ k : ℕ) : ℝ)) := by
  have hk_ne : 2 ^ k ≠ 0 := Nat.ne_of_gt (hk.trans (Nat.lt_pow_self one_lt_two).le)
  have hpow_int : ∀ i, Integrable (fun ω ↦ X i ω ^ (2 ^ k)) P := fun i ↦
    ((hX_lp i).integrable_norm_pow hk_ne).congr
      (.of_forall fun ω ↦ by dsimp only; rw [Real.norm_of_nonneg (hX_nn i ω)])
  have hlhs : ENNReal.ofReal (∫ ω, ∏ i, X i ω ∂P) = ∫⁻ ω, ∏ i, ENNReal.ofReal (X i ω) ∂P := by
    rw [ofReal_integral_eq_lintegral_ofReal (integrable_prod_of_memLp_two_pow X hX_lp)
      (.of_forall fun ω ↦ Finset.prod_nonneg fun i _ ↦ hX_nn i ω)]
    exact lintegral_congr fun ω ↦ ENNReal.ofReal_prod_of_nonneg fun i _ ↦ hX_nn i ω
  have hfac : ∀ i, ∫⁻ ω, ENNReal.ofReal (X i ω) ^ (2 ^ k) ∂P =
      ENNReal.ofReal (∫ ω, X i ω ^ (2 ^ k) ∂P) := fun i ↦ by
    rw [ofReal_integral_eq_lintegral_ofReal (hpow_int i)
      (.of_forall fun ω ↦ pow_nonneg (hX_nn i ω) (2 ^ k))]
    exact lintegral_congr fun ω ↦ (ENNReal.ofReal_pow (hX_nn i ω) (2 ^ k)).symm
  have hrhs_nn : 0 ≤ (∏ i, ∫ ω, X i ω ^ (2 ^ k) ∂P) ^ ((1 : ℝ) / ((2 ^ k : ℕ) : ℝ)) :=
    Real.rpow_nonneg
      (Finset.prod_nonneg fun i _ ↦ integral_nonneg fun ω ↦ pow_nonneg (hX_nn i ω) _) _
  have hle := lintegral_prod_le_prod_lintegral_two_pow (fun i ω ↦ ENNReal.ofReal (X i ω))
    fun i ↦ ENNReal.measurable_ofReal.comp_aemeasurable (hX_lp i).aemeasurable
  rw [← hlhs, show (∏ i, ∫⁻ ω, ENNReal.ofReal (X i ω) ^ (2 ^ k) ∂P) ^
        ((1 : ℝ) / ((2 ^ k : ℕ) : ℝ)) =
      ENNReal.ofReal ((∏ i, ∫ ω, X i ω ^ (2 ^ k) ∂P) ^ ((1 : ℝ) / ((2 ^ k : ℕ) : ℝ))) from by
    simp_rw [hfac]
    rw [← ENNReal.ofReal_prod_of_nonneg fun i _ ↦ integral_nonneg fun ω ↦ pow_nonneg (hX_nn i ω) _,
      ENNReal.ofReal_rpow_of_nonneg (Finset.prod_nonneg fun i _ ↦
        integral_nonneg fun ω ↦ pow_nonneg (hX_nn i ω) _) (by positivity)]] at hle
  exact (ENNReal.ofReal_le_ofReal_iff hrhs_nn).mp hle

/-- Existential form of the iterated Cauchy–Schwarz product bound for Bochner integrals on a
probability space, with exponent `q` depending only on `k`. -/
theorem exists_integral_prod_le_prod_integral_pow.{u} {k : ℕ} (hk : 1 ≤ k) :
    ∃ q : ℕ, 1 ≤ q ∧ ∀ {Ω : Type u} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
      (X : Fin k → Ω → ℝ), (∀ i ω, 0 ≤ X i ω) → (∀ i, MemLp (X i) q P) →
        ∫ ω, ∏ i, X i ω ∂P ≤ (∏ i, ∫ ω, X i ω ^ q ∂P) ^ ((1 : ℝ) / q) :=
  ⟨2 ^ k, hk.trans (Nat.lt_pow_self one_lt_two).le,
    fun _ _ X hX_nn hX_lp ↦ integral_prod_le_prod_integral_pow hk X hX_nn hX_lp⟩

/-! ### Uniform unit-sphere marginal moments -/

/-- Moment-uniform bound on `w ↦ |∑ i, w i * u i| ^ p` over all dimensions `n` and unit vectors
`‖u‖ = 1` for any real exponent `p ≥ 2`, with constant `C` depending only on `p` and an `L^p`
moment bound `M` on the centered probability measure `μ`. -/
theorem sup_unit_ball_integral_abs_inner_rpow_le_of_moment_bound {p : ℝ} (hp : 2 ≤ p)
    {M : ℝ} (hM : 0 ≤ M) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (μ : Measure ℝ) [IsProbabilityMeasure μ],
      (∫ x, x ∂μ = 0) → MemLp (id : ℝ → ℝ) (ENNReal.ofReal p) μ →
      (eLpNorm (id : ℝ → ℝ) (ENNReal.ofReal p) μ).toReal ≤ M →
      ∀ (n : ℕ) (u : EuclideanSpace ℝ (Fin n)), ‖u‖ = 1 →
        ∫ w : Fin n → ℝ, |∑ i : Fin n, w i * u i| ^ p ∂(Measure.pi fun _ ↦ μ) ≤ C := by
  have hp_pos : 0 < p := by linarith
  have h2le : (2 : ℝ≥0∞) ≤ ENNReal.ofReal p := by simpa using ENNReal.ofReal_le_ofReal hp
  set C_ros : ℝ := rosenthalExplicitConst * rosenthalOrderScale p
  have hCros_pos : 0 < C_ros := mul_pos rosenthalExplicitConst_pos (rosenthalOrderScale_pos hp)
  refine ⟨(C_ros * M) ^ p, Real.rpow_nonneg (by positivity) p,
    fun μ _ hμ_mean hid_lp hM_bd n u hu ↦ ?_⟩
  set M_p : ℝ≥0∞ := eLpNorm (id : ℝ → ℝ) (ENNReal.ofReal p) μ
  have hMp_le : M_p ≤ ENNReal.ofReal M :=
    (ENNReal.ofReal_toReal hid_lp.eLpNorm_lt_top.ne).symm.trans_le (ENNReal.ofReal_le_ofReal hM_bd)
  have hM2_le : eLpNorm (id : ℝ → ℝ) 2 μ ≤ ENNReal.ofReal M :=
    (eLpNorm_le_eLpNorm_of_exponent_le (μ := μ) (f := (id : ℝ → ℝ)) h2le).trans hMp_le
  let P_n : Measure (Fin n → ℝ) := Measure.pi fun _ ↦ μ
  let X : Fin n → (Fin n → ℝ) → ℝ := fun i w ↦ w i * u i
  have hindep : iIndepFun X P_n := (iIndepFun_pi (μ := fun _ : Fin n ↦ μ) fun _ ↦
    aemeasurable_id).comp (fun i x ↦ x * u i) fun i ↦ measurable_id.mul_const (u i)
  have hmean : ∀ i ∈ (Finset.univ : Finset (Fin n)), ∫ w, X i w ∂P_n = 0 := fun i _ ↦ by
    have hmp := measurePreserving_eval (fun _ : Fin n ↦ μ) i
    have hasm : AEStronglyMeasurable (fun x : ℝ ↦ x * u i) (Measure.map (Function.eval i) P_n) := by
      rw [hmp.map_eq]; exact (measurable_id.mul_const (u i)).aestronglyMeasurable
    have him := integral_map hmp.aemeasurable hasm; rw [hmp.map_eq] at him
    change ∫ w : Fin n → ℝ, (fun x : ℝ ↦ x * u i) (Function.eval i w) ∂P_n = 0
    rw [← him, integral_mul_const, hμ_mean, zero_mul]
  have hLp : ∀ i ∈ (Finset.univ : Finset (Fin n)), MemLp (X i) (ENNReal.ofReal p) P_n :=
    fun i _ ↦ (hid_lp.mul_const (u i)).comp_measurePreserving
      (measurePreserving_eval (fun _ : Fin n ↦ μ) i)
  have heLp_X : ∀ (q : ℝ≥0∞) (i : Fin n),
      eLpNorm (X i) q P_n = ENNReal.ofReal |u i| * eLpNorm (id : ℝ → ℝ) q μ := fun q i ↦ by
    have hmp := measurePreserving_eval (fun _ : Fin n ↦ μ) i
    rw [show X i = (u i • (id : ℝ → ℝ)) ∘ Function.eval i from by
        ext w; simp [X, smul_eq_mul, mul_comm],
      ← eLpNorm_map_measure (aestronglyMeasurable_id.const_smul (u i)) hmp.aemeasurable,
      hmp.map_eq, eLpNorm_const_smul, Real.eNorm_eq_ofReal_abs]
  have hu_sq : ∑ i : Fin n, u i ^ 2 = 1 := by
    have hnorm := EuclideanSpace.norm_sq_eq u
    simp only [Real.norm_eq_abs, sq_abs] at hnorm; rw [hu, one_pow] at hnorm; exact hnorm.symm
  have hL2_sum : eLpNorm (fun w ↦ ∑ i : Fin n, X i w) 2 P_n ≤ ENNReal.ofReal M := by
    rw [hindep.eLpNorm_sum_two_eq hmean (fun i hi ↦ (hLp i hi).mono_exponent h2le)]
    have hterm2 : ∀ i : Fin n, eLpNorm (X i) 2 P_n ^ (2 : ℝ) =
        ENNReal.ofReal (u i ^ 2) * eLpNorm (id : ℝ → ℝ) 2 μ ^ (2 : ℝ) := fun i ↦ by
      rw [heLp_X 2 i, ENNReal.mul_rpow_of_nonneg _ _ (by positivity), ENNReal.rpow_two,
        ENNReal.rpow_two, ← ENNReal.ofReal_pow (abs_nonneg _), sq_abs]
    simp_rw [hterm2, ← Finset.sum_mul, ← ENNReal.ofReal_sum_of_nonneg fun _ _ ↦ sq_nonneg _,
      hu_sq, ENNReal.ofReal_one, one_mul, ← ENNReal.rpow_mul,
      show (2 : ℝ) * (1 / 2 : ℝ) = 1 by norm_num, ENNReal.rpow_one]
    exact hM2_le
  have hLp_sum : (∑ i : Fin n, (eLpNorm (X i) (ENNReal.ofReal p) P_n) ^ p) ^ (1 / p) ≤
      ENNReal.ofReal M := by
    have hsum_le : ∑ i : Fin n, ENNReal.ofReal (|u i| ^ p) ≤ 1 := by
      have hpt : ∀ i : Fin n, |u i| ^ p ≤ u i ^ 2 := fun i ↦ by
        have hle1 : |u i| ≤ 1 := by simpa [hu] using PiLp.norm_apply_le u i
        rcases eq_or_lt_of_le (abs_nonneg (u i)) with h0 | hpos
        · rw [← h0, Real.zero_rpow hp_pos.ne']; exact sq_nonneg _
        · exact (Real.rpow_le_rpow_of_exponent_ge hpos hle1 hp).trans_eq
            (by rw [Real.rpow_two, sq_abs])
      calc ∑ i : Fin n, ENNReal.ofReal (|u i| ^ p)
          ≤ ∑ i : Fin n, ENNReal.ofReal (u i ^ 2) :=
            Finset.sum_le_sum fun i _ ↦ ENNReal.ofReal_le_ofReal (hpt i)
        _ = 1 := by rw [← ENNReal.ofReal_sum_of_nonneg fun _ _ ↦ sq_nonneg _, hu_sq,
            ENNReal.ofReal_one]
    have hterm : ∀ i : Fin n,
        (eLpNorm (X i) (ENNReal.ofReal p) P_n) ^ p = ENNReal.ofReal (|u i| ^ p) * M_p ^ p :=
      fun i ↦ by rw [heLp_X (ENNReal.ofReal p) i, ENNReal.mul_rpow_of_nonneg _ _ hp_pos.le,
        ← ENNReal.ofReal_rpow_of_nonneg (abs_nonneg _) hp_pos.le]
    calc (∑ i : Fin n, (eLpNorm (X i) (ENNReal.ofReal p) P_n) ^ p) ^ (1 / p)
        = ((∑ i : Fin n, ENNReal.ofReal (|u i| ^ p)) * M_p ^ p) ^ (1 / p) := by
          simp_rw [hterm, ← Finset.sum_mul]
      _ ≤ (1 * (ENNReal.ofReal M) ^ p) ^ (1 / p) := by gcongr
      _ = ENNReal.ofReal M := by
          rw [one_mul, ← ENNReal.rpow_mul, mul_one_div_cancel hp_pos.ne', ENNReal.rpow_one]
  have hros := (eLpNorm_sum_le_explicit_rosenthal hp hindep hmean hLp).trans
    (mul_le_mul_of_nonneg_left (max_le hL2_sum hLp_sum) bot_le)
  rw [show rosenthalExplicitConst * rosenthalOrderScale p = C_ros from rfl,
    ← ENNReal.ofReal_mul hCros_pos.le] at hros
  have hpow := ENNReal.rpow_le_rpow hros hp_pos.le
  have hsum_mem := memLp_finsetSum Finset.univ hLp
  have hp0 : ENNReal.ofReal p ≠ 0 := by simp [hp_pos]
  rw [show eLpNorm (fun w : Fin n → ℝ ↦ ∑ i : Fin n, X i w) (ENNReal.ofReal p) P_n ^ p =
      ENNReal.ofReal (∫ w : Fin n → ℝ, |∑ i : Fin n, w i * u i| ^ p ∂P_n) from by
    rw [eLpNorm_eq_eLpNorm' hp0 ENNReal.ofReal_ne_top hsum_mem.aestronglyMeasurable,
      eLpNorm'_eq_lintegral_eNorm, ENNReal.toReal_ofReal hp_pos.le,
      ← ENNReal.rpow_mul, one_div_mul_cancel hp_pos.ne', ENNReal.rpow_one,
      ofReal_integral_eq_lintegral_ofReal (by
        have h1 := hsum_mem.integrable_norm_rpow hp0 ENNReal.ofReal_ne_top
        rw [ENNReal.toReal_ofReal hp_pos.le] at h1; simpa [Real.norm_eq_abs, X] using h1)
        (.of_forall fun _ ↦ Real.rpow_nonneg (abs_nonneg _) p)]
    exact lintegral_congr fun w ↦ by
      rw [Real.eNorm_eq_ofReal_abs, ENNReal.ofReal_rpow_of_nonneg (abs_nonneg _) hp_pos.le],
    ENNReal.ofReal_rpow_of_nonneg (by positivity) hp_pos.le] at hpow
  exact (ENNReal.ofReal_le_ofReal_iff (Real.rpow_nonneg (by positivity) p)).mp hpow

/-- Moment-uniform bound for `|w · u| ^ p` over the Euclidean unit sphere for integers `p ≥ 2`,
with constant `C` depending only on `p` and an `L^p` moment bound `M` on `μ`. -/
theorem sup_unit_ball_integral_abs_inner_pow_le_of_moment_bound {p : ℕ} (hp2 : 2 ≤ p)
    {M : ℝ} (hM : 0 ≤ M) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (μ : Measure ℝ) [IsProbabilityMeasure μ],
      (∫ x, x ∂μ = 0) → MemLp (id : ℝ → ℝ) p μ → (eLpNorm (id : ℝ → ℝ) p μ).toReal ≤ M →
      ∀ (n : ℕ) (u : EuclideanSpace ℝ (Fin n)), ‖u‖ = 1 →
        ∫ w : Fin n → ℝ, |∑ i : Fin n, w i * u i| ^ p ∂(Measure.pi fun _ ↦ μ) ≤ C := by
  obtain ⟨C, hC, hbound⟩ :=
    sup_unit_ball_integral_abs_inner_rpow_le_of_moment_bound (p := (p : ℝ)) (by exact_mod_cast hp2)
      hM
  refine ⟨C, hC, fun μ _ hmean hmom hM_bd n u hu ↦ ?_⟩
  simp_rw [← Real.rpow_natCast |∑ i : Fin n, _ * u i| p]
  exact hbound μ hmean (by simpa using hmom) (by simpa using hM_bd) n u hu

/-- Uniform moment bound on linear projections `w ↦ |∑ i, w i * u i| ^ p` over all dimensions `n`
and unit vectors `‖u‖ = 1` for any real exponent `p ≥ 2` and any centered probability measure `μ`
with finite `p`-th moment. -/
theorem sup_unit_ball_integral_abs_inner_rpow_le {p : ℝ} (hp : 2 ≤ p)
    {μ : Measure ℝ} [IsProbabilityMeasure μ] (hmean : ∫ x, x ∂μ = 0)
    (hmom : MemLp (id : ℝ → ℝ) (ENNReal.ofReal p) μ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (n : ℕ) (u : EuclideanSpace ℝ (Fin n)), ‖u‖ = 1 →
      ∫ w : Fin n → ℝ, |∑ i : Fin n, w i * u i| ^ p ∂(Measure.pi fun _ ↦ μ) ≤ C := by
  obtain ⟨C, hC, hbd⟩ := sup_unit_ball_integral_abs_inner_rpow_le_of_moment_bound hp
    ENNReal.toReal_nonneg (M := (eLpNorm (id : ℝ → ℝ) (ENNReal.ofReal p) μ).toReal)
  exact ⟨C, hC, hbd μ hmean hmom le_rfl⟩

/-- Uniform moment bound for `(w · u) ^ p` over the Euclidean unit sphere for even integers `p ≥ 2`
and any centered probability measure `μ` with finite `p`-th moment. -/
theorem sup_unit_ball_integral_inner_pow_le {p : ℕ} (hp_even : Even p) (hp2 : 2 ≤ p)
    {μ : Measure ℝ} [IsProbabilityMeasure μ] (hmean : ∫ x, x ∂μ = 0)
    (hmom : MemLp (id : ℝ → ℝ) p μ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (n : ℕ) (u : EuclideanSpace ℝ (Fin n)), ‖u‖ = 1 →
      ∫ w : Fin n → ℝ, (∑ i : Fin n, w i * u i) ^ p ∂(Measure.pi fun _ ↦ μ) ≤ C := by
  obtain ⟨C, hC, hbound⟩ := sup_unit_ball_integral_abs_inner_rpow_le (p := (p : ℝ))
    (by exact_mod_cast hp2) hmean (by simpa using hmom)
  refine ⟨C, hC, fun n u hu ↦ ?_⟩
  simp_rw [show ∀ w : Fin n → ℝ, (∑ i : Fin n, w i * u i) ^ p = |∑ i : Fin n, w i * u i| ^ (p : ℝ)
    from fun w ↦ by rw [Real.rpow_natCast, hp_even.pow_abs]]
  exact hbound n u hu

/-- Uniform moment bound for `|w · u| ^ p` over the Euclidean unit sphere for even integers `p ≥ 2`
and any centered probability measure `μ` with finite `p`-th moment. -/
theorem sup_unit_ball_integral_abs_inner_pow_le {p : ℕ} (hp_even : Even p) (hp2 : 2 ≤ p)
    {μ : Measure ℝ} [IsProbabilityMeasure μ] (hmean : ∫ x, x ∂μ = 0)
    (hmom : MemLp (id : ℝ → ℝ) p μ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (n : ℕ) (u : EuclideanSpace ℝ (Fin n)), ‖u‖ = 1 →
      ∫ w : Fin n → ℝ, |∑ i : Fin n, w i * u i| ^ p ∂(Measure.pi fun _ ↦ μ) ≤ C := by
  obtain ⟨C, hC, hbound⟩ := sup_unit_ball_integral_inner_pow_le hp_even hp2 hmean hmom
  exact ⟨C, hC, fun n u hu ↦ by simp_rw [hp_even.pow_abs]; exact hbound n u hu⟩

/-! ### Supremum chaining moment bound -/

private lemma sSup_abs_pow_eq_pow_sSup_abs {α : Type*} [TopologicalSpace α] [CompactSpace α]
    (g : α → ℝ) (hg : Continuous g) (x₀ : α) {k : ℕ} (hk : Even k) :
    sSup (Set.range fun x : α ↦ (g x) ^ k) = (sSup (Set.range fun x : α ↦ |g x|)) ^ k := by
  have _ : Nonempty α := ⟨x₀⟩
  obtain ⟨x_max, -, hx_max⟩ :=
    isCompact_univ.exists_isMaxOn ⟨x₀, Set.mem_univ x₀⟩ hg.abs.continuousOn
  have hle : ∀ x : α, |g x| ≤ |g x_max| := fun x ↦ hx_max (Set.mem_univ x)
  have hsup_abs : sSup (Set.range fun x : α ↦ |g x|) = |g x_max| :=
    le_antisymm (csSup_le (Set.range_nonempty _) (by rintro _ ⟨x, rfl⟩; exact hle x))
      (le_csSup ⟨|g x_max|, by rintro _ ⟨x, rfl⟩; exact hle x⟩ ⟨x_max, rfl⟩)
  have hle_pow : ∀ x : α, (g x) ^ k ≤ |g x_max| ^ k := fun x ↦ by
    rw [← hk.pow_abs]; exact pow_le_pow_left₀ (abs_nonneg _) (hle x) k
  have hsup_pow : sSup (Set.range fun x : α ↦ (g x) ^ k) = |g x_max| ^ k :=
    le_antisymm (csSup_le (Set.range_nonempty _) (by rintro _ ⟨x, rfl⟩; exact hle_pow x))
      (le_csSup ⟨|g x_max| ^ k, by rintro _ ⟨x, rfl⟩; exact hle_pow x⟩
        ⟨x_max, by simp [hk.pow_abs]⟩)
  rw [hsup_abs, hsup_pow]

/-- Uniform moment bound for the supremum of linear increments `(w · (f x - f x₀)) ^ k` over a
compact Lipschitz image, independent of the target dimension `n₁`, map `f`, and basepoint `x₀`. -/
theorem integral_sSup_inner_sub_pow_le {n₀ : ℕ} {k : ℕ} (hk_even : Even k)
    (hk2 : 2 ≤ k) {T₀ : Set (EuclideanSpace ℝ (Fin n₀))} (hT₀ : IsCompact T₀)
    {lam : ℝ} (hlam : 0 < lam) {μ : Measure ℝ} (hμ : IsCenteredUnitVarAllMoments μ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (n₁ : ℕ)
      (f : EuclideanSpace ℝ (Fin n₀) → EuclideanSpace ℝ (Fin n₁)),
      LipschitzWith (Real.toNNReal lam) f → ∀ x₀ : T₀,
        ∫ w : Fin n₁ → ℝ,
          sSup (Set.range fun x : T₀ ↦ (∑ i : Fin n₁, w i * (f x.1 i - f x₀.1 i)) ^ k)
          ∂(Measure.pi fun _ ↦ μ) ≤ C := by
  have hprob_μ := hμ.isProbabilityMeasure; have _ := isCompact_iff_compactSpace.mp hT₀
  set m : ℕ := 2 * max k n₀
  have hm_ge_k : k ≤ m := (le_max_left k n₀).trans (Nat.le_mul_of_pos_left _ (by norm_num))
  have hm_pos : 1 ≤ m := by omega
  have hm_ne : (m : ℝ) ≠ 0 := by positivity
  have hm_finrank : (Module.finrank ℝ (EuclideanSpace ℝ (Fin n₀)) : ℝ) < (m : ℝ) := by
    rw [finrank_euclideanSpace_fin]; have := le_max_right k n₀; exact_mod_cast (by omega : n₀ < m)
  set γ : ℝ := (1 / 2 : ℝ) * (((m : ℝ) - (Module.finrank ℝ (EuclideanSpace ℝ (Fin n₀)) : ℝ)) / m)
  have hγ_pos : 0 < γ := mul_pos (by norm_num) (div_pos (sub_pos.mpr hm_finrank) (by positivity))
  have hγ_lt : γ < ((m : ℝ) - (Module.finrank ℝ (EuclideanSpace ℝ (Fin n₀)) : ℝ)) / (m : ℝ) :=
    mul_lt_of_lt_one_left (div_pos (sub_pos.mpr hm_finrank) (by positivity)) (by norm_num)
  obtain ⟨C_m, _, hCm_bd⟩ := sup_unit_ball_integral_abs_inner_rpow_le (p := (m : ℝ))
    (by exact_mod_cast (by omega : 2 ≤ m)) hμ.2.1 (by simpa using hμ.2.2.2 m)
  set M : ℝ≥0 := Real.toNNReal (C_m * lam ^ m); set D : ℝ := Metric.diam T₀
  set C_hold : ℝ := D ^ (γ * (m : ℝ)) * (metricKolmogorovHolderConst T₀ m m γ : ℝ) * (M : ℝ)
  refine ⟨1 + C_hold, by positivity, fun n₁ f hf x₀ ↦ ?_⟩
  have _ : Nonempty T₀ := ⟨x₀⟩; let P : Measure (Fin n₁ → ℝ) := Measure.pi fun _ ↦ μ
  let X : (Fin n₁ → ℝ) → C(T₀, ℝ) := fun w ↦
    ⟨fun x : T₀ ↦ ∑ i : Fin n₁, w i * f x.1 i, continuous_finsetSum _ fun i _ ↦
      continuous_const.mul ((PiLp.continuous_apply 2 _ i).comp
        (hf.continuous.comp continuous_subtype_val))⟩
  have hmeas_ed : ∀ s t : T₀, Measurable fun w ↦ edist (X w s) (X w t) := fun s t ↦ by
    rw [show (fun w : Fin n₁ → ℝ ↦ edist (X w s) (X w t)) = fun w ↦
      ENNReal.ofReal |(∑ i : Fin n₁, w i * f s.1 i) - (∑ i : Fin n₁, w i * f t.1 i)| from by
      ext w; simp [edist_dist, Real.dist_eq, X]]
    exact ENNReal.measurable_ofReal.comp ((continuous_finsetSum _ fun i _ ↦
      (continuous_apply i).mul continuous_const).sub (continuous_finsetSum _ fun i _ ↦
      (continuous_apply i).mul continuous_const)).abs.measurable
  have hkol : ∀ s t : T₀,
      ∫⁻ w, edist (X w s) (X w t) ^ (m : ℝ) ∂P ≤ (M : ℝ≥0∞) * edist s t ^ (m : ℝ) := fun s t ↦ by
    let v : EuclideanSpace ℝ (Fin n₁) := f s.1 - f t.1
    have hdiff_eq : ∀ w : Fin n₁ → ℝ, X w s - X w t = ∑ i : Fin n₁, w i * v i := fun w ↦ by
      simp only [X, ContinuousMap.coe_mk, ← Finset.sum_sub_distrib, v, PiLp.sub_apply, mul_sub]
    by_cases hv0 : v = 0
    · have hzero : ∀ w : Fin n₁ → ℝ, edist (X w s) (X w t) ^ (m : ℝ) = 0 := fun w ↦ by
        rw [edist_dist, Real.dist_eq, hdiff_eq w]; simp [hv0, show m ≠ 0 by omega]
      simp_rw [hzero, lintegral_zero]; exact bot_le
    · have hv_pos : 0 < ‖v‖ := norm_pos_iff.mpr hv0
      let u : EuclideanSpace ℝ (Fin n₁) := ‖v‖⁻¹ • v
      have hu_norm : ‖u‖ = 1 := by rw [norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ hv_pos.ne']
      have hu_scale : ∀ w : Fin n₁ → ℝ,
          |∑ i : Fin n₁, w i * v i| = ‖v‖ * |∑ i : Fin n₁, w i * u i| := fun w ↦ by
        rw [show ∑ i : Fin n₁, w i * v i = ‖v‖ * ∑ i, w i * u i from by
          rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun i _ ↦ ?_
          change w i * v i = ‖v‖ * (w i * (‖v‖⁻¹ * v i)); field_simp [hv_pos.ne'],
          abs_mul, abs_of_nonneg hv_pos.le]
      have hint_abs_m : Integrable (fun w : Fin n₁ → ℝ ↦ |∑ i : Fin n₁, w i * u i| ^ m) P := by
        simpa [Real.norm_eq_abs] using (memLp_finsetSum Finset.univ fun i : Fin n₁ ↦ fun _ ↦
          ((hμ.2.2.2 m).mul_const (u i)).comp_measurePreserving
            (measurePreserving_eval (fun _ : Fin n₁ ↦ μ) i)).integrable_norm_pow (by omega)
      have hed_eq : ∀ w : Fin n₁ → ℝ, edist (X w s) (X w t) ^ (m : ℝ) =
          ENNReal.ofReal (‖v‖ ^ m) * ENNReal.ofReal (|∑ i : Fin n₁, w i * u i| ^ m) := fun w ↦ by
        rw [edist_dist, Real.dist_eq, hdiff_eq w, hu_scale w,
          ENNReal.ofReal_rpow_of_nonneg (by positivity) (Nat.cast_nonneg m), Real.rpow_natCast,
          mul_pow, ENNReal.ofReal_mul (pow_nonneg hv_pos.le m)]
      simp_rw [hed_eq]; rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top,
        ← ofReal_integral_eq_lintegral_ofReal hint_abs_m (.of_forall fun _ ↦ by positivity)]
      have hlip_v : ‖v‖ ≤ lam * dist s t := by
        simpa only [v, Subtype.dist_eq, dist_eq_norm, Real.coe_toNNReal lam hlam.le] using
          hf.dist_le_mul s.1 t.1
      calc ENNReal.ofReal (‖v‖ ^ m) *
              ENNReal.ofReal (∫ w : Fin n₁ → ℝ, |∑ i : Fin n₁, w i * u i| ^ m ∂P)
          ≤ ENNReal.ofReal (lam ^ m * dist s t ^ m) * ENNReal.ofReal C_m := mul_le_mul'
            (ENNReal.ofReal_le_ofReal ((pow_le_pow_left₀ hv_pos.le hlip_v m).trans_eq
              (mul_pow lam (dist s t) m)))
            (ENNReal.ofReal_le_ofReal (by simpa only [Real.rpow_natCast] using hCm_bd n₁ u hu_norm))
        _ = (M : ℝ≥0∞) * edist s t ^ (m : ℝ) := by
            rw [← ENNReal.ofReal_coe_nnreal, Real.coe_toNNReal _ (by positivity), edist_dist,
              ENNReal.ofReal_rpow_of_nonneg dist_nonneg (Nat.cast_nonneg m), Real.rpow_natCast,
              ← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul (by positivity)]
            congr 1; ring
  have hhold_lint := lintegral_iSup_holder_edist_rpow_le_of_kolmogorov hT₀
    (by exact_mod_cast hm_pos) hm_finrank hγ_pos hγ_lt hmeas_ed hkol
  have hsup_lint : ∫⁻ w : Fin n₁ → ℝ, (⨆ t : T₀, edist (X w t) (X w x₀)) ^ (m : ℝ) ∂P ≤
      ENNReal.ofReal C_hold := by
    rcases (Metric.diam_nonneg : 0 ≤ D).eq_or_lt with hD0 | hDpos
    · have hzero : ∀ w : Fin n₁ → ℝ, (⨆ t : T₀, edist (X w t) (X w x₀)) ^ (m : ℝ) = 0 := fun w ↦ by
        rw [show ⨆ t : T₀, edist (X w t) (X w x₀) = 0 from le_antisymm (iSup_le fun t ↦ by
          have ht : t = x₀ := Subtype.ext (dist_le_zero.mp
            (hD0 ▸ Metric.dist_le_diam_of_mem hT₀.isBounded t.2 x₀.2))
          rw [ht, edist_self]) bot_le, ENNReal.zero_rpow_of_pos (by positivity)]
      simp_rw [hzero, lintegral_zero]; exact bot_le
    · have hpoint : ∀ w : Fin n₁ → ℝ, (⨆ t : T₀, edist (X w t) (X w x₀)) ^ (m : ℝ) ≤
          ENNReal.ofReal (D ^ (γ * (m : ℝ))) * (⨆ (s : T₀) (t : T₀) (_ : s ≠ t),
            edist (X w s) (X w t) / edist s t ^ γ) ^ (m : ℝ) := fun w ↦ by
        have hsup : ⨆ t : T₀, edist (X w t) (X w x₀) ≤ ENNReal.ofReal (D ^ γ) *
            ⨆ (s : T₀) (t : T₀) (_ : s ≠ t), edist (X w s) (X w t) / edist s t ^ γ :=
          iSup_le fun t ↦ by
            by_cases ht : t = x₀
            · rw [ht, edist_self]; exact bot_le
            · have hed_le : edist t x₀ ^ γ ≤ ENNReal.ofReal (D ^ γ) := by
                rw [edist_dist, ENNReal.ofReal_rpow_of_pos (dist_pos.mpr ht)]
                exact ENNReal.ofReal_le_ofReal (Real.rpow_le_rpow dist_nonneg
                  (Metric.dist_le_diam_of_mem hT₀.isBounded t.2 x₀.2) hγ_pos.le)
              rw [show edist (X w t) (X w x₀) =
                  edist t x₀ ^ γ * (edist (X w t) (X w x₀) / edist t x₀ ^ γ) by
                rw [mul_comm, ENNReal.div_mul_cancel
                  (ENNReal.rpow_pos (edist_pos.mpr ht) (edist_ne_top t x₀)).ne'
                  (ENNReal.rpow_ne_top_of_nonneg hγ_pos.le (edist_ne_top t x₀))]]
              exact mul_le_mul' hed_le
                (le_iSup_of_le t (le_iSup_of_le x₀ (le_iSup_of_le ht le_rfl)))
        exact (ENNReal.rpow_le_rpow hsup (Nat.cast_nonneg m)).trans_eq (by
          rw [ENNReal.mul_rpow_of_nonneg _ _ (Nat.cast_nonneg m),
            ENNReal.ofReal_rpow_of_nonneg (Real.rpow_nonneg hDpos.le γ) (Nat.cast_nonneg m),
            ← Real.rpow_mul hDpos.le])
      calc ∫⁻ w, (⨆ t : T₀, edist (X w t) (X w x₀)) ^ (m : ℝ) ∂P
          ≤ ENNReal.ofReal (D ^ (γ * (m : ℝ))) * ∫⁻ w, (⨆ (s : T₀) (t : T₀) (_ : s ≠ t),
                edist (X w s) (X w t) / edist s t ^ γ) ^ (m : ℝ) ∂P :=
            (lintegral_mono hpoint).trans_eq (lintegral_const_mul' _ _ ENNReal.ofReal_ne_top)
        _ ≤ ENNReal.ofReal (D ^ (γ * (m : ℝ))) *
              ((metricKolmogorovHolderConst T₀ m m γ : ℝ≥0∞) * (M : ℝ≥0∞)) := by gcongr
        _ = ENNReal.ofReal C_hold := by
            rw [← ENNReal.ofReal_coe_nnreal, ← ENNReal.ofReal_coe_nnreal,
              ← ENNReal.ofReal_mul (NNReal.coe_nonneg _),
              ← ENNReal.ofReal_mul (Real.rpow_nonneg (Metric.diam_nonneg : 0 ≤ D) _)]
            dsimp only [C_hold]; congr 1; ring
  let S : (Fin n₁ → ℝ) → ℝ := fun w ↦ sSup (Set.range fun x : T₀ ↦ dist (X w x) (X w x₀))
  have hint_m : Integrable (fun w : Fin n₁ → ℝ ↦ S w ^ m) P := by
    simpa only [Real.rpow_natCast] using integrable_sSup_dist_rpow_of_kolmogorov hT₀
      (by exact_mod_cast hm_pos) hm_finrank hmeas_ed hkol x₀
  have hS_max : ∀ w : Fin n₁ → ℝ,
      ∃ x_max : T₀, S w = dist (X w x_max) (X w x₀) ∧ 0 ≤ S w := fun w ↦ by
    obtain ⟨x_max, -, hx_max⟩ := isCompact_univ.exists_isMaxOn ⟨x₀, Set.mem_univ x₀⟩
      ((X w).continuous.dist continuous_const).continuousOn
    have hsup : S w = dist (X w x_max) (X w x₀) := le_antisymm
      (csSup_le (Set.range_nonempty _) (by rintro _ ⟨x, rfl⟩; exact hx_max (Set.mem_univ x)))
      (le_csSup ⟨dist (X w x_max) (X w x₀), by rintro _ ⟨x, rfl⟩; exact hx_max (Set.mem_univ x)⟩
        ⟨x_max, rfl⟩)
    exact ⟨x_max, hsup, hsup ▸ dist_nonneg⟩
  have hS_nn : ∀ w, 0 ≤ S w := fun w ↦ (hS_max w).choose_spec.2
  have hbd_m : ∫ w : Fin n₁ → ℝ, S w ^ m ∂P ≤ C_hold := by
    have hlhs : ENNReal.ofReal (∫ w, S w ^ m ∂P) =
        ∫⁻ w, (⨆ t : T₀, edist (X w t) (X w x₀)) ^ (m : ℝ) ∂P := by
      rw [ofReal_integral_eq_lintegral_ofReal hint_m (.of_forall fun w ↦ pow_nonneg (hS_nn w) m)]
      refine lintegral_congr fun w ↦ ?_
      obtain ⟨x_max, hsup, _⟩ := hS_max w
      have hbdd : BddAbove (Set.range fun t : T₀ ↦ dist (X w t) (X w x₀)) :=
        (isCompact_range ((X w).continuous.dist continuous_const)).bddAbove
      rw [show ⨆ t : T₀, edist (X w t) (X w x₀) = ENNReal.ofReal (S w) from le_antisymm
          (iSup_le fun t ↦ by
            rw [edist_dist]; exact ENNReal.ofReal_le_ofReal (le_csSup hbdd ⟨t, rfl⟩))
          (by rw [hsup, ← edist_dist]; exact le_iSup (fun t : T₀ ↦ edist (X w t) (X w x₀)) x_max),
        ← Real.rpow_natCast (S w) m, ENNReal.ofReal_rpow_of_nonneg (hS_nn w) (Nat.cast_nonneg m)]
    exact (ENNReal.ofReal_le_ofReal_iff (by positivity)).mp (hlhs.symm ▸ hsup_lint)
  have hS_pow_eq : ∀ w : Fin n₁ → ℝ,
      sSup (Set.range fun x : T₀ ↦ (∑ i : Fin n₁, w i * (f x.1 i - f x₀.1 i)) ^ k) = S w ^ k :=
    fun w ↦ by
      let g : T₀ → ℝ := fun x ↦ ∑ i : Fin n₁, w i * (f x.1 i - f x₀.1 i)
      simp_rw [S, show ∀ x : T₀, dist (X w x) (X w x₀) = |g x| from fun x ↦ by
        rw [Real.dist_eq]; congr 1
        simp only [X, g, ContinuousMap.coe_mk, ← Finset.sum_sub_distrib, mul_sub]]
      exact sSup_abs_pow_eq_pow_sSup_abs g (continuous_finsetSum _ fun i _ ↦ continuous_const.mul
        (((PiLp.continuous_apply 2 _ i).comp (hf.continuous.comp continuous_subtype_val)).sub
          continuous_const)) x₀ hk_even
  have hSk_le : ∀ w : Fin n₁ → ℝ, S w ^ k ≤ 1 + S w ^ m := fun w ↦ by
    rcases le_total (S w) 1 with h1 | h1
    · linarith [pow_le_one₀ (hS_nn w) h1 (n := k), pow_nonneg (hS_nn w) m]
    · linarith [pow_le_pow_right₀ h1 hm_ge_k]
  simp_rw [hS_pow_eq]
  calc ∫ w : Fin n₁ → ℝ, S w ^ k ∂P ≤ ∫ w : Fin n₁ → ℝ, (1 + S w ^ m) ∂P :=
        integral_mono (((integrable_const (1 : ℝ)).add hint_m).mono' (by
          rw [show (fun w : Fin n₁ → ℝ ↦ S w ^ k) = fun w ↦ (S w ^ m) ^ ((k : ℝ) / (m : ℝ)) from
            by ext w; rw [← Real.rpow_natCast (S w) m, ← Real.rpow_mul (hS_nn w),
              mul_div_cancel₀ _ hm_ne, Real.rpow_natCast]]
          exact (continuous_id.rpow_const fun _ ↦ Or.inr (by positivity)).comp_aestronglyMeasurable
            hint_m.aestronglyMeasurable) (.of_forall fun w ↦ by
          rw [Real.norm_of_nonneg (pow_nonneg (hS_nn w) k)]; exact hSk_le w))
          ((integrable_const (1 : ℝ)).add hint_m) hSk_le
    _ = 1 + ∫ w : Fin n₁ → ℝ, S w ^ m ∂P := by
        rw [integral_add (integrable_const (1 : ℝ)) hint_m, integral_const, probReal_univ, one_smul]
    _ ≤ 1 + C_hold := by linarith [hbd_m]

/-! ### Multi-layer `MemLp` and uniform moment and increment bounds -/

private lemma measurePreserving_layer_bias (μ : Measure ℝ) [IsProbabilityMeasure μ] (C_b : ℝ≥0)
    (m k : ℕ) (i : Fin k) :
    MeasurePreserving (fun θ : LayerParams m k ↦ θ.2 i) (layerMeasure μ C_b m k)
      (gaussianReal 0 C_b) := by
  rw [layerMeasure_def]; exact (MeasureTheory.measurePreserving_eval _ i).comp
    (MeasureTheory.measurePreserving_snd (μ := Measure.pi fun _ : Fin k ↦ Measure.pi fun _ ↦ μ)
      (ν := Measure.pi fun _ : Fin k ↦ gaussianReal 0 C_b))

private lemma measurePreserving_layer_row (μ : Measure ℝ) [IsProbabilityMeasure μ] (C_b : ℝ≥0)
    (m k : ℕ) (i : Fin k) :
    MeasurePreserving (fun θ : LayerParams m k ↦ θ.1 i) (layerMeasure μ C_b m k)
      (Measure.pi fun _ : Fin m ↦ μ) := by
  rw [layerMeasure_def]; exact (MeasureTheory.measurePreserving_eval _ i).comp
    (MeasureTheory.measurePreserving_fst (μ := Measure.pi fun _ : Fin k ↦ Measure.pi fun _ ↦ μ)
      (ν := Measure.pi fun _ : Fin k ↦ gaussianReal 0 C_b))

private lemma memLp_abs_pow_of_memLp_all {Ω : Type*} [MeasurableSpace Ω] {ν : Measure Ω}
    [IsProbabilityMeasure ν] {f : Ω → ℝ} (hf : ∀ p : ℕ, MemLp f p ν) (k q : ℕ) (hq0 : q ≠ 0) :
    MemLp (fun ω ↦ |f ω| ^ k) q ν := by
  have hmeas_p : AEStronglyMeasurable (fun ω ↦ |f ω| ^ k) ν :=
    ((continuous_abs.pow k).measurable.comp_aemeasurable (hf 1).aemeasurable).aestronglyMeasurable
  rw [← integrable_norm_rpow_iff hmeas_p (Nat.cast_ne_zero.mpr hq0) (ENNReal.natCast_ne_top q),
    ENNReal.toReal_natCast, show (fun ω ↦ ‖|f ω| ^ k‖ ^ (q : ℝ)) = fun ω ↦ ‖f ω‖ ^ (k * q)
      from by ext ω; rw [Real.norm_of_nonneg (pow_nonneg (abs_nonneg _) k), Real.rpow_natCast,
        ← pow_mul, Real.norm_eq_abs]]
  rcases eq_or_ne (k * q) 0 with h0 | hne
  · simp [(mul_eq_zero.mp h0).resolve_right hq0]
  · exact (hf (k * q)).integrable_norm_pow hne

private lemma memLp_poly_comp_of_memLp_all_nat {Ω : Type*} [MeasurableSpace Ω] {ν : Measure Ω}
    [IsProbabilityMeasure ν] {σ : ℝ → ℝ} (hσ : IsPolyBoundedAbsCont σ) {f : Ω → ℝ}
    (hf : ∀ p : ℕ, MemLp f p ν) (q : ℕ) : MemLp (fun ω ↦ σ (f ω)) q ν := by
  obtain ⟨C, k, _, hbound⟩ := hσ.exists_nat_poly_bound
  have hmeas : AEStronglyMeasurable (fun ω ↦ σ (f ω)) ν :=
    (hσ.measurable.comp_aemeasurable (hf 1).aemeasurable).aestronglyMeasurable
  rcases eq_or_ne q 0 with rfl | hq0
  · rw [Nat.cast_zero]; exact memLp_zero_iff_aestronglyMeasurable.mpr hmeas
  · refine (((memLp_const (1 : ℝ)).add (memLp_abs_pow_of_memLp_all hf k q hq0)).const_mul C).mono'
      hmeas (.of_forall fun ω ↦ by simpa [Real.norm_eq_abs] using hbound (f ω))

private lemma memLp_layer_bias_eval {μ : Measure ℝ} [IsProbabilityMeasure μ] (C_b : ℝ≥0)
    (m k : ℕ) (i : Fin k) (r : ℕ) :
    MemLp (fun θ : LayerParams m k ↦ θ.2 i) r (layerMeasure μ C_b m k) :=
  (memLp_id_gaussianReal' (r : ℝ≥0∞) (by simp)).comp_measurePreserving
    (measurePreserving_layer_bias μ C_b m k i)

private lemma memLp_layer_weight_eval {μ : Measure ℝ} (hμ : IsCenteredUnitVarAllMoments μ)
    (C_b : ℝ≥0) (m k : ℕ) (i : Fin k) (j : Fin m) (r : ℕ) :
    MemLp (fun θ : LayerParams m k ↦ θ.1 i j) r (layerMeasure μ C_b m k) := by
  have _ := hμ.isProbabilityMeasure; exact (hμ.2.2.2 r).comp_measurePreserving
    ((MeasureTheory.measurePreserving_eval (fun _ : Fin m ↦ μ) j).comp
      (measurePreserving_layer_row μ C_b m k i))

private lemma memLp_preAct_apply_step {σ : ℝ → ℝ} (hσ : IsPolyBoundedAbsCont σ)
    {μLast : Measure ℝ} (hμLast : IsCenteredUnitVarAllMoments μLast) (C_W : ℝ) (C_b : ℝ≥0)
    {d : ℕ} (n : Fin (d + 3) → ℕ) {ν : Measure (NetParams (Fin.init n))}
    [IsProbabilityMeasure ν]
    (hν : ∀ (x : EuclideanSpace ℝ (Fin (n 0))) (j : Fin (n (Fin.last (d + 1)).castSucc)) (r : ℕ),
      MemLp (fun θ₁ : NetParams (Fin.init n) ↦ preAct σ C_W (Fin.init n) θ₁ x j) r ν)
    (x : EuclideanSpace ℝ (Fin (n 0))) (i : Fin (n (Fin.last (d + 2)))) (r : ℕ) :
    MemLp (fun θ : NetParams n ↦ preAct σ C_W n θ x i) r
      (ν.prod (layerMeasure μLast C_b (n (Fin.last (d + 1)).castSucc) (n (Fin.last (d + 2))))) := by
  have _ := hμLast.isProbabilityMeasure
  let nPrev := n (Fin.last (d + 1)).castSucc; let nOut := n (Fin.last (d + 2))
  let P_layer := layerMeasure μLast C_b nPrev nOut
  have hbias := (memLp_layer_bias_eval (μ := μLast) C_b nPrev nOut i r).comp_measurePreserving
    (MeasureTheory.measurePreserving_snd (μ := ν) (ν := P_layer))
  have hterm : ∀ j : Fin nPrev,
      MemLp (fun θ : NetParams n ↦ θ.2.1 i j * σ (preAct σ C_W (Fin.init n) θ.1 x j)) r
        (ν.prod P_layer) := fun j ↦ by
    have hw := (memLp_layer_weight_eval hμLast C_b nPrev nOut i j (2 * r)).comp_measurePreserving
      (MeasureTheory.measurePreserving_snd (μ := ν) (ν := P_layer))
    have hs := (memLp_poly_comp_of_memLp_all_nat hσ (hν x j) (2 * r)).comp_measurePreserving
      (MeasureTheory.measurePreserving_fst (μ := ν) (ν := P_layer))
    rcases eq_or_ne r 0 with rfl | _
    · exact hw.fun_mul hs (hpqr := ⟨by simp⟩)
    · have _ : ENNReal.HolderTriple ((2 * r : ℕ) : ℝ≥0∞) ((2 * r : ℕ) : ℝ≥0∞) (r : ℝ≥0∞) :=
        ⟨by rw [Nat.cast_mul, Nat.cast_ofNat, ENNReal.mul_inv (Or.inl (by norm_num))
          (Or.inl (by norm_num)), ← two_mul, ← mul_assoc,
          ENNReal.mul_inv_cancel (by norm_num) (by norm_num), one_mul]⟩
      exact hw.fun_mul hs
  rw [show (fun θ : NetParams n ↦ preAct σ C_W n θ x i) = fun θ : NetParams n ↦
      θ.2.2 i + Real.sqrt (C_W / (nPrev : ℝ)) *
        ∑ j : Fin nPrev, θ.2.1 i j * σ (preAct σ C_W (Fin.init n) θ.1 x j)
    from by ext θ; exact preAct_succ_apply σ C_W n θ x i]
  exact hbias.add ((memLp_finsetSum Finset.univ fun j _ ↦ hterm j).const_mul _)

/-- Every coordinate of `preAct` belongs to `MemLp` of every natural-number order under
`netMeasure`. -/
theorem memLp_preAct_apply_netMeasure {σ : ℝ → ℝ} (hσ : IsPolyBoundedAbsCont σ)
    {μ₁ μDeep : Measure ℝ} (hμ₁ : IsCenteredUnitVarAllMoments μ₁)
    (hμDeep : IsCenteredUnitVarAllMoments μDeep) (C_W : ℝ) (C_b : ℝ≥0) :
    ∀ {d : ℕ} (n : Fin (d + 2) → ℕ) (x : EuclideanSpace ℝ (Fin (n 0)))
      (i : Fin (n (Fin.last (d + 1)))) (r : ℕ),
      MemLp (fun θ : NetParams n ↦ preAct σ C_W n θ x i) r (netMeasure μ₁ μDeep C_b n)
  | 0, n, x, i, r => by
    have _ := hμ₁.isProbabilityMeasure; rw [netMeasure_zero]
    rw [show (fun θ : NetParams n ↦ preAct σ C_W n θ x i) = fun θ : NetParams n ↦
        θ.2 i + Real.sqrt (C_W / (n 0 : ℝ)) * ∑ j : Fin (n 0), θ.1 i j * x j
      from by ext θ; exact preAct_zero_apply σ C_W n θ x i]
    exact (memLp_layer_bias_eval (μ := μ₁) C_b (n 0) (n 1) i r).add ((memLp_finsetSum Finset.univ
      fun j : Fin (n 0) ↦ fun _ ↦
        (memLp_layer_weight_eval hμ₁ C_b (n 0) (n 1) i j r).mul_const (x j)).const_mul _)
  | _ + 1, n, x, i, r => by
    have _ := hμ₁.isProbabilityMeasure; have _ := hμDeep.isProbabilityMeasure; rw [netMeasure_succ]
    exact memLp_preAct_apply_step hσ hμDeep C_W C_b n
      (fun x' j r' ↦ memLp_preAct_apply_netMeasure hσ hμ₁ hμDeep C_W C_b (Fin.init n) x' j r') x i r

/-- Every coordinate of `preAct` belongs to `MemLp` of every natural-number order under
`hybridNetMeasure`. -/
theorem memLp_preAct_apply_hybridNetMeasure {σ : ℝ → ℝ} (hσ : IsPolyBoundedAbsCont σ)
    {μ₁ μDeep μLast : Measure ℝ} (hμ₁ : IsCenteredUnitVarAllMoments μ₁)
    (hμDeep : IsCenteredUnitVarAllMoments μDeep) (hμLast : IsCenteredUnitVarAllMoments μLast)
    (C_W : ℝ) (C_b : ℝ≥0) {d : ℕ} (n : Fin (d + 3) → ℕ)
    (x : EuclideanSpace ℝ (Fin (n 0))) (i : Fin (n (Fin.last (d + 2)))) (r : ℕ) :
    MemLp (fun θ : NetParams n ↦ preAct σ C_W n θ x i) r
      (hybridNetMeasure μ₁ μDeep μLast C_b n) := by
  have _ := hμ₁.isProbabilityMeasure; have _ := hμDeep.isProbabilityMeasure
  rw [hybridNetMeasure_def]
  exact memLp_preAct_apply_step hσ hμLast C_W C_b n
    (fun x' j r' ↦ memLp_preAct_apply_netMeasure hσ hμ₁ hμDeep C_W C_b (Fin.init n) x' j r') x i r

private lemma integral_abs_pow_le_one_add_even {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {f : Ω → ℝ} {r m : ℕ} (hr_le : r ≤ 2 * m) (hm_ne : 2 * m ≠ 0)
    (hf_r : MemLp f r P) (hf_even : MemLp f ((2 * m : ℕ) : ℝ≥0∞) P) :
    ∫ ω, |f ω| ^ r ∂P ≤ 1 + ∫ ω, |f ω| ^ (2 * m) ∂P := by
  have hint_even : Integrable (fun ω ↦ |f ω| ^ (2 * m)) P := by
    simpa [Real.norm_eq_abs] using hf_even.integrable_norm_pow hm_ne
  have hint_r : Integrable (fun ω ↦ |f ω| ^ r) P := by
    rcases eq_or_ne r 0 with rfl | hr0
    · simpa only [pow_zero] using (integrable_const (1 : ℝ) : Integrable (fun _ : Ω ↦ (1 : ℝ)) P)
    · simpa [Real.norm_eq_abs] using hf_r.integrable_norm_pow hr0
  calc ∫ ω, |f ω| ^ r ∂P ≤ ∫ ω, (1 + |f ω| ^ (2 * m)) ∂P :=
        integral_mono hint_r ((integrable_const (1 : ℝ)).add hint_even) fun ω ↦ by
          rcases le_total |f ω| 1 with h1 | h1
          · linarith [pow_le_one₀ (abs_nonneg _) h1 (n := r), pow_nonneg (abs_nonneg (f ω)) (2 * m)]
          · linarith [pow_le_pow_right₀ h1 hr_le]
    _ = 1 + ∫ ω, |f ω| ^ (2 * m) ∂P := by
        rw [integral_add (integrable_const (1 : ℝ)) hint_even, integral_const,
          probReal_univ, one_smul]

private lemma enorm_rpow_euclidean_le_sum {nOut m : ℕ} (hm : 1 ≤ m)
    (v : EuclideanSpace ℝ (Fin nOut)) :
    ‖v‖ ^ (2 * m) ≤ (nOut : ℝ) ^ (m - 1) * ∑ i : Fin nOut, |v i| ^ (2 * m) := by
  have hsq : ‖v‖ ^ 2 = ∑ i : Fin nOut, |v i| ^ 2 := by
    simpa [Real.norm_eq_abs] using EuclideanSpace.norm_sq_eq v
  have hrpow := Real.rpow_sum_le_const_mul_sum_rpow_of_nonneg
    (s := (Finset.univ : Finset (Fin nOut))) (f := fun i ↦ |v i| ^ 2)
    (by exact_mod_cast hm : (1 : ℝ) ≤ (m : ℝ)) (fun _ _ ↦ sq_nonneg _)
  simp only [Finset.card_univ, Fintype.card_fin] at hrpow
  rw [← hsq, Real.rpow_natCast, ← pow_mul, mul_comm 2 m] at hrpow
  have hr1 : ((nOut : ℝ)) ^ ((m : ℝ) - 1) = (nOut : ℝ) ^ (m - 1) := by
    rw [← Real.rpow_natCast (nOut : ℝ) (m - 1), Nat.cast_sub hm, Nat.cast_one]
  have hterm : ∀ i : Fin nOut, (|v i| ^ 2) ^ (m : ℝ) = |v i| ^ (2 * m) := fun i ↦ by
    rw [Real.rpow_natCast, ← pow_mul, mul_comm 2 m]
  simp_rw [hr1, hterm] at hrpow; simpa only [mul_comm m 2] using hrpow

private lemma layerMeasure_abs_bias_add_inner_pow_le {μ : Measure ℝ}
    (hμ : IsCenteredUnitVarAllMoments μ) {C_W : ℝ} (hCW : 0 ≤ C_W) (C_b : ℝ≥0)
    (bScale : ℝ) (hbScale : 0 ≤ bScale) {m : ℕ} (hm : 1 ≤ m) :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ (nPrev nOut : ℕ), 0 < nPrev →
      ∀ (v : Fin nPrev → ℝ) (i : Fin nOut),
        ∫ θ : LayerParams nPrev nOut,
          |bScale * θ.2 i + Real.sqrt (C_W / (nPrev : ℝ)) * ∑ j : Fin nPrev, θ.1 i j * v j| ^
            (2 * m) ∂(layerMeasure μ C_b nPrev nOut) ≤
        2 ^ (2 * m) * bScale ^ (2 * m) * (∫ b : ℝ, |b| ^ (2 * m) ∂(gaussianReal 0 C_b)) +
          B * ((nPrev : ℝ)⁻¹ * ∑ j : Fin nPrev, |v j| ^ (2 * m)) := by
  have hprob := hμ.isProbabilityMeasure
  obtain ⟨C_marg, _, hCmarg_bd⟩ := sup_unit_ball_integral_abs_inner_pow_le (p := 2 * m)
    (even_two_mul m) (by omega) hμ.2.1 (hμ.2.2.2 (2 * m))
  set B_bias : ℝ := ∫ b : ℝ, |b| ^ (2 * m) ∂(gaussianReal 0 C_b)
  set B : ℝ := 2 ^ (2 * m) * C_marg * C_W ^ m
  refine ⟨B, by positivity, fun nPrev nOut hnPrev v i ↦ ?_⟩
  let P_l := layerMeasure μ C_b nPrev nOut
  let F_b : LayerParams nPrev nOut → ℝ := fun θ ↦ |bScale * θ.2 i| ^ (2 * m)
  let F_w : LayerParams nPrev nOut → ℝ :=
    fun θ ↦ |Real.sqrt (C_W / (nPrev : ℝ)) * ∑ j : Fin nPrev, θ.1 i j * v j| ^ (2 * m)
  have hmb := (memLp_layer_bias_eval (μ := μ) C_b nPrev nOut i (2 * m)).const_mul bScale
  have hmw := (memLp_finsetSum Finset.univ fun j _ ↦ (memLp_layer_weight_eval hμ C_b nPrev nOut i j
    (2 * m)).mul_const (v j)).const_mul (Real.sqrt (C_W / (nPrev : ℝ)))
  have hF_b_int : Integrable F_b P_l := (hmb.integrable_norm_pow (by omega)).congr
    (.of_forall fun _ ↦ by dsimp only [F_b]; rw [Real.norm_eq_abs])
  have hF_w_int : Integrable F_w P_l := (hmw.integrable_norm_pow (by omega)).congr
    (.of_forall fun _ ↦ by dsimp only [F_w]; rw [Real.norm_eq_abs])
  have hF_lhs_int : Integrable (fun θ : LayerParams nPrev nOut ↦ |bScale * θ.2 i +
      Real.sqrt (C_W / (nPrev : ℝ)) * ∑ j : Fin nPrev, θ.1 i j * v j| ^ (2 * m)) P_l :=
    ((hmb.add hmw).integrable_norm_pow (by omega)).congr (.of_forall fun _ ↦ by simp)
  have hint_b : ∫ θ, F_b θ ∂P_l = bScale ^ (2 * m) * B_bias := by
    have hmp := measurePreserving_layer_bias μ C_b nPrev nOut i
    have hasm : AEStronglyMeasurable (fun b : ℝ ↦ bScale ^ (2 * m) * |b| ^ (2 * m))
        (Measure.map (fun θ : LayerParams nPrev nOut ↦ θ.2 i) P_l) := hmp.map_eq ▸
      (continuous_const.mul (continuous_abs.pow (2 * m))).aestronglyMeasurable
    have him := integral_map hmp.aemeasurable hasm; rw [hmp.map_eq] at him
    rw [show ∫ θ, F_b θ ∂P_l = ∫ θ, (fun b : ℝ ↦ bScale ^ (2 * m) * |b| ^ (2 * m)) (θ.2 i) ∂P_l
        from by congr 1; ext θ; dsimp only [F_b]; rw [abs_mul, abs_of_nonneg hbScale, mul_pow],
      ← him, integral_const_mul]
  have hint_w : ∫ θ, F_w θ ∂P_l ≤
      B / (2 ^ (2 * m)) * ((nPrev : ℝ)⁻¹ * ∑ j : Fin nPrev, |v j| ^ (2 * m)) := by
    let P_row : Measure (Fin nPrev → ℝ) := Measure.pi fun _ ↦ μ
    have hmp := measurePreserving_layer_row μ C_b nPrev nOut i
    have hmeas_w : AEStronglyMeasurable (fun w : Fin nPrev → ℝ ↦
        (Real.sqrt (C_W / (nPrev : ℝ))) ^ (2 * m) * |∑ j : Fin nPrev, w j * v j| ^ (2 * m))
        (Measure.map (fun θ : LayerParams nPrev nOut ↦ θ.1 i) P_l) := hmp.map_eq ▸
      (continuous_const.mul ((continuous_finsetSum _ fun j _ ↦
        (continuous_apply j).mul continuous_const).abs.pow (2 * m))).aestronglyMeasurable
    have him := integral_map hmp.aemeasurable hmeas_w; rw [hmp.map_eq] at him
    rw [show ∫ θ, F_w θ ∂P_l = ∫ θ, (fun w : Fin nPrev → ℝ ↦
        (Real.sqrt (C_W / (nPrev : ℝ))) ^ (2 * m) * |∑ j : Fin nPrev, w j * v j| ^ (2 * m))
        (θ.1 i) ∂P_l from by
      congr 1; ext θ; dsimp only [F_w]; rw [abs_mul, abs_of_nonneg (Real.sqrt_nonneg _), mul_pow],
      ← him, integral_const_mul]
    let vec : EuclideanSpace ℝ (Fin nPrev) := WithLp.toLp 2 v
    have hinner_bd : ∫ w : Fin nPrev → ℝ, |∑ j : Fin nPrev, w j * v j| ^ (2 * m) ∂P_row ≤
        C_marg * ‖vec‖ ^ (2 * m) := by
      by_cases hvec0 : vec = 0
      · have hv0 : ∀ j, v j = 0 := fun j ↦ by
          simpa [vec] using congr_fun (congrArg WithLp.ofLp hvec0) j
        simp [hv0, hvec0, zero_pow (by omega : 2 * m ≠ 0)]
      · have hvec_pos : 0 < ‖vec‖ := norm_pos_iff.mpr hvec0
        let u : EuclideanSpace ℝ (Fin nPrev) := ‖vec‖⁻¹ • vec
        have hu : ‖u‖ = 1 := by rw [norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ hvec_pos.ne']
        rw [show (fun w : Fin nPrev → ℝ ↦ |∑ j : Fin nPrev, w j * v j| ^ (2 * m)) =
            fun w : Fin nPrev → ℝ ↦ ‖vec‖ ^ (2 * m) * |∑ j : Fin nPrev, w j * u j| ^ (2 * m)
          from by ext w; rw [show ∑ j : Fin nPrev, w j * v j = ‖vec‖ * ∑ j, w j * u j from by
            rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun j _ ↦ ?_
            change w j * v j = ‖vec‖ * (w j * (‖vec‖⁻¹ * v j)); field_simp [hvec_pos.ne'],
            abs_mul, abs_of_nonneg hvec_pos.le, mul_pow], integral_const_mul]
        exact (mul_le_mul_of_nonneg_left (hCmarg_bd nPrev u hu)
          (pow_nonneg hvec_pos.le (2 * m))).trans_eq (mul_comm _ _)
    have hnp : (nPrev : ℝ) ^ m = (nPrev : ℝ) * (nPrev : ℝ) ^ (m - 1) := by
      have hsub : m - 1 + 1 = m := Nat.sub_add_cancel hm; conv_lhs => rw [← hsub, pow_succ']
    calc Real.sqrt (C_W / (nPrev : ℝ)) ^ (2 * m) * ∫ w, |∑ j, w j * v j| ^ (2 * m) ∂P_row
        ≤ (C_W / (nPrev : ℝ)) ^ m * (C_marg * ‖vec‖ ^ (2 * m)) := by
          rw [pow_mul, Real.sq_sqrt (div_nonneg hCW (Nat.cast_nonneg _))]
          exact mul_le_mul_of_nonneg_left hinner_bd
            (pow_nonneg (div_nonneg hCW (Nat.cast_nonneg _)) m)
      _ ≤ (C_W / (nPrev : ℝ)) ^ m * (C_marg * ((nPrev : ℝ) ^ (m - 1) *
            ∑ j : Fin nPrev, |v j| ^ (2 * m))) := by
          have : ∑ j : Fin nPrev, |vec j| ^ (2 * m) = ∑ j : Fin nPrev, |v j| ^ (2 * m) := rfl
          rw [← this]; exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
            (enorm_rpow_euclidean_le_sum hm vec) (by positivity))
            (pow_nonneg (div_nonneg hCW (Nat.cast_nonneg _)) m)
      _ = B / 2 ^ (2 * m) * ((nPrev : ℝ)⁻¹ * ∑ j : Fin nPrev, |v j| ^ (2 * m)) := by
          rw [div_pow, hnp]; dsimp only [B]; field_simp [(Nat.cast_pos.mpr hnPrev).ne']
  calc ∫ θ, |bScale * θ.2 i + Real.sqrt (C_W / (nPrev : ℝ)) * ∑ j, θ.1 i j * v j| ^ (2 * m) ∂P_l
      ≤ ∫ θ, 2 ^ (2 * m) * (F_b θ + F_w θ) ∂P_l :=
        integral_mono hF_lhs_int ((hF_b_int.add hF_w_int).const_mul _) fun θ ↦ by
          set a := bScale * θ.2 i
          set b := Real.sqrt (C_W / (nPrev : ℝ)) * ∑ j : Fin nPrev, θ.1 i j * v j
          have hmax_le : (max |a| |b|) ^ (2 * m) ≤ F_b θ + F_w θ := by
            rcases le_total |a| |b| with h | h
            · rw [max_eq_right h]; exact le_add_of_nonneg_left (pow_nonneg (abs_nonneg _) _)
            · rw [max_eq_left h]; exact le_add_of_nonneg_right (pow_nonneg (abs_nonneg _) _)
          calc |a + b| ^ (2 * m) ≤ (2 * max |a| |b|) ^ (2 * m) := pow_le_pow_left₀ (abs_nonneg _)
                (by linarith [abs_add_le a b, le_max_left |a| |b|, le_max_right |a| |b|]) _
            _ = 2 ^ (2 * m) * (max |a| |b|) ^ (2 * m) := mul_pow 2 _ _
            _ ≤ 2 ^ (2 * m) * (F_b θ + F_w θ) := mul_le_mul_of_nonneg_left hmax_le (by positivity)
    _ = 2 ^ (2 * m) * (∫ θ, F_b θ ∂P_l + ∫ θ, F_w θ ∂P_l) := by
        rw [integral_const_mul, integral_add hF_b_int hF_w_int]
    _ ≤ 2 ^ (2 * m) * (bScale ^ (2 * m) * B_bias +
          B / 2 ^ (2 * m) * ((nPrev : ℝ)⁻¹ * ∑ j : Fin nPrev, |v j| ^ (2 * m))) := by
        gcongr; exact hint_b.le
    _ = 2 ^ (2 * m) * bScale ^ (2 * m) * B_bias +
          B * ((nPrev : ℝ)⁻¹ * ∑ j : Fin nPrev, |v j| ^ (2 * m)) := by
        rw [mul_add, ← mul_assoc (2 ^ (2 * m) : ℝ), ← mul_assoc (2 ^ (2 * m) : ℝ),
          mul_div_cancel₀ _ (by positivity)]

private lemma layerMeasure_abs_inner_pow_le {μ : Measure ℝ} (hμ : IsCenteredUnitVarAllMoments μ)
    {C_W : ℝ} (hCW : 0 ≤ C_W) (C_b : ℝ≥0) {m : ℕ} (hm : 1 ≤ m) :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ (nPrev nOut : ℕ), 0 < nPrev → ∀ (v : Fin nPrev → ℝ) (i : Fin nOut),
      ∫ θ : LayerParams nPrev nOut, |Real.sqrt (C_W / (nPrev : ℝ)) *
        ∑ j : Fin nPrev, θ.1 i j * v j| ^ (2 * m) ∂(layerMeasure μ C_b nPrev nOut) ≤
        B * ((nPrev : ℝ)⁻¹ * ∑ j : Fin nPrev, |v j| ^ (2 * m)) := by
  obtain ⟨B, hB, hbd⟩ := layerMeasure_abs_bias_add_inner_pow_le hμ hCW C_b 0 le_rfl hm
  exact ⟨B, hB, fun nPrev nOut hnPrev v i ↦ by
    simpa [zero_pow (by omega : 2 * m ≠ 0)] using hbd nPrev nOut hnPrev v i⟩

private lemma fin_last_castSucc_pos {L : ℕ} {n : Fin (L + 3) → ℕ}
    (hn : ∀ l : Fin (L + 1), 0 < n l.castSucc.succ) : 0 < n (Fin.last (L + 1)).castSucc := by
  rw [show (Fin.last (L + 1)).castSucc = (Fin.last L).castSucc.succ from by ext; simp]
  exact hn (Fin.last L)

private lemma fin_init_castSucc_succ_pos {L : ℕ} {n : Fin (L + 3) → ℕ}
    (hn : ∀ l : Fin (L + 1), 0 < n l.castSucc.succ) (l : Fin L) :
    0 < (Fin.init n) l.castSucc.succ := by
  change 0 < n (l.castSucc.succ).castSucc
  rw [show (l.castSucc.succ).castSucc = l.castSucc.castSucc.succ from by ext; simp]
  exact hn l.castSucc

private lemma layer_step_uniform_moment_bound {σ : ℝ → ℝ} (hσ : IsPolyBoundedAbsCont σ)
    {μ₁ μDeep μLast : Measure ℝ} (hμ₁ : IsCenteredUnitVarAllMoments μ₁)
    (hμDeep : IsCenteredUnitVarAllMoments μDeep) (hμLast : IsCenteredUnitVarAllMoments μLast)
    {C_W : ℝ} (hCW : 0 ≤ C_W) (C_b : ℝ≥0) {L : ℕ} (R : ℝ)
    (ih : ∀ r : ℕ, ∃ M : ℝ, 0 ≤ M ∧
      ∀ (n : Fin (L + 2) → ℕ), (∀ l : Fin L, 0 < n l.castSucc.succ) →
        ∀ (x : EuclideanSpace ℝ (Fin (n 0))), ‖x‖ ≤ R →
          ∀ (j : Fin (n (Fin.last (L + 1)))),
            ∫ θ₁ : NetParams n, |preAct σ C_W n θ₁ x j| ^ r ∂(netMeasure μ₁ μDeep C_b n) ≤ M) :
    ∀ r : ℕ, ∃ M : ℝ, 0 ≤ M ∧
      ∀ (n : Fin (L + 3) → ℕ), (∀ l : Fin (L + 1), 0 < n l.castSucc.succ) →
        ∀ (x : EuclideanSpace ℝ (Fin (n 0))), ‖x‖ ≤ R →
          ∀ (i : Fin (n (Fin.last (L + 2)))),
            ∫ θ : NetParams n, |preAct σ C_W n θ x i| ^ r
              ∂(hybridNetMeasure μ₁ μDeep μLast C_b n) ≤ M := by
  have hprob₁ := hμ₁.isProbabilityMeasure; have hprobD := hμDeep.isProbabilityMeasure
  have hprobL := hμLast.isProbabilityMeasure
  obtain ⟨C_σ, k_σ, hCσ, hbound⟩ := hσ.exists_nat_poly_bound
  intro r; set m : ℕ := max r 1; have hm1 : 1 ≤ m := le_max_right r 1
  obtain ⟨M_prev, _, hMprev_bd⟩ := ih (2 * m * k_σ)
  obtain ⟨B, _, hlayer_bd⟩ :=
    layerMeasure_abs_bias_add_inner_pow_le hμLast hCW C_b 1 zero_le_one hm1
  set A : ℝ := 2 ^ (2 * m) * (1 : ℝ) ^ (2 * m) * ∫ b : ℝ, |b| ^ (2 * m) ∂(gaussianReal 0 C_b)
  set M_even : ℝ := A + B * ((2 * C_σ) ^ (2 * m) * (1 + M_prev))
  refine ⟨1 + M_even, by positivity, fun n hn_pos x hxR i ↦ ?_⟩
  let nPrev := n (Fin.last (L + 1)).castSucc; let nOut := n (Fin.last (L + 2))
  have hnPrev_pos : 0 < nPrev := fin_last_castSucc_pos hn_pos
  have hinit_pos : ∀ l : Fin L, 0 < (Fin.init n) l.castSucc.succ :=
    fin_init_castSucc_succ_pos hn_pos
  let P_prev := netMeasure μ₁ μDeep C_b (Fin.init n)
  let P_layer := layerMeasure μLast C_b (n (Fin.last (L + 1)).castSucc) (n (Fin.last (L + 2)))
  let P := hybridNetMeasure μ₁ μDeep μLast C_b n
  have hP_eq : P = P_prev.prod P_layer := hybridNetMeasure_def μ₁ μDeep μLast C_b n
  have hmem_lhs := memLp_preAct_apply_hybridNetMeasure hσ hμ₁ hμDeep hμLast C_W C_b n x i (2 * m)
  have hr_to_even := integral_abs_pow_le_one_add_even
    ((le_max_left r 1).trans (Nat.le_mul_of_pos_left m (by norm_num))) (by omega)
    (memLp_preAct_apply_hybridNetMeasure hσ hμ₁ hμDeep hμLast C_W C_b n x i r) hmem_lhs
  have hint_lhs : Integrable (fun θ : NetParams n ↦ |preAct σ C_W n θ x i| ^ (2 * m)) P := by
    simpa [Real.norm_eq_abs] using hmem_lhs.integrable_norm_pow (by omega)
  have hpair_eq : ∀ q : NetParams (Fin.init n) ×
      LayerParams (n (Fin.last (L + 1)).castSucc) (n (Fin.last (L + 2))),
      |preAct σ C_W n q x i| ^ (2 * m) = |1 * q.2.2 i + Real.sqrt (C_W / (nPrev : ℝ)) *
        ∑ j : Fin nPrev, q.2.1 i j * σ (preAct σ C_W (Fin.init n) q.1 x j)| ^ (2 * m) := by
    intro q; rw [one_mul]; exact congrArg (fun t ↦ |t| ^ (2 * m)) (preAct_succ_apply σ C_W n q x i)
  have hint_prod : Integrable (fun q : NetParams (Fin.init n) ×
      LayerParams (n (Fin.last (L + 1)).castSucc) (n (Fin.last (L + 2))) ↦
      |1 * q.2.2 i + Real.sqrt (C_W / (nPrev : ℝ)) *
        ∑ j : Fin nPrev, q.2.1 i j * σ (preAct σ C_W (Fin.init n) q.1 x j)| ^ (2 * m))
      (P_prev.prod P_layer) := (hP_eq ▸ hint_lhs).congr (.of_forall hpair_eq)
  have hsig_int : ∀ j : Fin nPrev, Integrable (fun θ₁ : NetParams (Fin.init n) ↦
      |σ (preAct σ C_W (Fin.init n) θ₁ x j)| ^ (2 * m)) P_prev := fun j ↦ by
    simpa [Real.norm_eq_abs] using (memLp_poly_comp_of_memLp_all_nat hσ
      (memLp_preAct_apply_netMeasure hσ hμ₁ hμDeep C_W C_b (Fin.init n) x j)
      (2 * m)).integrable_norm_pow (by omega)
  have hsig_bd : ∀ j : Fin nPrev,
      ∫ θ₁ : NetParams (Fin.init n), |σ (preAct σ C_W (Fin.init n) θ₁ x j)| ^ (2 * m) ∂P_prev ≤
        (2 * C_σ) ^ (2 * m) * (1 + M_prev) := fun j ↦ by
    have hint_k : Integrable (fun θ₁ : NetParams (Fin.init n) ↦
        |preAct σ C_W (Fin.init n) θ₁ x j| ^ (2 * m * k_σ)) P_prev := by
      rcases eq_or_ne k_σ 0 with rfl | hk0
      · simp
      · simpa [Real.norm_eq_abs] using (memLp_preAct_apply_netMeasure hσ hμ₁ hμDeep C_W C_b
          (Fin.init n) x j (2 * m * k_σ)).integrable_norm_pow (by positivity)
    calc ∫ θ₁, |σ (preAct σ C_W (Fin.init n) θ₁ x j)| ^ (2 * m) ∂P_prev
        ≤ ∫ θ₁, (2 * C_σ) ^ (2 * m) *
            (1 + |preAct σ C_W (Fin.init n) θ₁ x j| ^ (2 * m * k_σ)) ∂P_prev :=
          integral_mono (hsig_int j) (((integrable_const (1 : ℝ)).add hint_k).const_mul _)
            fun θ₁ ↦ by
              set u := preAct σ C_W (Fin.init n) θ₁ x j
              have h3 : (max 1 (|u| ^ k_σ)) ^ (2 * m) ≤ 1 + |u| ^ (2 * m * k_σ) := by
                rcases le_total (|u| ^ k_σ) 1 with ha | ha
                · rw [max_eq_left ha, one_pow]; exact le_add_of_nonneg_right (by positivity)
                · rw [max_eq_right ha, ← pow_mul, mul_comm k_σ (2 * m)]; linarith
              calc |σ u| ^ (2 * m) ≤ (C_σ * (2 * max 1 (|u| ^ k_σ))) ^ (2 * m) :=
                    pow_le_pow_left₀ (abs_nonneg _) ((hbound u).trans (mul_le_mul_of_nonneg_left
                      (by linarith [le_max_left 1 (|u| ^ k_σ), le_max_right 1 (|u| ^ k_σ)]) hCσ)) _
                _ = (2 * C_σ) ^ (2 * m) * (max 1 (|u| ^ k_σ)) ^ (2 * m) := by ring
                _ ≤ _ := mul_le_mul_of_nonneg_left h3 (by positivity)
      _ = (2 * C_σ) ^ (2 * m) *
            (1 + ∫ θ₁, |preAct σ C_W (Fin.init n) θ₁ x j| ^ (2 * m * k_σ) ∂P_prev) := by
          rw [integral_const_mul, integral_add (integrable_const (1 : ℝ)) hint_k, integral_const,
            probReal_univ, one_smul]
      _ ≤ (2 * C_σ) ^ (2 * m) * (1 + M_prev) := by gcongr; exact hMprev_bd _ hinit_pos x hxR j
  have heven_bd : ∫ θ : NetParams n, |preAct σ C_W n θ x i| ^ (2 * m) ∂P ≤ M_even := by
    rw [hP_eq]
    calc ∫ q : NetParams (Fin.init n) ×
            LayerParams (n (Fin.last (L + 1)).castSucc) (n (Fin.last (L + 2))),
            |preAct σ C_W n q x i| ^ (2 * m) ∂(P_prev.prod P_layer)
        = ∫ θ₁ : NetParams (Fin.init n), (∫ θ₂ : LayerParams nPrev nOut,
            |1 * θ₂.2 i + Real.sqrt (C_W / (nPrev : ℝ)) *
              ∑ j : Fin nPrev, θ₂.1 i j * σ (preAct σ C_W (Fin.init n) θ₁ x j)| ^ (2 * m)
            ∂P_layer) ∂P_prev := by
          rw [integral_congr_ae (.of_forall hpair_eq), integral_prod _ hint_prod]
      _ ≤ ∫ θ₁, (A + B * ((nPrev : ℝ)⁻¹ * ∑ j : Fin nPrev,
            |σ (preAct σ C_W (Fin.init n) θ₁ x j)| ^ (2 * m))) ∂P_prev :=
          integral_mono hint_prod.integral_prod_left ((integrable_const A).add
            (((integrable_finsetSum Finset.univ fun j _ ↦ hsig_int j).const_mul _).const_mul B))
            fun θ₁ ↦ hlayer_bd nPrev nOut hnPrev_pos
              (fun j ↦ σ (preAct σ C_W (Fin.init n) θ₁ x j)) i
      _ = A + B * ((nPrev : ℝ)⁻¹ * ∑ j : Fin nPrev,
            ∫ θ₁, |σ (preAct σ C_W (Fin.init n) θ₁ x j)| ^ (2 * m) ∂P_prev) := by
          rw [integral_add (integrable_const A) (((integrable_finsetSum Finset.univ
              fun j _ ↦ hsig_int j).const_mul _).const_mul B), integral_const, probReal_univ,
            one_smul, integral_const_mul, integral_const_mul,
            integral_finsetSum _ fun j _ ↦ hsig_int j]
      _ ≤ A + B * ((nPrev : ℝ)⁻¹ * ∑ _j : Fin nPrev, (2 * C_σ) ^ (2 * m) * (1 + M_prev)) := by
          gcongr with j _; exact hsig_bd j
      _ = M_even := by
          simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, M_even]
          field_simp [(Nat.cast_pos.mpr hnPrev_pos).ne']
  exact hr_to_even.trans (by linarith)

private lemma exists_uniform_moment_bound_netMeasure_gen {σ : ℝ → ℝ}
    (hσ : IsPolyBoundedAbsCont σ) {μ₁ μDeep : Measure ℝ} (hμ₁ : IsCenteredUnitVarAllMoments μ₁)
    (hμDeep : IsCenteredUnitVarAllMoments μDeep) {C_W : ℝ} (hCW : 0 ≤ C_W) (C_b : ℝ≥0)
    (R : ℝ) (hR : 0 ≤ R) :
    ∀ (L r : ℕ), ∃ M : ℝ, 0 ≤ M ∧
      ∀ (n : Fin (L + 2) → ℕ), (∀ l : Fin L, 0 < n l.castSucc.succ) →
        ∀ (x : EuclideanSpace ℝ (Fin (n 0))), ‖x‖ ≤ R →
          ∀ (i : Fin (n (Fin.last (L + 1)))),
            ∫ θ : NetParams n, |preAct σ C_W n θ x i| ^ r ∂(netMeasure μ₁ μDeep C_b n) ≤ M
  | 0, r => by
    have hprob₁ := hμ₁.isProbabilityMeasure; have hprobD := hμDeep.isProbabilityMeasure
    set m : ℕ := max r 1; have hm1 : 1 ≤ m := le_max_right r 1
    obtain ⟨B, hB_nn, hlayer_bd⟩ :=
      layerMeasure_abs_bias_add_inner_pow_le hμ₁ hCW C_b 1 zero_le_one hm1
    set A : ℝ := 2 ^ (2 * m) * (1 : ℝ) ^ (2 * m) * ∫ b : ℝ, |b| ^ (2 * m) ∂(gaussianReal 0 C_b)
    set M_even : ℝ := A + B * R ^ (2 * m)
    refine ⟨1 + M_even, by positivity, fun n _ x hxR i ↦ ?_⟩
    have hr_to_even := integral_abs_pow_le_one_add_even
      ((le_max_left r 1).trans (Nat.le_mul_of_pos_left m (by norm_num))) (by omega)
      (memLp_preAct_apply_netMeasure hσ hμ₁ hμDeep C_W C_b n x i r)
      (memLp_preAct_apply_netMeasure hσ hμ₁ hμDeep C_W C_b n x i (2 * m))
    have heven_bd : ∫ θ : NetParams n, |preAct σ C_W n θ x i| ^ (2 * m)
          ∂(netMeasure μ₁ μDeep C_b n) ≤ M_even := by
      rw [netMeasure_zero, show (fun θ : NetParams n ↦ |preAct σ C_W n θ x i| ^ (2 * m)) =
          fun θ : LayerParams (n 0) (n 1) ↦ |1 * θ.2 i + Real.sqrt (C_W / (n 0 : ℝ)) *
            ∑ j : Fin (n 0), θ.1 i j * x j| ^ (2 * m)
        from by ext θ; rw [one_mul, preAct_zero_apply]]
      rcases Nat.eq_zero_or_pos (n 0) with hn0 | hn0
      · change ∫ θ : LayerParams (n 0) (n 1), _ ∂(layerMeasure μ₁ C_b (n 0) (n 1)) ≤ M_even
        rw [show (fun θ : LayerParams (n 0) (n 1) ↦ |1 * θ.2 i + Real.sqrt (C_W / (n 0 : ℝ)) *
            ∑ j : Fin (n 0), θ.1 i j * x j| ^ (2 * m)) = fun θ ↦ |θ.2 i| ^ (2 * m) from by
          ext θ; simp [hn0]]
        have hmp := measurePreserving_layer_bias μ₁ C_b (n 0) (n 1) i
        have hasm : AEStronglyMeasurable (fun b : ℝ ↦ |b| ^ (2 * m))
            (Measure.map (fun θ : LayerParams (n 0) (n 1) ↦ θ.2 i)
              (layerMeasure μ₁ C_b (n 0) (n 1))) := hmp.map_eq ▸
          (continuous_abs.pow (2 * m)).aestronglyMeasurable
        have him := integral_map hmp.aemeasurable hasm; rw [hmp.map_eq] at him
        change ∫ θ : LayerParams (n 0) (n 1), (fun b : ℝ ↦ |b| ^ (2 * m)) (θ.2 i)
            ∂(layerMeasure μ₁ C_b (n 0) (n 1)) ≤ M_even
        rw [← him]; dsimp only [M_even, A]; rw [one_pow, mul_one]
        exact (le_mul_of_one_le_left (integral_nonneg fun _ ↦ pow_nonneg (abs_nonneg _) _)
          (by exact_mod_cast Nat.one_le_pow (2 * m) 2 (by norm_num))).trans
          (le_add_of_nonneg_right (mul_nonneg hB_nn (pow_nonneg hR _)))
      · have hx_avg : (n 0 : ℝ)⁻¹ * ∑ j : Fin (n 0), |x j| ^ (2 * m) ≤ R ^ (2 * m) :=
          calc (n 0 : ℝ)⁻¹ * ∑ j : Fin (n 0), |x j| ^ (2 * m)
              ≤ (n 0 : ℝ)⁻¹ * ∑ _j : Fin (n 0), R ^ (2 * m) :=
                mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun j _ ↦ pow_le_pow_left₀
                  (abs_nonneg _) ((PiLp.norm_apply_le x j).trans hxR) _) (by positivity)
            _ = R ^ (2 * m) := by
                simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
                field_simp [(Nat.cast_pos.mpr hn0).ne']
        exact (hlayer_bd (n 0) (n 1) hn0 (fun j ↦ x j) i).trans (by dsimp only [M_even, A]; gcongr)
    exact hr_to_even.trans (by linarith)
  | L + 1, r => by
    simpa only [hybridNetMeasure_eq_netMeasure] using layer_step_uniform_moment_bound hσ hμ₁ hμDeep
      hμDeep hCW C_b R (exists_uniform_moment_bound_netMeasure_gen hσ hμ₁ hμDeep hCW C_b R hR L) r

/-- Uniform finite-moment bound across all hidden-layer widths `w : Fin L → ℕ`, compact inputs
`x : T`, and output coordinates `i : Fin nOut` under `netMeasure`. -/
theorem exists_uniform_moment_bound_netMeasure {σ : ℝ → ℝ} (hσ : IsPolyBoundedAbsCont σ)
    {μ₁ μDeep : Measure ℝ} (hμ₁ : IsCenteredUnitVarAllMoments μ₁)
    (hμDeep : IsCenteredUnitVarAllMoments μDeep) {C_W : ℝ} (hCW : 0 ≤ C_W) (C_b : ℝ≥0)
    {n₀ nOut L : ℕ} {T : Set (EuclideanSpace ℝ (Fin n₀))} (hT : IsCompact T) (r : ℕ) :
    ∃ M : ℝ, 0 ≤ M ∧ ∀ (w : Fin L → ℕ), (∀ l, 0 < w l) → ∀ (x : T) (i : Fin nOut),
      ∫ θ, |preAct σ C_W (fullWidths n₀ nOut w) θ x.1
          (Fin.cast (fullWidths_last n₀ nOut w).symm i)| ^ r
        ∂(netMeasure μ₁ μDeep C_b (fullWidths n₀ nOut w)) ≤ M := by
  obtain ⟨R₀, hR₀⟩ :=
    Metric.isBounded_iff_subset_closedBall (0 : EuclideanSpace ℝ (Fin n₀)) |>.mp hT.isBounded
  obtain ⟨M, hM_nn, hM_bd⟩ := exists_uniform_moment_bound_netMeasure_gen hσ hμ₁ hμDeep hCW C_b
    (max R₀ 0) (le_max_right R₀ 0) L r
  exact ⟨M, hM_nn, fun w hw x i ↦ hM_bd (fullWidths n₀ nOut w)
    (fun l ↦ by rw [fullWidths_castSucc_succ]; exact hw l) x.1
    ((mem_closedBall_zero_iff.mp (hR₀ x.2)).trans (le_max_left R₀ 0)) _⟩

/-- Uniform finite-moment bound across all hidden-layer widths `w : Fin (d + 1) → ℕ`, compact
inputs `x : T`, and output coordinates `i : Fin nOut` under `hybridNetMeasure`. -/
theorem exists_uniform_moment_bound_hybridNetMeasure {σ : ℝ → ℝ} (hσ : IsPolyBoundedAbsCont σ)
    {μ₁ μDeep μLast : Measure ℝ} (hμ₁ : IsCenteredUnitVarAllMoments μ₁)
    (hμDeep : IsCenteredUnitVarAllMoments μDeep) (hμLast : IsCenteredUnitVarAllMoments μLast)
    {C_W : ℝ} (hCW : 0 ≤ C_W) (C_b : ℝ≥0)
    {n₀ nOut d : ℕ} {T : Set (EuclideanSpace ℝ (Fin n₀))} (hT : IsCompact T) (r : ℕ) :
    ∃ M : ℝ, 0 ≤ M ∧ ∀ (w : Fin (d + 1) → ℕ), (∀ l, 0 < w l) → ∀ (x : T) (i : Fin nOut),
      ∫ θ, |preAct σ C_W (fullWidths n₀ nOut w) θ x.1
          (Fin.cast (fullWidths_last n₀ nOut w).symm i)| ^ r
        ∂(hybridNetMeasure μ₁ μDeep μLast C_b (fullWidths n₀ nOut w)) ≤ M := by
  obtain ⟨R₀, hR₀⟩ :=
    Metric.isBounded_iff_subset_closedBall (0 : EuclideanSpace ℝ (Fin n₀)) |>.mp hT.isBounded
  obtain ⟨M, hM_nn, hM_bd⟩ := layer_step_uniform_moment_bound hσ hμ₁ hμDeep hμLast hCW C_b
    (max R₀ 0) (exists_uniform_moment_bound_netMeasure_gen hσ hμ₁ hμDeep hCW C_b
      (max R₀ 0) (le_max_right R₀ 0) d) r
  exact ⟨M, hM_nn, fun w hw x i ↦ hM_bd (fullWidths n₀ nOut w)
    (fun l ↦ by rw [fullWidths_castSucc_succ]; exact hw l) x.1
    ((mem_closedBall_zero_iff.mp (hR₀ x.2)).trans (le_max_left R₀ 0)) _⟩

private lemma three_term_add_pow_le {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (N : ℕ) :
    (1 + a + b) ^ N ≤ 3 ^ N * (1 + a ^ N + b ^ N) := by
  have h2 : (max 1 (max a b)) ^ N ≤ 1 + a ^ N + b ^ N := by
    rcases le_total 1 (max a b) with h | h
    · rw [max_eq_right h]; rcases le_total a b with hab | hab
      · rw [max_eq_right hab]; linarith [pow_nonneg ha N]
      · rw [max_eq_left hab]; linarith [pow_nonneg hb N]
    · rw [max_eq_left h, one_pow]; linarith [pow_nonneg ha N, pow_nonneg hb N]
  calc (1 + a + b) ^ N ≤ (3 * max 1 (max a b)) ^ N := pow_le_pow_left₀ (by linarith)
        (by linarith [le_max_left 1 (max a b), (le_max_left a b).trans (le_max_right 1 (max a b)),
          (le_max_right a b).trans (le_max_right 1 (max a b))]) N
    _ = 3 ^ N * (max 1 (max a b)) ^ N := mul_pow 3 _ N
    _ ≤ 3 ^ N * (1 + a ^ N + b ^ N) := mul_le_mul_of_nonneg_left h2 (by positivity)

private lemma sigma_diff_pow_integral_le {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {σ : ℝ → ℝ} {C_σ : ℝ} {k_σ p : ℕ} (hp0 : p ≠ 0)
    (hCσ : 0 ≤ C_σ) (hlip : ∀ u v : ℝ, |σ u - σ v| ≤ C_σ * (1 + |u| ^ k_σ + |v| ^ k_σ) * |u - v|)
    {zx zy : Ω → ℝ} (hzx_lp : ∀ q : ℕ, MemLp zx q P) (hzy_lp : ∀ q : ℕ, MemLp zy q P)
    (hsig_int : Integrable (fun ω ↦ |σ (zx ω) - σ (zy ω)| ^ p) P) {M_mom D : ℝ}
    (hzx_mom : ∫ ω, |zx ω| ^ (2 * p * k_σ) ∂P ≤ M_mom)
    (hzy_mom : ∫ ω, |zy ω| ^ (2 * p * k_σ) ∂P ≤ M_mom)
    (hdiff_bd : ∫ ω, |zx ω - zy ω| ^ (2 * p) ∂P ≤ D) :
    ∫ ω, |σ (zx ω) - σ (zy ω)| ^ p ∂P ≤
      (3 * C_σ) ^ p * Real.sqrt (1 + 2 * M_mom) * Real.sqrt D := by
  let Af : Ω → ℝ := fun ω ↦ C_σ ^ p * (1 + |zx ω| ^ k_σ + |zy ω| ^ k_σ) ^ p
  let Bf : Ω → ℝ := fun ω ↦ |zx ω - zy ω| ^ p
  have hAf_nn : ∀ ω, 0 ≤ Af ω := fun _ ↦ by positivity
  have hAf_mem : MemLp Af (ENNReal.ofReal 2) P := by
    have hmeas_A : AEStronglyMeasurable Af P :=
      ((continuous_const.mul ((continuous_const.add ((continuous_abs.pow k_σ).comp continuous_fst)
        |>.add ((continuous_abs.pow k_σ).comp continuous_snd)).pow p)).aestronglyMeasurable
        ).comp_aemeasurable ((hzx_lp 1).aemeasurable.prodMk (hzy_lp 1).aemeasurable)
    have hdom : MemLp (fun ω ↦ (3 * C_σ) ^ p * (1 + |zx ω| ^ (p * k_σ) + |zy ω| ^ (p * k_σ))) 2
        P := (((memLp_const (1 : ℝ)).add (memLp_abs_pow_of_memLp_all hzx_lp (p * k_σ) 2
        (by norm_num))).add (memLp_abs_pow_of_memLp_all hzy_lp (p * k_σ) 2 (by norm_num))).const_mul
        _
    simpa using hdom.mono' hmeas_A (.of_forall fun ω ↦ by
      rw [Real.norm_of_nonneg (hAf_nn ω)]
      have hd := three_term_add_pow_le (pow_nonneg (abs_nonneg (zx ω)) k_σ)
        (pow_nonneg (abs_nonneg (zy ω)) k_σ) p
      rw [← pow_mul, mul_comm k_σ p, ← pow_mul, mul_comm k_σ p] at hd
      calc Af ω ≤ C_σ ^ p * (3 ^ p * (1 + |zx ω| ^ (p * k_σ) + |zy ω| ^ (p * k_σ))) :=
            mul_le_mul_of_nonneg_left hd (pow_nonneg hCσ _)
        _ = _ := by ring)
  have hBf_mem : MemLp Bf (ENNReal.ofReal 2) P := by
    simpa [Bf] using memLp_abs_pow_of_memLp_all (fun q ↦ (hzx_lp q).sub (hzy_lp q)) p 2
      (by norm_num)
  have hint_pow : ∀ z : Ω → ℝ, (∀ q : ℕ, MemLp z q P) →
      Integrable (fun ω ↦ |z ω| ^ (2 * p * k_σ)) P := fun z hz ↦ by
    rcases eq_or_ne k_σ 0 with rfl | hk0
    · simp
    · simpa [Real.norm_eq_abs] using (hz (2 * p * k_σ)).integrable_norm_pow (by positivity)
  have hzx_2pk := hint_pow zx hzx_lp; have hzy_2pk := hint_pow zy hzy_lp
  have hAf_sq_bd : ∫ ω, Af ω ^ (2 : ℝ) ∂P ≤ (3 * C_σ) ^ (2 * p) * (1 + 2 * M_mom) := by
    simp_rw [Real.rpow_two]
    calc ∫ ω, Af ω ^ 2 ∂P
        ≤ ∫ ω, (3 * C_σ) ^ (2 * p) * (1 + |zx ω| ^ (2 * p * k_σ) + |zy ω| ^ (2 * p * k_σ)) ∂P :=
          integral_mono (by simpa using (by simpa using hAf_mem : MemLp Af 2 P).integrable_sq)
            ((((integrable_const (1 : ℝ)).add hzx_2pk).add hzy_2pk).const_mul _) fun ω ↦ by
              have hd := three_term_add_pow_le (pow_nonneg (abs_nonneg (zx ω)) k_σ)
                (pow_nonneg (abs_nonneg (zy ω)) k_σ) (2 * p)
              rw [← pow_mul, mul_comm k_σ (2 * p), ← pow_mul, mul_comm k_σ (2 * p)] at hd
              calc Af ω ^ 2 = C_σ ^ (2 * p) * (1 + |zx ω| ^ k_σ + |zy ω| ^ k_σ) ^ (2 * p) := by
                    dsimp only [Af]; rw [mul_pow, ← pow_mul, ← pow_mul, mul_comm p 2]
                _ ≤ C_σ ^ (2 * p) *
                      (3 ^ (2 * p) * (1 + |zx ω| ^ (2 * p * k_σ) + |zy ω| ^ (2 * p * k_σ))) :=
                    mul_le_mul_of_nonneg_left hd (pow_nonneg hCσ _)
                _ = _ := by ring
      _ = (3 * C_σ) ^ (2 * p) *
            (1 + ∫ ω, |zx ω| ^ (2 * p * k_σ) ∂P + ∫ ω, |zy ω| ^ (2 * p * k_σ) ∂P) := by
          rw [integral_const_mul, integral_add (f := fun ω ↦ 1 + |zx ω| ^ (2 * p * k_σ))
              (g := fun ω ↦ |zy ω| ^ (2 * p * k_σ)) ((integrable_const (1 : ℝ)).add hzx_2pk)
              hzy_2pk, integral_add (f := fun _ ↦ (1 : ℝ)) (g := fun ω ↦ |zx ω| ^ (2 * p * k_σ))
              (integrable_const (1 : ℝ)) hzx_2pk, integral_const, probReal_univ, one_smul]
      _ ≤ (3 * C_σ) ^ (2 * p) * (1 + M_mom + M_mom) := by gcongr
      _ = (3 * C_σ) ^ (2 * p) * (1 + 2 * M_mom) := by ring
  have hAf_rpow : (∫ ω, Af ω ^ (2 : ℝ) ∂P) ^ (1 / 2 : ℝ) ≤
      (3 * C_σ) ^ p * Real.sqrt (1 + 2 * M_mom) := by
    rw [← Real.sqrt_eq_rpow]
    calc Real.sqrt (∫ ω, Af ω ^ 2 ∂P)
        ≤ Real.sqrt ((3 * C_σ) ^ (2 * p) * (1 + 2 * M_mom)) := Real.sqrt_le_sqrt hAf_sq_bd
      _ = Real.sqrt (((3 * C_σ) ^ p) ^ 2 * (1 + 2 * M_mom)) := by rw [← pow_mul, mul_comm p 2]
      _ = _ := by rw [Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq (by positivity)]
  have hBf_rpow : (∫ ω, Bf ω ^ (2 : ℝ) ∂P) ^ (1 / 2 : ℝ) ≤ Real.sqrt D := by
    rw [← Real.sqrt_eq_rpow, show (fun ω ↦ Bf ω ^ (2 : ℝ)) = fun ω ↦ |zx ω - zy ω| ^ (2 * p) from
      by ext ω; rw [Real.rpow_two]; dsimp only [Bf]; rw [← pow_mul, mul_comm p 2]]
    exact Real.sqrt_le_sqrt hdiff_bd
  calc ∫ ω, |σ (zx ω) - σ (zy ω)| ^ p ∂P ≤ ∫ ω, Af ω * Bf ω ∂P :=
        integral_mono hsig_int (((by simpa using hAf_mem : MemLp Af 2 P).integrable_mul
          (by simpa using hBf_mem : MemLp Bf 2 P)).congr (.of_forall fun _ ↦ rfl)) fun ω ↦
          (pow_le_pow_left₀ (abs_nonneg _) (hlip (zx ω) (zy ω)) p).trans_eq
            (by rw [mul_pow, mul_pow])
    _ ≤ (∫ ω, Af ω ^ (2 : ℝ) ∂P) ^ (1 / 2 : ℝ) * (∫ ω, Bf ω ^ (2 : ℝ) ∂P) ^ (1 / 2 : ℝ) :=
        integral_mul_le_Lp_mul_Lq_of_nonneg
          (Real.holderConjugate_iff.mpr ⟨by norm_num, by norm_num⟩ : (2 : ℝ).HolderConjugate 2)
          (.of_forall hAf_nn) (.of_forall fun _ ↦ by positivity) hAf_mem hBf_mem
    _ ≤ ((3 * C_σ) ^ p * Real.sqrt (1 + 2 * M_mom)) * Real.sqrt D :=
        mul_le_mul hAf_rpow hBf_rpow (Real.rpow_nonneg (integral_nonneg fun _ ↦ by positivity) _)
          (by positivity)

private lemma layer_step_uniform_coord_increment_bound {σ : ℝ → ℝ} (hσ : IsPolyBoundedAbsCont σ)
    {μ₁ μDeep μLast : Measure ℝ} (hμ₁ : IsCenteredUnitVarAllMoments μ₁)
    (hμDeep : IsCenteredUnitVarAllMoments μDeep) (hμLast : IsCenteredUnitVarAllMoments μLast)
    {C_W : ℝ} (hCW : 0 ≤ C_W) (C_b : ℝ≥0) {L : ℕ} (R : ℝ) (hR : 0 ≤ R)
    (ih : ∀ p : ℕ, Even p → 2 ≤ p → ∃ C : ℝ, 0 ≤ C ∧
      ∀ (n : Fin (L + 2) → ℕ), (∀ l : Fin L, 0 < n l.castSucc.succ) →
        ∀ (x y : EuclideanSpace ℝ (Fin (n 0))), ‖x‖ ≤ R → ‖y‖ ≤ R →
          ∀ (j : Fin (n (Fin.last (L + 1)))),
            ∫ θ₁ : NetParams n, |preAct σ C_W n θ₁ x j - preAct σ C_W n θ₁ y j| ^ p
              ∂(netMeasure μ₁ μDeep C_b n) ≤ C * ‖x - y‖ ^ p) :
    ∀ p : ℕ, Even p → 2 ≤ p → ∃ C : ℝ, 0 ≤ C ∧
      ∀ (n : Fin (L + 3) → ℕ), (∀ l : Fin (L + 1), 0 < n l.castSucc.succ) →
        ∀ (x y : EuclideanSpace ℝ (Fin (n 0))), ‖x‖ ≤ R → ‖y‖ ≤ R →
          ∀ (i : Fin (n (Fin.last (L + 2)))),
            ∫ θ : NetParams n, |preAct σ C_W n θ x i - preAct σ C_W n θ y i| ^ p
              ∂(hybridNetMeasure μ₁ μDeep μLast C_b n) ≤ C * ‖x - y‖ ^ p := by
  have hprob₁ := hμ₁.isProbabilityMeasure; have hprobD := hμDeep.isProbabilityMeasure
  have hprobL := hμLast.isProbabilityMeasure
  obtain ⟨C_σ, k_σ, hCσ, hlip⟩ := hσ.exists_nat_lipschitz_poly_bound
  intro p hp_even hp2; set m : ℕ := p / 2
  have hm_eq : 2 * m = p := by obtain ⟨k, hk⟩ := hp_even; omega
  obtain ⟨B, _, hlayer_bd⟩ := layerMeasure_abs_inner_pow_le hμLast hCW C_b (by omega : 1 ≤ m)
  obtain ⟨M_mom, _, hMmom_bd⟩ :=
    exists_uniform_moment_bound_netMeasure_gen hσ hμ₁ hμDeep hCW C_b R hR L (2 * p * k_σ)
  obtain ⟨C_prev, hCprev_nn, hCprev_bd⟩ := ih (2 * p) (even_two_mul p) (by omega)
  set C_sig : ℝ := (3 * C_σ) ^ p * Real.sqrt (1 + 2 * M_mom) * Real.sqrt C_prev
  refine ⟨B * C_sig, by positivity, fun n hn_pos x y hxR hyR i ↦ ?_⟩
  let nPrev := n (Fin.last (L + 1)).castSucc; let nOut := n (Fin.last (L + 2))
  have hnPrev_pos : 0 < nPrev := fin_last_castSucc_pos hn_pos
  have hinit_pos : ∀ l : Fin L, 0 < (Fin.init n) l.castSucc.succ :=
    fin_init_castSucc_succ_pos hn_pos
  let P_prev := netMeasure μ₁ μDeep C_b (Fin.init n)
  let P_layer := layerMeasure μLast C_b (n (Fin.last (L + 1)).castSucc) (n (Fin.last (L + 2)))
  let P := hybridNetMeasure μ₁ μDeep μLast C_b n
  have hP_eq : P = P_prev.prod P_layer := hybridNetMeasure_def μ₁ μDeep μLast C_b n
  have hint_lhs : Integrable
      (fun θ : NetParams n ↦ |preAct σ C_W n θ x i - preAct σ C_W n θ y i| ^ p) P := by
    simpa [Real.norm_eq_abs] using
      ((memLp_preAct_apply_hybridNetMeasure hσ hμ₁ hμDeep hμLast C_W C_b n x i p).sub
        (memLp_preAct_apply_hybridNetMeasure hσ hμ₁ hμDeep hμLast C_W C_b n y i
          p)).integrable_norm_pow (by omega)
  have hdiff_eq : ∀ q : NetParams (Fin.init n) ×
      LayerParams (n (Fin.last (L + 1)).castSucc) (n (Fin.last (L + 2))),
      |preAct σ C_W n q x i - preAct σ C_W n q y i| ^ p =
        |Real.sqrt (C_W / (nPrev : ℝ)) * ∑ j : Fin nPrev, q.2.1 i j *
          (σ (preAct σ C_W (Fin.init n) q.1 x j) - σ (preAct σ C_W (Fin.init n) q.1 y j))| ^
          (2 * m) := fun q ↦ by
    have hsub : preAct σ C_W n q x i - preAct σ C_W n q y i =
        Real.sqrt (C_W / (nPrev : ℝ)) * ∑ j : Fin nPrev, q.2.1 i j *
          (σ (preAct σ C_W (Fin.init n) q.1 x j) - σ (preAct σ C_W (Fin.init n) q.1 y j)) := by
      have hx := preAct_succ_apply σ C_W n q x i; have hy := preAct_succ_apply σ C_W n q y i
      change (preAct σ C_W n q x).ofLp i - (preAct σ C_W n q y).ofLp i = _
      rw [hx, hy]; simp only [mul_sub, Finset.sum_sub_distrib]; ring
    rw [hm_eq, hsub]
  have hint_prod : Integrable (fun q : NetParams (Fin.init n) ×
      LayerParams (n (Fin.last (L + 1)).castSucc) (n (Fin.last (L + 2))) ↦
      |Real.sqrt (C_W / (nPrev : ℝ)) * ∑ j : Fin nPrev, q.2.1 i j *
        (σ (preAct σ C_W (Fin.init n) q.1 x j) - σ (preAct σ C_W (Fin.init n) q.1 y j))| ^
        (2 * m)) (P_prev.prod P_layer) := (hP_eq ▸ hint_lhs).congr (.of_forall hdiff_eq)
  have hsig_diff_int : ∀ j : Fin nPrev, Integrable (fun θ₁ : NetParams (Fin.init n) ↦
      |σ (preAct σ C_W (Fin.init n) θ₁ x j) -
        σ (preAct σ C_W (Fin.init n) θ₁ y j)| ^ p) P_prev := fun j ↦ by
    simpa [Real.norm_eq_abs] using ((memLp_poly_comp_of_memLp_all_nat hσ
      (memLp_preAct_apply_netMeasure hσ hμ₁ hμDeep C_W C_b (Fin.init n) x j) p).sub
      (memLp_poly_comp_of_memLp_all_nat hσ
        (memLp_preAct_apply_netMeasure hσ hμ₁ hμDeep C_W C_b (Fin.init n) y j)
        p)).integrable_norm_pow (by omega)
  have hsig_diff_bd : ∀ j : Fin nPrev, ∫ θ₁ : NetParams (Fin.init n),
      |σ (preAct σ C_W (Fin.init n) θ₁ x j) - σ (preAct σ C_W (Fin.init n) θ₁ y j)| ^ p ∂P_prev ≤
      C_sig * ‖x - y‖ ^ p := fun j ↦ by
    have hdb : ∫ θ₁ : NetParams (Fin.init n),
        |preAct σ C_W (Fin.init n) θ₁ x j - preAct σ C_W (Fin.init n) θ₁ y j| ^ (2 * p)
        ∂P_prev ≤ C_prev * ‖x - y‖ ^ (2 * p) := hCprev_bd (Fin.init n) hinit_pos x y hxR hyR j
    have hbd := sigma_diff_pow_integral_le (by omega) hCσ hlip
      (memLp_preAct_apply_netMeasure hσ hμ₁ hμDeep C_W C_b (Fin.init n) x j)
      (memLp_preAct_apply_netMeasure hσ hμ₁ hμDeep C_W C_b (Fin.init n) y j) (hsig_diff_int j)
      (hMmom_bd (Fin.init n) hinit_pos x hxR j) (hMmom_bd (Fin.init n) hinit_pos y hyR j) hdb
    refine hbd.trans_eq ?_
    have hsq1 : Real.sqrt (‖x - y‖ ^ (2 * p)) = ‖x - y‖ ^ p := by
      rw [mul_comm 2 p, pow_mul, Real.sqrt_sq (pow_nonneg (norm_nonneg _) _)]
    rw [Real.sqrt_mul hCprev_nn, hsq1]; dsimp only [C_sig]; ring
  change ∫ θ : NetParams n, |preAct σ C_W n θ x i - preAct σ C_W n θ y i| ^ p ∂P ≤ _
  rw [hP_eq]
  calc ∫ q : NetParams (Fin.init n) ×
          LayerParams (n (Fin.last (L + 1)).castSucc) (n (Fin.last (L + 2))),
          |preAct σ C_W n q x i - preAct σ C_W n q y i| ^ p ∂(P_prev.prod P_layer)
      = ∫ θ₁ : NetParams (Fin.init n), (∫ θ₂ : LayerParams nPrev nOut,
          |Real.sqrt (C_W / (nPrev : ℝ)) * ∑ j : Fin nPrev, θ₂.1 i j *
            (σ (preAct σ C_W (Fin.init n) θ₁ x j) - σ (preAct σ C_W (Fin.init n) θ₁ y j))| ^
            (2 * m) ∂P_layer) ∂P_prev := by
        rw [integral_congr_ae (.of_forall hdiff_eq), integral_prod _ hint_prod]
    _ ≤ ∫ θ₁, B * ((nPrev : ℝ)⁻¹ * ∑ j : Fin nPrev,
          |σ (preAct σ C_W (Fin.init n) θ₁ x j) -
            σ (preAct σ C_W (Fin.init n) θ₁ y j)| ^ p) ∂P_prev :=
        integral_mono hint_prod.integral_prod_left (((integrable_finsetSum Finset.univ
          fun j _ ↦ hsig_diff_int j).const_mul _).const_mul B) fun θ₁ ↦ by
          simpa only [hm_eq] using hlayer_bd nPrev nOut hnPrev_pos
            (fun j ↦ σ (preAct σ C_W (Fin.init n) θ₁ x j) -
              σ (preAct σ C_W (Fin.init n) θ₁ y j)) i
    _ = B * ((nPrev : ℝ)⁻¹ * ∑ j : Fin nPrev, ∫ θ₁,
          |σ (preAct σ C_W (Fin.init n) θ₁ x j) -
            σ (preAct σ C_W (Fin.init n) θ₁ y j)| ^ p ∂P_prev) := by
        rw [integral_const_mul, integral_const_mul, integral_finsetSum _ fun j _ ↦ hsig_diff_int j]
    _ ≤ B * ((nPrev : ℝ)⁻¹ * ∑ _j : Fin nPrev, C_sig * ‖x - y‖ ^ p) := by
        gcongr with j _; exact hsig_diff_bd j
    _ = B * C_sig * ‖x - y‖ ^ p := by
        simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
        field_simp [(Nat.cast_pos.mpr hnPrev_pos).ne']

private lemma exists_uniform_coord_increment_bound_netMeasure_gen {σ : ℝ → ℝ}
    (hσ : IsPolyBoundedAbsCont σ) {μ₁ μDeep : Measure ℝ} (hμ₁ : IsCenteredUnitVarAllMoments μ₁)
    (hμDeep : IsCenteredUnitVarAllMoments μDeep) {C_W : ℝ} (hCW : 0 ≤ C_W) (C_b : ℝ≥0)
    (R : ℝ) (hR : 0 ≤ R) :
    ∀ (L p : ℕ), Even p → 2 ≤ p → ∃ C : ℝ, 0 ≤ C ∧
      ∀ (n : Fin (L + 2) → ℕ), (∀ l : Fin L, 0 < n l.castSucc.succ) →
        ∀ (x y : EuclideanSpace ℝ (Fin (n 0))), ‖x‖ ≤ R → ‖y‖ ≤ R →
          ∀ (i : Fin (n (Fin.last (L + 1)))),
            ∫ θ : NetParams n, |preAct σ C_W n θ x i - preAct σ C_W n θ y i| ^ p
              ∂(netMeasure μ₁ μDeep C_b n) ≤ C * ‖x - y‖ ^ p
  | 0, p, hp_even, hp2 => by
    have hprob₁ := hμ₁.isProbabilityMeasure; set m : ℕ := p / 2
    have hm_eq : 2 * m = p := by obtain ⟨k, hk⟩ := hp_even; omega
    obtain ⟨B, hB_nn, hlayer_bd⟩ := layerMeasure_abs_inner_pow_le hμ₁ hCW C_b (by omega : 1 ≤ m)
    refine ⟨B, hB_nn, fun n _ x y _ _ i ↦ ?_⟩; rw [netMeasure_zero]
    have hdiff : ∀ θ : NetParams n, preAct σ C_W n θ x i - preAct σ C_W n θ y i =
        Real.sqrt (C_W / (n 0 : ℝ)) * ∑ j : Fin (n 0), θ.1 i j * (x j - y j) := fun θ ↦ by
      rw [preAct_zero_apply, preAct_zero_apply]; simp only [mul_sub, Finset.sum_sub_distrib]; ring
    rw [show (fun θ : NetParams n ↦ |preAct σ C_W n θ x i - preAct σ C_W n θ y i| ^ p) =
        fun θ : LayerParams (n 0) (n 1) ↦ |Real.sqrt (C_W / (n 0 : ℝ)) *
          ∑ j : Fin (n 0), θ.1 i j * (x j - y j)| ^ (2 * m) from by ext θ; rw [hm_eq, hdiff θ]]
    rcases Nat.eq_zero_or_pos (n 0) with hn0 | hn0
    · rw [show (fun θ : LayerParams (n 0) (n 1) ↦
          |Real.sqrt (C_W / (n 0 : ℝ)) * ∑ j : Fin (n 0), θ.1 i j * (x j - y j)| ^ (2 * m)) = 0
        from by ext θ; simp [hn0, zero_pow (by omega : 2 * m ≠ 0)]]
      change ∫ θ : LayerParams (n 0) (n 1), (0 : ℝ) ∂(layerMeasure μ₁ C_b (n 0) (n 1)) ≤ _
      rw [integral_zero]; exact mul_nonneg hB_nn (pow_nonneg (norm_nonneg _) _)
    · refine (hlayer_bd (n 0) (n 1) hn0 (fun j ↦ x j - y j) i).trans
        (mul_le_mul_of_nonneg_left ?_ hB_nn); rw [← hm_eq]
      calc (n 0 : ℝ)⁻¹ * ∑ j : Fin (n 0), |x j - y j| ^ (2 * m)
          ≤ (n 0 : ℝ)⁻¹ * ∑ _j : Fin (n 0), ‖x - y‖ ^ (2 * m) :=
            mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun j _ ↦ pow_le_pow_left₀
              (abs_nonneg _) (by simpa [PiLp.sub_apply] using PiLp.norm_apply_le (x - y) j)
              (2 * m)) (by positivity)
        _ = ‖x - y‖ ^ (2 * m) := by
            simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
            field_simp [(Nat.cast_pos.mpr hn0).ne']
  | L + 1, p, hp_even, hp2 => by
    simpa only [hybridNetMeasure_eq_netMeasure] using layer_step_uniform_coord_increment_bound hσ
      hμ₁ hμDeep hμDeep hCW C_b R hR
      (exists_uniform_coord_increment_bound_netMeasure_gen hσ hμ₁ hμDeep hCW C_b R hR L)
      p hp_even hp2

private lemma lintegral_enorm_euclidean_rpow_le {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {nOutAct nOut p : ℕ} (hn_eq : nOutAct = nOut)
    (hp_even : Even p) (hp2 : 2 ≤ p) (V : Ω → EuclideanSpace ℝ (Fin nOutAct))
    (hV_int : ∀ i : Fin nOutAct, Integrable (fun θ ↦ |V θ i| ^ p) P)
    {B_coord : ℝ} (hV_bd : ∀ i : Fin nOutAct, ∫ θ, |V θ i| ^ p ∂P ≤ B_coord) :
    ∫⁻ θ, ‖V θ‖ₑ ^ (p : ℝ) ∂P ≤ ENNReal.ofReal ((nOut : ℝ) ^ (p / 2) * B_coord) := by
  set m : ℕ := p / 2; have hm_eq : 2 * m = p := by obtain ⟨k, hk⟩ := hp_even; omega
  have hm1 : 1 ≤ m := by omega
  have hm_pow : (nOut : ℝ) ^ (m - 1) * (nOut : ℝ) = (nOut : ℝ) ^ m := by
    have hsub : m - 1 + 1 = m := Nat.sub_add_cancel hm1; conv_rhs => rw [← hsub, pow_succ]
  calc ∫⁻ θ, ‖V θ‖ₑ ^ (p : ℝ) ∂P
      ≤ ∫⁻ θ, ENNReal.ofReal ((nOutAct : ℝ) ^ (m - 1) * ∑ i : Fin nOutAct, |V θ i| ^ p) ∂P :=
        lintegral_mono fun θ ↦ by
          rw [← ofReal_norm, ENNReal.ofReal_rpow_of_nonneg (norm_nonneg _) (Nat.cast_nonneg p),
            Real.rpow_natCast]
          exact ENNReal.ofReal_le_ofReal
            (by simpa only [hm_eq] using enorm_rpow_euclidean_le_sum hm1 (V θ))
    _ = ENNReal.ofReal ((nOutAct : ℝ) ^ (m - 1) * ∑ i : Fin nOutAct, ∫ θ, |V θ i| ^ p ∂P) := by
        rw [← ofReal_integral_eq_lintegral_ofReal
            ((integrable_finsetSum Finset.univ fun i _ ↦ hV_int i).const_mul _)
            (.of_forall fun _ ↦ by positivity),
          integral_const_mul, integral_finsetSum _ fun i _ ↦ hV_int i]
    _ ≤ ENNReal.ofReal ((nOut : ℝ) ^ m * B_coord) := ENNReal.ofReal_le_ofReal (by
        calc (nOutAct : ℝ) ^ (m - 1) * ∑ i : Fin nOutAct, ∫ θ, |V θ i| ^ p ∂P
            ≤ (nOutAct : ℝ) ^ (m - 1) * ∑ _i : Fin nOutAct, B_coord :=
              mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun i _ ↦ hV_bd i) (by positivity)
          _ = (nOut : ℝ) ^ m * B_coord := by
              simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, hn_eq]
              rw [← mul_assoc, hm_pow])

private lemma kolmogorov_bounds_of_coord_bounds {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {n₀ nOutAct nOut p : ℕ}
    (hn_eq : nOutAct = nOut) (hp_even : Even p) (hp2 : 2 ≤ p)
    {T : Set (EuclideanSpace ℝ (Fin n₀))}
    (Z : Ω → EuclideanSpace ℝ (Fin n₀) → EuclideanSpace ℝ (Fin nOutAct))
    (hmem : ∀ x : T, ∀ i : Fin nOutAct, MemLp (fun θ ↦ Z θ x.1 i) p P)
    {C_inc C_mom : ℝ} (hinc : ∀ x y : T, ∀ i : Fin nOutAct,
      ∫ θ, |Z θ x.1 i - Z θ y.1 i| ^ p ∂P ≤ C_inc * ‖x.1 - y.1‖ ^ p)
    (hmom : ∀ x : T, ∀ i : Fin nOutAct, ∫ θ, |Z θ x.1 i| ^ p ∂P ≤ C_mom)
    (M : ℝ≥0) (hM_inc : (nOut : ℝ) ^ (p / 2) * C_inc ≤ (M : ℝ))
    (hM_mom : (nOut : ℝ) ^ (p / 2) * C_mom ≤ (M : ℝ)) :
    (∀ x y : T, ∫⁻ θ, edist (Z θ x.1) (Z θ y.1) ^ (p : ℝ) ∂P ≤ (M : ℝ≥0∞) * edist x y ^ (p : ℝ)) ∧
    (∀ x : T, ∫⁻ θ, ‖Z θ x.1‖ₑ ^ (p : ℝ) ∂P ≤ (M : ℝ≥0∞)) := by
  refine ⟨fun x y ↦ ?_, fun x ↦ ?_⟩
  · have hle := lintegral_enorm_euclidean_rpow_le hn_eq hp_even hp2 (fun θ ↦ Z θ x.1 - Z θ y.1)
      (fun i ↦ by simpa only [PiLp.sub_apply, Pi.sub_apply, Real.norm_eq_abs] using
        ((hmem x i).sub (hmem y i)).integrable_norm_pow (by omega))
      (fun i ↦ by simpa only [PiLp.sub_apply] using hinc x y i)
    simp_rw [eDist_eq_eNorm_sub]
    have hr_le : (nOut : ℝ) ^ (p / 2) * (C_inc * ‖x.1 - y.1‖ ^ p) ≤ (M : ℝ) * dist x y ^ p := by
      rw [show ‖x.1 - y.1‖ = dist x y from (dist_eq_norm x.1 y.1).symm, ← mul_assoc]
      exact mul_le_mul_of_nonneg_right hM_inc (pow_nonneg dist_nonneg p)
    refine hle.trans ((ENNReal.ofReal_le_ofReal hr_le).trans_eq ?_)
    rw [ENNReal.ofReal_mul (NNReal.coe_nonneg M), ENNReal.ofReal_coe_nnreal, edist_dist,
      ENNReal.ofReal_rpow_of_nonneg dist_nonneg (Nat.cast_nonneg p), Real.rpow_natCast]
  · exact (lintegral_enorm_euclidean_rpow_le hn_eq hp_even hp2 (fun θ ↦ Z θ x.1)
      (fun i ↦ by simpa only [Real.norm_eq_abs] using (hmem x i).integrable_norm_pow (by omega))
      (hmom x)).trans ((ENNReal.ofReal_le_ofReal hM_mom).trans_eq ENNReal.ofReal_coe_nnreal)

/-- Uniform Kolmogorov increment bound and pointwise `L^p` norm bound for `preAct` across all
hidden-layer widths `w : Fin L → ℕ` under `netMeasure`. -/
theorem exists_uniform_kolmogorov_increment_bound_netMeasure {σ : ℝ → ℝ}
    (hσ : IsPolyBoundedAbsCont σ) {μ₁ μDeep : Measure ℝ} (hμ₁ : IsCenteredUnitVarAllMoments μ₁)
    (hμDeep : IsCenteredUnitVarAllMoments μDeep) {C_W : ℝ} (hCW : 0 ≤ C_W) (C_b : ℝ≥0)
    {n₀ nOut L : ℕ} {T : Set (EuclideanSpace ℝ (Fin n₀))} (hT : IsCompact T)
    {p : ℕ} (hp_even : Even p) (hp2 : 2 ≤ p) :
    ∃ M : ℝ≥0,
      (∀ (w : Fin L → ℕ), (∀ l, 0 < w l) → ∀ x y : T,
        ∫⁻ θ, edist (preAct σ C_W (fullWidths n₀ nOut w) θ x.1)
            (preAct σ C_W (fullWidths n₀ nOut w) θ y.1) ^ (p : ℝ)
          ∂(netMeasure μ₁ μDeep C_b (fullWidths n₀ nOut w)) ≤
          (M : ℝ≥0∞) * edist x y ^ (p : ℝ)) ∧
      (∀ (w : Fin L → ℕ), (∀ l, 0 < w l) → ∀ x : T,
        ∫⁻ θ, ‖preAct σ C_W (fullWidths n₀ nOut w) θ x.1‖ₑ ^ (p : ℝ)
          ∂(netMeasure μ₁ μDeep C_b (fullWidths n₀ nOut w)) ≤ (M : ℝ≥0∞)) := by
  obtain ⟨R₀, hR₀⟩ := Metric.isBounded_iff_subset_closedBall (0 : EuclideanSpace ℝ (Fin n₀)) |>.mp
    hT.isBounded
  obtain ⟨C_inc, _, hCinc_bd⟩ := exists_uniform_coord_increment_bound_netMeasure_gen
    hσ hμ₁ hμDeep hCW C_b (max R₀ 0) (le_max_right R₀ 0) L p hp_even hp2
  obtain ⟨C_mom, _, hCmom_bd⟩ := exists_uniform_moment_bound_netMeasure hσ hμ₁ hμDeep hCW C_b
    (nOut := nOut) (L := L) hT p
  set M := Real.toNNReal (max ((nOut : ℝ) ^ (p / 2) * C_inc) ((nOut : ℝ) ^ (p / 2) * C_mom))
  have hM_eq : (M : ℝ) = max ((nOut : ℝ) ^ (p / 2) * C_inc) ((nOut : ℝ) ^ (p / 2) * C_mom) :=
    Real.coe_toNNReal _ (by positivity)
  let hcall (w : Fin L → ℕ) (hw : ∀ l, 0 < w l) := kolmogorov_bounds_of_coord_bounds
    (fullWidths_last n₀ nOut w) hp_even hp2 (fun θ z ↦ preAct σ C_W (fullWidths n₀ nOut w) θ z)
    (fun x i ↦ memLp_preAct_apply_netMeasure hσ hμ₁ hμDeep C_W C_b _ x.1 i p)
    (fun x y i ↦ hCinc_bd _ (fun l ↦ by rw [fullWidths_castSucc_succ]; exact hw l) x.1 y.1
      ((mem_closedBall_zero_iff.mp (hR₀ x.2)).trans (le_max_left R₀ 0))
      ((mem_closedBall_zero_iff.mp (hR₀ y.2)).trans (le_max_left R₀ 0)) i)
    (fun x i ↦ (hCmom_bd w hw x (Fin.cast (fullWidths_last n₀ nOut w) i)).trans_eq' (by congr 2))
    M (hM_eq ▸ le_max_left _ _) (hM_eq ▸ le_max_right _ _)
  exact ⟨M, fun w hw ↦ (hcall w hw).1, fun w hw ↦ (hcall w hw).2⟩

/-- Uniform Kolmogorov increment bound and pointwise `L^p` norm bound for `preAct` across all
hidden-layer widths `w : Fin (d + 1) → ℕ` under `hybridNetMeasure`. -/
theorem exists_uniform_kolmogorov_increment_bound_hybridNetMeasure {σ : ℝ → ℝ}
    (hσ : IsPolyBoundedAbsCont σ) {μ₁ μDeep μLast : Measure ℝ}
    (hμ₁ : IsCenteredUnitVarAllMoments μ₁) (hμDeep : IsCenteredUnitVarAllMoments μDeep)
    (hμLast : IsCenteredUnitVarAllMoments μLast) {C_W : ℝ} (hCW : 0 ≤ C_W) (C_b : ℝ≥0)
    {n₀ nOut d : ℕ} {T : Set (EuclideanSpace ℝ (Fin n₀))} (hT : IsCompact T)
    {p : ℕ} (hp_even : Even p) (hp2 : 2 ≤ p) :
    ∃ M : ℝ≥0,
      (∀ (w : Fin (d + 1) → ℕ), (∀ l, 0 < w l) → ∀ x y : T,
        ∫⁻ θ, edist (preAct σ C_W (fullWidths n₀ nOut w) θ x.1)
            (preAct σ C_W (fullWidths n₀ nOut w) θ y.1) ^ (p : ℝ)
          ∂(hybridNetMeasure μ₁ μDeep μLast C_b (fullWidths n₀ nOut w)) ≤
          (M : ℝ≥0∞) * edist x y ^ (p : ℝ)) ∧
      (∀ (w : Fin (d + 1) → ℕ), (∀ l, 0 < w l) → ∀ x : T,
        ∫⁻ θ, ‖preAct σ C_W (fullWidths n₀ nOut w) θ x.1‖ₑ ^ (p : ℝ)
          ∂(hybridNetMeasure μ₁ μDeep μLast C_b (fullWidths n₀ nOut w)) ≤ (M : ℝ≥0∞)) := by
  obtain ⟨R₀, hR₀⟩ := Metric.isBounded_iff_subset_closedBall (0 : EuclideanSpace ℝ (Fin n₀)) |>.mp
    hT.isBounded
  obtain ⟨C_inc, _, hCinc_bd⟩ := layer_step_uniform_coord_increment_bound hσ hμ₁ hμDeep hμLast
    hCW C_b (max R₀ 0) (le_max_right R₀ 0)
    (exists_uniform_coord_increment_bound_netMeasure_gen hσ hμ₁ hμDeep hCW C_b (max R₀ 0)
      (le_max_right R₀ 0) d) p hp_even hp2
  obtain ⟨C_mom, _, hCmom_bd⟩ := exists_uniform_moment_bound_hybridNetMeasure hσ hμ₁ hμDeep
    hμLast hCW C_b (nOut := nOut) (d := d) hT p
  set M := Real.toNNReal (max ((nOut : ℝ) ^ (p / 2) * C_inc) ((nOut : ℝ) ^ (p / 2) * C_mom))
  have hM_eq : (M : ℝ) = max ((nOut : ℝ) ^ (p / 2) * C_inc) ((nOut : ℝ) ^ (p / 2) * C_mom) :=
    Real.coe_toNNReal _ (by positivity)
  let hcall (w : Fin (d + 1) → ℕ) (hw : ∀ l, 0 < w l) := kolmogorov_bounds_of_coord_bounds
    (fullWidths_last n₀ nOut w) hp_even hp2 (fun θ z ↦ preAct σ C_W (fullWidths n₀ nOut w) θ z)
    (fun x i ↦ memLp_preAct_apply_hybridNetMeasure hσ hμ₁ hμDeep hμLast C_W C_b _ x.1 i p)
    (fun x y i ↦ hCinc_bd _ (fun l ↦ by rw [fullWidths_castSucc_succ]; exact hw l) x.1 y.1
      ((mem_closedBall_zero_iff.mp (hR₀ x.2)).trans (le_max_left R₀ 0))
      ((mem_closedBall_zero_iff.mp (hR₀ y.2)).trans (le_max_left R₀ 0)) i)
    (fun x i ↦ (hCmom_bd w hw x (Fin.cast (fullWidths_last n₀ nOut w) i)).trans_eq' (by congr 2))
    M (hM_eq ▸ le_max_left _ _) (hM_eq ▸ le_max_right _ _)
  exact ⟨M, fun w hw ↦ (hcall w hw).1, fun w hw ↦ (hcall w hw).2⟩

end Papers.arxiv_2107_01562
