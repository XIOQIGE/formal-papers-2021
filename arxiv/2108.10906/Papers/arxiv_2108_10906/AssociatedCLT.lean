module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Akim Adekpedjou, Aladji Babacar Niang,
   Chérif Mamadou Moctar Traoré, Gane samb Lo, "Central limit theorems for associated possibly
   moving partial sums and application to the non-stationary invariance principle",
   arXiv:2108.10906 (v1), https://arxiv.org/abs/2108.10906. Original paper copyright (c) 2021
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.Probability.Independence.NewmanInequality
public import Papers.arxiv_2108_10906.Defs

import PaperLib.Probability.CentralLimitTheorem.FellerNecessity
import Mathlib.MeasureTheory.Measure.LevyConvergence
import Mathlib.Probability.Independence.CharacteristicFunction

/-!
# Central Limit Theorems for Positively Associated Moving Partial Sums (Regrouped)

This module formalizes the characteristic-function block approximation and regrouped-block central
limit theorems for positively associated 1-indexed sequences `(X k)_{k ≥ 1}` on a probability space
`(Ω, P)`, proved under standard Lean axioms (see
`Papers/arxiv_2108_10906/AssociatedUnregroupedCLT.lean` for full-data comparison bounds and
unregrouped moving central limit theorems):

1. **Newman–Wright characteristic-function inequality**: multivariate characteristic-function
   comparison on `EuclideanSpace ℝ (Fin n)` and expectation form on `Fin n → ℝ`, specialized to
   1-indexed positively associated sequences.
2. **Moving block characteristic-function approximation**: asymptotic equivalence between the
   characteristic function of a normalized shifted or moving partial sum and the product of
   marginal characteristic functions of scaled blocks, proved both for general windows `(q, Δ)` and
   for row length `Δ = id`.
3. **Regrouped Lyapunov and Feller–Lévy–Lindeberg central limit theorems**: canonical product
   independent-block row spaces `(Fin (m n) → ℝ, Measure.pi ...)` yielding Gaussian convergence
   under `CondHc` and the full two-sided equivalence with `IsRegroupedLindeberg` (both on general
   windows `(q, Δ)` and on `n`-windows).

## Main declarations

* `Papers.arxiv_2108_10906.norm_charFun_sub_prod_le_half_sum_cov`,
  `Papers.arxiv_2108_10906.norm_integral_cexp_sum_sub_prod_le_half_sum_cov`,
  `Papers.arxiv_2108_10906.norm_charFun_sub_prod_le_half_sum_cov_of_isAssociatedSeq`.
* `Papers.arxiv_2108_10906.tendsto_norm_charFun_shiftedSum_sub_prod_scaledBlock`,
  `Papers.arxiv_2108_10906.tendsto_norm_charFun_movingSum_sub_prod_scaledBlock`.
* `Papers.arxiv_2108_10906.tendstoInDistribution_shiftedSum_of_assoc_lyapunov`,
  `Papers.arxiv_2108_10906.tendstoInDistribution_movingSum_of_assoc_lyapunov`,
  `Papers.arxiv_2108_10906.tendstoInDistribution_shiftedSum_and_maxRegroupedStdRatio_iff`,
  `Papers.arxiv_2108_10906.tendstoInDistribution_movingSum_and_maxRegroupedStdRatio_iff`.

## Source correspondence

* `main.tex` (`arXiv:2108.10906v1`):
  * ``, ``, ``:
    `norm_charFun_sub_prod_le_half_sum_cov`, `norm_integral_cexp_sum_sub_prod_le_half_sum_cov`,
    `norm_charFun_sub_prod_le_half_sum_cov_of_isAssociatedSeq`.
  * ``, ``, ``,
    ``, ``, ``:
    `tendsto_norm_charFun_shiftedSum_sub_prod_scaledBlock`,
    `tendsto_norm_charFun_movingSum_sub_prod_scaledBlock`.
  * ``, ``, ``:
    `tendstoInDistribution_shiftedSum_of_assoc_lyapunov`,
    `tendstoInDistribution_movingSum_of_assoc_lyapunov`,
    `tendstoInDistribution_shiftedSum_and_maxRegroupedStdRatio_iff`,
    `tendstoInDistribution_movingSum_and_maxRegroupedStdRatio_iff`.

## Formalization Notes

None in this module; see `Papers/arxiv_2108_10906/AssociatedUnregroupedCLT.lean` and
`Papers/arxiv_2108_10906/Counterexamples.lean` for the Theorem 6(2) necessity counterexample.
-/

public section

noncomputable section

open Filter MeasureTheory ProbabilityTheory Set
open scoped ENNReal NNReal Topology

namespace Papers.arxiv_2108_10906

/-! ### 1. Newman–Wright characteristic-function inequality -/

section NewmanWright

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]

/-- **Newman–Wright multivariate characteristic-function inequality** (`EuclideanSpace` form):
for a positively associated `L²(P)` tuple `X : Fin n → Ω → ℝ` and any frequency vector
`t : EuclideanSpace ℝ (Fin n)`, the joint characteristic function defect is bounded by half the
off-diagonal weighted covariance sum. -/
theorem norm_charFun_sub_prod_le_half_sum_cov {n : ℕ} {X : Fin n → Ω → ℝ}
    (hX : ProbabilityTheory.IsPosAssociated X P) (hL2 : ∀ j, MemLp (X j) 2 P)
    (t : EuclideanSpace ℝ (Fin n)) :
    ‖MeasureTheory.charFun (P.map fun ω ↦ WithLp.toLp 2 fun j : Fin n ↦ X j ω) t -
        ∏ j : Fin n, MeasureTheory.charFun (P.map (X j)) (t.ofLp j)‖ ≤
      (1 / 2 : ℝ) * ∑ j : Fin n, ∑ h ∈ Finset.univ.erase j,
        |t.ofLp j * t.ofLp h| * cov[X j, X h; P] :=
  hX.norm_charFun_map_toLp_sub_prod_charFun_le hL2 t

/-- **Newman–Wright multivariate characteristic-function inequality** (`Fin n → ℝ` integral form):
for a positively associated `L²(P)` tuple `X : Fin n → Ω → ℝ` and any frequency tuple
`t : Fin n → ℝ`, `‖E[exp(i ∑_j t_j X_j)] - ∏_j E[exp(i t_j X_j)]‖` is bounded by
`(1 / 2) ∑_j ∑_{h ≠ j} |t_j t_h| cov[X_j, X_h; P]`. -/
theorem norm_integral_cexp_sum_sub_prod_le_half_sum_cov {n : ℕ} {X : Fin n → Ω → ℝ}
    (hX : ProbabilityTheory.IsPosAssociated X P) (hL2 : ∀ j, MemLp (X j) 2 P) (t : Fin n → ℝ) :
    ‖(∫ ω, Complex.exp (∑ j : Fin n, (t j : ℂ) * (X j ω : ℂ) * Complex.I) ∂P) -
        ∏ j : Fin n, ∫ ω, Complex.exp ((t j : ℂ) * (X j ω : ℂ) * Complex.I) ∂P‖ ≤
      (1 / 2 : ℝ) * ∑ j : Fin n, ∑ h ∈ Finset.univ.erase j, |t j * t h| * cov[X j, X h; P] :=
  hX.norm_integral_cexp_sum_sub_prod_le hL2 t

/-- **Newman–Wright inequality for 1-indexed positively associated sequences**: under
`IsAssociatedSeq X P` and `IsL2Seq X P`, the first `n` active variables `(X 1, …, X n)` satisfy
Newman–Wright's multivariate characteristic-function bound on `EuclideanSpace ℝ (Fin n)`. -/
theorem norm_charFun_sub_prod_le_half_sum_cov_of_isAssociatedSeq {X : ℕ → Ω → ℝ}
    (hassoc : IsAssociatedSeq X P) (hL2 : IsL2Seq X P) (n : ℕ) (t : EuclideanSpace ℝ (Fin n)) :
    ‖MeasureTheory.charFun (P.map fun ω ↦ WithLp.toLp 2 fun j : Fin n ↦ X (j.1 + 1) ω) t -
        ∏ j : Fin n, MeasureTheory.charFun (P.map (X (j.1 + 1))) (t.ofLp j)‖ ≤
      (1 / 2 : ℝ) * ∑ j : Fin n, ∑ h ∈ Finset.univ.erase j,
        |t.ofLp j * t.ofLp h| * cov[X (j.1 + 1), X (h.1 + 1); P] :=
  norm_charFun_sub_prod_le_half_sum_cov ((isAssociatedSeq_iff.mp hassoc).reindex Fin.val)
    (fun j ↦ hL2.memLp (Nat.le_add_left 1 j.1)) t

end NewmanWright

/-! ### 2. Private analytical and combinatorial helpers -/

section PrivateHelpers

private lemma one_le_of_mem_block_Ioc {q l j k : ℕ}
    (hk : k ∈ Finset.Ioc (q + (j - 1) * l) (q + j * l)) : 1 ≤ k := by
  have hmem := Finset.mem_Ioc.mp hk; omega

private lemma one_le_of_mem_Ioc' {q n k : ℕ} (hk : k ∈ Finset.Ioc q (q + n)) : 1 ≤ k := by
  have hmem := Finset.mem_Ioc.mp hk; omega

private lemma regroupedBlock_eq_sum_block_Ioc {Ω₀ : Type*} (X : ℕ → Ω₀ → ℝ) (q l : ℕ)
    {j : ℕ} (hj : 1 ≤ j) (ω : Ω₀) :
    regroupedBlock X q l j ω = ∑ k ∈ Finset.Ioc (q + (j - 1) * l) (q + j * l), X k ω := by
  have heq : q + (j - 1) * l + l = q + j * l := by
    rw [Nat.add_assoc, ← Nat.succ_mul]
    congr 2; omega
  rw [regroupedBlock_def, shiftedSum_def, heq]

private lemma card_block_Ioc (q l : ℕ) {j : ℕ} (hj : 1 ≤ j) :
    (Finset.Ioc (q + (j - 1) * l) (q + j * l)).card = l := by
  rw [Nat.card_Ioc]
  have hsub : (q + j * l) - (q + (j - 1) * l) = j * l - (j - 1) * l := by omega
  rw [hsub, ← Nat.sub_mul, Nat.sub_sub_self hj, one_mul]

private lemma memLp_div_const {Ω₀ : Type*} [MeasurableSpace Ω₀] {μ : Measure Ω₀}
    {f : Ω₀ → ℝ} {p : ℝ≥0∞} (hf : MemLp f p μ) (c : ℝ) : MemLp (fun ω ↦ f ω / c) p μ := by
  simpa only [div_eq_inv_mul] using hf.const_mul c⁻¹

private lemma memLp_regroupedBlock {Ω₀ : Type*} [MeasurableSpace Ω₀] {μ : Measure Ω₀}
    {X : ℕ → Ω₀ → ℝ} (hL2 : IsL2Seq X μ) (q l j : ℕ) :
    MemLp (regroupedBlock X q l j) 2 μ := by
  have hfn : regroupedBlock X q l j = shiftedSum X (q + (j - 1) * l) l :=
    funext (regroupedBlock_def X q l j)
  rw [hfn]; exact hL2.memLp_shiftedSum _ _

private lemma memLp_scaledBlock {Ω₀ : Type*} [MeasurableSpace Ω₀] {μ : Measure Ω₀}
    {X : ℕ → Ω₀ → ℝ} (hL2 : IsL2Seq X μ) (q l j : ℕ) :
    MemLp (scaledBlock X q l j) 2 μ := by
  have hfn : scaledBlock X q l j = fun ω ↦ regroupedBlock X q l j ω / √(l : ℝ) :=
    funext (scaledBlock_def X q l j)
  rw [hfn]; exact memLp_div_const (memLp_regroupedBlock hL2 q l j) _

private lemma sum_range_succ_eq_sum_Icc {α : Type*} [AddCommMonoid α] (m : ℕ) (f : ℕ → α) :
    (∑ j ∈ Finset.range m, f (j + 1)) = ∑ j ∈ Finset.Icc 1 m, f j := by
  refine Finset.sum_bij (fun j _ ↦ j + 1) ?_ (fun _ _ _ _ h ↦ by omega) ?_ (fun _ _ ↦ rfl)
  · intro j hj; simp only [Finset.mem_range, Finset.mem_Icc] at hj ⊢; omega
  · intro k hk; simp only [Finset.mem_Icc] at hk
    exact ⟨k - 1, Finset.mem_range.mpr (by omega), by omega⟩

private lemma fold_max_range_succ_eq_Icc (m : ℕ) (f : ℕ → ℝ) :
    ((Finset.range m).fold max (0 : ℝ) fun j ↦ f (j + 1)) =
      (Finset.Icc 1 m).fold max (0 : ℝ) f := by
  have himg : (Finset.range m).image (fun j ↦ j + 1) = Finset.Icc 1 m := by
    ext k; simp only [Finset.mem_image, Finset.mem_range, Finset.mem_Icc]
    exact ⟨fun ⟨j, hj, hjk⟩ ↦ ⟨by omega, by omega⟩, fun ⟨hk1, hkm⟩ ↦ ⟨k - 1, by omega, by omega⟩⟩
  rw [← himg, Finset.fold_image (fun _ _ _ _ h ↦ Nat.succ.inj h)]
  rfl

private lemma sum_Icc_sum_block_Ioc {α : Type*} [AddCommMonoid α] (q l m : ℕ) (f : ℕ → α) :
    (∑ j ∈ Finset.Icc 1 m, ∑ k ∈ Finset.Ioc (q + (j - 1) * l) (q + j * l), f k) =
      ∑ k ∈ Finset.Ioc q (q + m * l), f k := by
  induction m with
  | zero => simp
  | succ m ih =>
    have hIcc : Finset.Icc 1 (m + 1) = insert (m + 1) (Finset.Icc 1 m) := by
      ext j; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
    have hnotmem : m + 1 ∉ Finset.Icc 1 m := by simp only [Finset.mem_Icc]; omega
    have hunion : Finset.Ioc q (q + (m + 1) * l) =
        Finset.Ioc q (q + m * l) ∪ Finset.Ioc (q + m * l) (q + (m + 1) * l) := by
      refine (Finset.Ioc_union_Ioc_eq_Ioc (Nat.le_add_right q (m * l)) ?_).symm
      rw [Nat.succ_mul]; omega
    rw [hIcc, Finset.sum_insert hnotmem, ih, Nat.add_sub_cancel, add_comm,
      hunion, Finset.sum_union (Finset.Ioc_disjoint_Ioc_of_le le_rfl)]

private lemma abs_sum_rpow_le_card_rpow_mul_sum {ι : Type*} (s : Finset ι) {q : ℝ} (hq : 1 ≤ q)
    (f : ι → ℝ) :
    |∑ i ∈ s, f i| ^ q ≤ (s.card : ℝ) ^ (q - 1) * ∑ i ∈ s, |f i| ^ q := by
  rcases eq_or_ne s ∅ with rfl | hs_ne
  · simp [Real.zero_rpow (by linarith : q ≠ 0)]
  · have hc_pos : (0 : ℝ) < s.card := Nat.cast_pos.mpr (Finset.card_pos.mpr
      (Finset.nonempty_iff_ne_empty.mpr hs_ne))
    have hjensen := (convexOn_rpow hq).map_sum_le (t := s) (w := fun _ ↦ (s.card : ℝ)⁻¹)
      (p := fun i ↦ |f i|) (fun _ _ ↦ inv_nonneg.mpr hc_pos.le)
      (by rw [Finset.sum_const, nsmul_eq_mul, mul_inv_cancel₀ hc_pos.ne'])
      (fun _ _ ↦ abs_nonneg _)
    simp only [smul_eq_mul] at hjensen
    have havg : ∑ i ∈ s, |f i| = (s.card : ℝ) * ∑ i ∈ s, (s.card : ℝ)⁻¹ * |f i| := by
      rw [← Finset.mul_sum, ← mul_assoc, mul_inv_cancel₀ hc_pos.ne', one_mul]
    calc |∑ i ∈ s, f i| ^ q
      _ ≤ (∑ i ∈ s, |f i|) ^ q :=
        Real.rpow_le_rpow (abs_nonneg _) (Finset.abs_sum_le_sum_abs _ _) (by linarith)
      _ = (s.card : ℝ) ^ q * (∑ i ∈ s, (s.card : ℝ)⁻¹ * |f i|) ^ q := by
        rw [havg, Real.mul_rpow hc_pos.le
          (Finset.sum_nonneg fun _ _ ↦ mul_nonneg (inv_nonneg.mpr hc_pos.le) (abs_nonneg _))]
      _ ≤ (s.card : ℝ) ^ q * ∑ i ∈ s, (s.card : ℝ)⁻¹ * |f i| ^ q :=
        mul_le_mul_of_nonneg_left hjensen (Real.rpow_nonneg hc_pos.le _)
      _ = ((s.card : ℝ) ^ q * (s.card : ℝ)⁻¹) * ∑ i ∈ s, |f i| ^ q := by
        rw [← Finset.mul_sum, mul_assoc]
      _ = (s.card : ℝ) ^ (q - 1) * ∑ i ∈ s, |f i| ^ q := by
        congr 1
        rw [show q = (q - 1) + 1 by ring, Real.rpow_add_one hc_pos.ne',
          mul_inv_cancel_right₀ hc_pos.ne']
        norm_num

private lemma integral_abs_le_sqrt_integral_sq {Ω₀ : Type*} [MeasurableSpace Ω₀]
    {μ : Measure Ω₀} [IsProbabilityMeasure μ] {W : Ω₀ → ℝ} (hW : MemLp W 2 μ) :
    ∫ ω, |W ω| ∂μ ≤ √(∫ ω, W ω ^ 2 ∂μ) := by
  have hvar : 0 ≤ ProbabilityTheory.variance (fun ω ↦ |W ω|) μ :=
    ProbabilityTheory.variance_nonneg _ _
  have hnorm : MemLp (fun ω ↦ |W ω|) 2 μ := hW.norm
  rw [ProbabilityTheory.variance_eq_sub hnorm] at hvar
  simp only [Pi.pow_apply, sq_abs] at hvar
  have hnn : 0 ≤ ∫ ω, |W ω| ∂μ := integral_nonneg fun _ ↦ abs_nonneg _
  rw [← Real.sqrt_sq hnn]
  exact Real.sqrt_le_sqrt (by linarith)

private lemma norm_exp_ofReal_mul_I_sub_le' (x y : ℝ) :
    ‖Complex.exp ((x : ℂ) * Complex.I) - Complex.exp ((y : ℂ) * Complex.I)‖ ≤ |x - y| := by
  have hfac : Complex.exp ((x : ℂ) * Complex.I) - Complex.exp ((y : ℂ) * Complex.I) =
      Complex.exp ((y : ℂ) * Complex.I) *
        (Complex.exp (Complex.I * ((x - y : ℝ) : ℂ)) - 1) := by
    rw [mul_sub, mul_one, ← Complex.exp_add]
    congr 1; push_cast; ring_nf
  rw [hfac, norm_mul, Complex.norm_exp_ofReal_mul_I, one_mul]
  simpa only [Real.norm_eq_abs] using Real.norm_exp_I_mul_ofReal_sub_one_le (x := x - y)

private lemma norm_charFun_map_sub_le_abs_mul_sqrt_integral_sq {Ω₀ : Type*} [MeasurableSpace Ω₀]
    {μ : Measure Ω₀} [IsProbabilityMeasure μ] {U V : Ω₀ → ℝ}
    (hU : MemLp U 2 μ) (hV : MemLp V 2 μ) (t : ℝ) :
    ‖MeasureTheory.charFun (μ.map U) t - MeasureTheory.charFun (μ.map V) t‖ ≤
      |t| * √(∫ ω, (U ω - V ω) ^ 2 ∂μ) := by
  have hcharU : MeasureTheory.charFun (μ.map U) t =
      ∫ ω, Complex.exp (((t * U ω : ℝ) : ℂ) * Complex.I) ∂μ := by
    rw [MeasureTheory.charFun_apply_real, integral_map hU.aemeasurable (by fun_prop)]
    simp only [Complex.ofReal_mul]
  have hcharV : MeasureTheory.charFun (μ.map V) t =
      ∫ ω, Complex.exp (((t * V ω : ℝ) : ℂ) * Complex.I) ∂μ := by
    rw [MeasureTheory.charFun_apply_real, integral_map hV.aemeasurable (by fun_prop)]
    simp only [Complex.ofReal_mul]
  have hintU : Integrable (fun ω ↦ Complex.exp (((t * U ω : ℝ) : ℂ) * Complex.I)) μ :=
    Integrable.mono' (integrable_const (1 : ℝ))
      ((Complex.continuous_exp.comp
        ((Complex.continuous_ofReal.comp (continuous_const.mul continuous_id)).mul
          continuous_const)).comp_aestronglyMeasurable hU.aestronglyMeasurable)
      (.of_forall fun _ ↦ (Complex.norm_exp_ofReal_mul_I _).le)
  have hintV : Integrable (fun ω ↦ Complex.exp (((t * V ω : ℝ) : ℂ) * Complex.I)) μ :=
    Integrable.mono' (integrable_const (1 : ℝ))
      ((Complex.continuous_exp.comp
        ((Complex.continuous_ofReal.comp (continuous_const.mul continuous_id)).mul
          continuous_const)).comp_aestronglyMeasurable hV.aestronglyMeasurable)
      (.of_forall fun _ ↦ (Complex.norm_exp_ofReal_mul_I _).le)
  have hdiff_int : Integrable (fun ω ↦ |t| * |U ω - V ω|) μ :=
    ((hU.sub hV).norm.integrable one_le_two).const_mul |t|
  rw [hcharU, hcharV, ← integral_sub hintU hintV]
  refine (norm_integral_le_integral_norm _).trans ?_
  refine (integral_mono (hintU.sub hintV).norm hdiff_int fun ω ↦ ?_).trans ?_
  · refine (norm_exp_ofReal_mul_I_sub_le' (t * U ω) (t * V ω)).trans_eq ?_
    rw [← mul_sub, abs_mul]
  · rw [integral_const_mul]
    exact mul_le_mul_of_nonneg_left (integral_abs_le_sqrt_integral_sq (hU.sub hV)) (abs_nonneg t)

private lemma charFun_map_const_mul {Ω₀ : Type*} [MeasurableSpace Ω₀] {μ : Measure Ω₀}
    {Y : Ω₀ → ℝ} (hY : AEMeasurable Y μ) (c t : ℝ) :
    MeasureTheory.charFun (μ.map fun ω ↦ c * Y ω) t =
      MeasureTheory.charFun (μ.map Y) (c * t) := by
  rw [MeasureTheory.charFun_apply_real, MeasureTheory.charFun_apply_real,
    integral_map (hY.const_mul c) (by fun_prop), integral_map hY (by fun_prop)]
  refine integral_congr_ae (.of_forall fun ω ↦ ?_)
  dsimp only; push_cast; ring_nf

private lemma memLp_two_of_memLp_two_add_pos {Ω₀ : Type*} [MeasurableSpace Ω₀]
    {μ : Measure Ω₀} [IsFiniteMeasure μ] {Y : Ω₀ → ℝ} {δ : ℝ} (hδ : 0 < δ)
    (hY : MemLp Y (ENNReal.ofReal (2 + δ)) μ) : MemLp Y 2 μ := by
  refine hY.mono_exponent ?_
  rw [← ENNReal.ofReal_ofNat]
  exact ENNReal.ofReal_le_ofReal (by linarith)

private lemma integrable_abs_rpow_of_memLp {Ω₀ : Type*} [MeasurableSpace Ω₀]
    {μ : Measure Ω₀} {Y : Ω₀ → ℝ} {δ : ℝ} (hδ : 0 < δ)
    (hY : MemLp Y (ENNReal.ofReal (2 + δ)) μ) :
    Integrable (fun ω ↦ |Y ω| ^ (2 + δ)) μ := by
  have hp0 : ENNReal.ofReal (2 + δ) ≠ 0 := (ENNReal.ofReal_pos.mpr (by linarith)).ne'
  have hint := hY.integrable_norm_rpow hp0 ENNReal.ofReal_ne_top
  rwa [ENNReal.toReal_ofReal (by linarith : 0 ≤ 2 + δ)] at hint

private lemma setIntegral_sq_abs_ge_of_identDistrib {Ω₁ Ω₂ : Type*}
    [MeasurableSpace Ω₁] [MeasurableSpace Ω₂] {μ₁ : Measure Ω₁} {μ₂ : Measure Ω₂}
    {f : Ω₁ → ℝ} {g : Ω₂ → ℝ} (hid : ProbabilityTheory.IdentDistrib f g μ₁ μ₂) (c : ℝ) :
    (∫ ω in {ω | c ≤ |f ω|}, (f ω) ^ 2 ∂μ₁) = ∫ ω in {ω | c ≤ |g ω|}, |g ω| ^ 2 ∂μ₂ := by
  have hB : MeasurableSet {x : ℝ | c ≤ |x|} :=
    (isClosed_le continuous_const continuous_abs).measurableSet
  have hf_eq : (∫ ω in {ω | c ≤ |f ω|}, (f ω) ^ 2 ∂μ₁) =
      ∫ x in {x : ℝ | c ≤ |x|}, x ^ 2 ∂(μ₁.map f) :=
    (setIntegral_map hB (continuous_pow 2).aestronglyMeasurable hid.aemeasurable_fst).symm
  have hg_eq : (∫ ω in {ω | c ≤ |g ω|}, |g ω| ^ 2 ∂μ₂) =
      ∫ x in {x : ℝ | c ≤ |x|}, x ^ 2 ∂(μ₂.map g) := by
    have hsq : (fun ω ↦ |g ω| ^ 2) = fun ω ↦ (g ω) ^ 2 := funext fun _ ↦ sq_abs _
    rw [hsq]
    exact (setIntegral_map hB (continuous_pow 2).aestronglyMeasurable hid.aemeasurable_snd).symm
  rw [hf_eq, hg_eq, hid.map_eq]

end PrivateHelpers

/-! ### 3. Characteristic-function block approximation -/

section BlockCharFunApprox

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]

/-- Remainder step in the block characteristic-function approximation on a general window `(q, Δ)`:
under `IsCenteredSeq`, `IsL2Seq`, eventual `m n * l n ≤ Δ n`, and `CondHab`, replacing
`shiftedSum X (q n) (Δ n)` by `shiftedSum X (q n) (m n * l n)` changes the normalized
characteristic function by `o(1)`. -/
private lemma tendsto_norm_charFun_shiftedSum_sub_blockPrefix
    {X : ℕ → Ω → ℝ} {q Δ l m : ℕ → ℕ}
    (hcent : IsCenteredSeq X P) (hL2 : IsL2Seq X P)
    (hmle : ∀ᶠ n in atTop, m n * l n ≤ Δ n) (hHab : CondHab X P q Δ l m) (t : ℝ) :
    Tendsto (fun n ↦
      ‖MeasureTheory.charFun
          (P.map fun ω ↦ shiftedSum X (q n) (Δ n) ω / shiftedStdDev X P (q n) (Δ n)) t -
        MeasureTheory.charFun
          (P.map fun ω ↦ shiftedSum X (q n) (m n * l n) ω / shiftedStdDev X P (q n) (Δ n)) t‖)
      atTop (𝓝 0) := by
  let R : ℕ → ℝ := fun n ↦
    |t| * √(shiftedVar X P (q n + m n * l n) (Δ n - m n * l n) / shiftedVar X P (q n) (Δ n))
  have hR : Tendsto R atTop (𝓝 0) := by
    have hsqrt : Tendsto
        (fun n ↦ √(shiftedVar X P (q n + m n * l n) (Δ n - m n * l n) /
          shiftedVar X P (q n) (Δ n))) atTop (𝓝 0) := by
      have hcomp := Real.continuous_sqrt.continuousAt.tendsto.comp (condHab_iff.mp hHab)
      simpa only [Function.comp_def, Real.sqrt_zero] using hcomp
    simpa [R] using hsqrt.const_mul |t|
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hR
    (.of_forall fun _ ↦ norm_nonneg _) ?_
  filter_upwards [hmle] with n hn_le
  by_cases hs0 : shiftedStdDev X P (q n) (Δ n) = 0
  · simp only [hs0, div_zero, sub_self, norm_zero]
    exact mul_nonneg (abs_nonneg t) (Real.sqrt_nonneg _)
  · have hbound := norm_charFun_map_sub_le_abs_mul_sqrt_integral_sq
      (memLp_div_const (hL2.memLp_shiftedSum (q n) (Δ n)) (shiftedStdDev X P (q n) (Δ n)))
      (memLp_div_const (hL2.memLp_shiftedSum (q n) (m n * l n)) (shiftedStdDev X P (q n) (Δ n))) t
    refine hbound.trans_eq ?_
    dsimp only [R]; congr 2
    have hdiff : (fun ω ↦ (shiftedSum X (q n) (Δ n) ω / shiftedStdDev X P (q n) (Δ n) -
          shiftedSum X (q n) (m n * l n) ω / shiftedStdDev X P (q n) (Δ n)) ^ 2) =
        fun ω ↦ (shiftedSum X (q n + m n * l n) (Δ n - m n * l n) ω) ^ 2 /
          shiftedVar X P (q n) (Δ n) := by
      ext ω
      rw [← sub_div, shiftedSum_sub_shiftedSum X (q n) hn_le ω, div_pow, sq_shiftedStdDev]
    rw [hdiff, integral_div, ← shiftedVar_eq_integral_sq hcent hL2]

/-- Newman step in the block characteristic-function approximation on a general window `(q, Δ)`:
under `IsL2Seq`, `IsAssociatedSeq`, `IsWindowBlockDecomp`, and `CondHa`, the characteristic
function of `shiftedSum X (q n) (m n * l n) / shiftedStdDev X P (q n) (Δ n)` is asymptotically
equivalent to the product of marginal scaled-block characteristic functions. -/
private lemma tendsto_norm_charFun_blockPrefix_sub_prod_scaledBlock
    {X : ℕ → Ω → ℝ} {q Δ l m r : ℕ → ℕ}
    (hL2 : IsL2Seq X P) (hassoc : IsAssociatedSeq X P)
    (hdecomp : IsWindowBlockDecomp Δ l m r) (hHa : CondHa X P q Δ l m) (t : ℝ) :
    Tendsto (fun n ↦
      ‖MeasureTheory.charFun
          (P.map fun ω ↦ shiftedSum X (q n) (m n * l n) ω / shiftedStdDev X P (q n) (Δ n)) t -
        ∏ j ∈ Finset.Icc 1 (m n),
          MeasureTheory.charFun (P.map (scaledBlock X (q n) (l n) j))
            (√(l n : ℝ) / shiftedStdDev X P (q n) (Δ n) * t)‖)
      atTop (𝓝 0) := by
  let B : ℕ → ℝ := fun n ↦
    t ^ 2 / 2 * (1 - ((l n : ℝ) / shiftedVar X P (q n) (Δ n)) *
      ∑ j ∈ Finset.Icc 1 (m n), ProbabilityTheory.variance (scaledBlock X (q n) (l n) j) P)
  have hB : Tendsto B atTop (𝓝 0) := by
    have hsub : Tendsto (fun n ↦ 1 - ((l n : ℝ) / shiftedVar X P (q n) (Δ n)) *
        ∑ j ∈ Finset.Icc 1 (m n), ProbabilityTheory.variance (scaledBlock X (q n) (l n) j) P)
        atTop (𝓝 (1 - 1)) := tendsto_const_nhds.sub (condHa_iff.mp hHa)
    rw [sub_self] at hsub
    simpa [B] using hsub.const_mul (t ^ 2 / 2)
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hB
    (.of_forall fun _ ↦ norm_nonneg _) ?_
  filter_upwards [hdecomp.eventually_l_pos, hdecomp.eventually_mul_le_and_sub,
    hHa.eventually_shiftedVar_pos] with n hln hmle hvar_pos
  have hY_pos : ProbabilityTheory.IsPosAssociated (scaledBlock X (q n) (l n)) P := by
    have heq : scaledBlock X (q n) (l n) =
        fun j ω ↦ shiftedSum X (q n + (j - 1) * l n) (l n) ω * (√(l n : ℝ))⁻¹ := by
      ext j ω; rw [scaledBlock_def, regroupedBlock_def, div_eq_mul_inv]
    rw [heq]
    exact (hassoc.isPosAssociated_shiftedSum (fun j ↦ q n + (j - 1) * l n) (fun _ ↦ l n)).mul_const
      (√(l n : ℝ))⁻¹
  have hY_mem : ∀ j ∈ Finset.Icc 1 (m n), MemLp (scaledBlock X (q n) (l n) j) 2 P := fun j _ ↦
    memLp_scaledBlock hL2 (q n) (l n) j
  have hsum_aem : AEMeasurable (fun ω ↦ ∑ j ∈ Finset.Icc 1 (m n), scaledBlock X (q n) (l n) j ω)
      P := (memLp_finsetSum _ hY_mem).aemeasurable
  have hchar_eq : MeasureTheory.charFun
        (P.map fun ω ↦ shiftedSum X (q n) (m n * l n) ω / shiftedStdDev X P (q n) (Δ n)) t =
      MeasureTheory.charFun
        (P.map fun ω ↦ ∑ j ∈ Finset.Icc 1 (m n), scaledBlock X (q n) (l n) j ω)
        (√(l n : ℝ) / shiftedStdDev X P (q n) (Δ n) * t) := by
    rw [← charFun_map_const_mul hsum_aem (√(l n : ℝ) / shiftedStdDev X P (q n) (Δ n)) t]
    congr 2; ext ω
    rw [div_mul_eq_mul_div, sqrt_mul_sum_scaledBlock X (q n) hln (m n) ω]
  rw [hchar_eq]
  refine (hY_pos.norm_charFun_map_finsetSum_sub_prod_charFun_le hY_mem _).trans ?_
  have hvar_sum : (l n : ℝ) * ProbabilityTheory.variance
        (fun ω ↦ ∑ j ∈ Finset.Icc 1 (m n), scaledBlock X (q n) (l n) j ω) P =
      shiftedVar X P (q n) (m n * l n) := by
    have hmul : (fun ω ↦ √(l n : ℝ) * ∑ j ∈ Finset.Icc 1 (m n), scaledBlock X (q n) (l n) j ω) =
        shiftedSum X (q n) (m n * l n) := funext (sqrt_mul_sum_scaledBlock X (q n) hln (m n))
    rw [shiftedVar_def, ← hmul, ProbabilityTheory.variance_const_mul,
      Real.sq_sqrt (Nat.cast_nonneg (l n))]
  have hsuper := shiftedVar_add_le hL2 hassoc (q n) (m n * l n) (Δ n - m n * l n)
  rw [Nat.add_sub_of_le hmle.1] at hsuper
  have hratio_le : shiftedVar X P (q n) (m n * l n) / shiftedVar X P (q n) (Δ n) ≤ 1 := by
    rw [div_le_one hvar_pos]
    linarith [shiftedVar_nonneg X P (q n + m n * l n) (Δ n - m n * l n)]
  have hu_sq : (√(l n : ℝ) / shiftedStdDev X P (q n) (Δ n) * t) ^ 2 =
      t ^ 2 * ((l n : ℝ) / shiftedVar X P (q n) (Δ n)) := by
    rw [mul_pow, div_pow, Real.sq_sqrt (Nat.cast_nonneg (l n)), sq_shiftedStdDev, mul_comm]
  have hexpand : (√(l n : ℝ) / shiftedStdDev X P (q n) (Δ n) * t) ^ 2 / 2 *
        (ProbabilityTheory.variance
          (fun ω ↦ ∑ j ∈ Finset.Icc 1 (m n), scaledBlock X (q n) (l n) j ω) P -
          ∑ j ∈ Finset.Icc 1 (m n), ProbabilityTheory.variance (scaledBlock X (q n) (l n) j) P) =
      t ^ 2 / 2 * (shiftedVar X P (q n) (m n * l n) / shiftedVar X P (q n) (Δ n) -
        ((l n : ℝ) / shiftedVar X P (q n) (Δ n)) *
          ∑ j ∈ Finset.Icc 1 (m n),
            ProbabilityTheory.variance (scaledBlock X (q n) (l n) j) P) := by
    rw [hu_sq, ← hvar_sum]
    ring
  rw [hexpand]; dsimp only [B]
  exact mul_le_mul_of_nonneg_left (by linarith) (by positivity)

/-- **Block characteristic-function approximation on general windows `(q, Δ)`**: for a centered,
square-integrable, positively associated 1-indexed sequence `X` on `(Ω, P)` and a window block
decomposition `IsWindowBlockDecomp Δ l m r` satisfying `CondHa` and `CondHab`, the difference
between the characteristic function of `shiftedSum X (q n) (Δ n) / shiftedStdDev X P (q n) (Δ n)`
and the product of scaled-block characteristic functions converges to `0` at every `t : ℝ`. -/
theorem tendsto_norm_charFun_shiftedSum_sub_prod_scaledBlock
    {X : ℕ → Ω → ℝ} {q Δ l m r : ℕ → ℕ}
    (hcent : IsCenteredSeq X P) (hL2 : IsL2Seq X P) (hassoc : IsAssociatedSeq X P)
    (hdecomp : IsWindowBlockDecomp Δ l m r)
    (hHa : CondHa X P q Δ l m) (hHab : CondHab X P q Δ l m) (t : ℝ) :
    Tendsto (fun n ↦
      ‖MeasureTheory.charFun
          (P.map fun ω ↦ shiftedSum X (q n) (Δ n) ω / shiftedStdDev X P (q n) (Δ n)) t -
        ∏ j ∈ Finset.Icc 1 (m n),
          MeasureTheory.charFun (P.map (scaledBlock X (q n) (l n) j))
            (√(l n : ℝ) / shiftedStdDev X P (q n) (Δ n) * t)‖)
      atTop (𝓝 0) := by
  have h1 := tendsto_norm_charFun_shiftedSum_sub_blockPrefix hcent hL2
    (hdecomp.eventually_mul_le_and_sub.mono fun _ hn ↦ hn.1) hHab t
  have h2 := tendsto_norm_charFun_blockPrefix_sub_prod_scaledBlock hL2 hassoc hdecomp hHa t
  have hsum : Tendsto (fun n ↦
      ‖MeasureTheory.charFun
          (P.map fun ω ↦ shiftedSum X (q n) (Δ n) ω / shiftedStdDev X P (q n) (Δ n)) t -
        MeasureTheory.charFun
          (P.map fun ω ↦ shiftedSum X (q n) (m n * l n) ω / shiftedStdDev X P (q n) (Δ n)) t‖ +
      ‖MeasureTheory.charFun
          (P.map fun ω ↦ shiftedSum X (q n) (m n * l n) ω / shiftedStdDev X P (q n) (Δ n)) t -
        ∏ j ∈ Finset.Icc 1 (m n),
          MeasureTheory.charFun (P.map (scaledBlock X (q n) (l n) j))
            (√(l n : ℝ) / shiftedStdDev X P (q n) (Δ n) * t)‖) atTop (𝓝 0) := by
    simpa using h1.add h2
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hsum
    (fun _ ↦ norm_nonneg _) fun n ↦ norm_sub_le_norm_sub_add_norm_sub _ _ _

/-- **Moving block characteristic-function approximation**: specializing the window approximation
to `Δ = id` under `IsBlockDecomp l m r`, `CondHa`, and `CondHab`, for every `t : ℝ`,
`‖charFun (movingSum / movingStdDev) t - ∏_{j=1}^{m(n)} charFun (scaledBlock j) (√l / s'_n * t)‖`
tends to `0` as `n → ∞`. -/
theorem tendsto_norm_charFun_movingSum_sub_prod_scaledBlock
    {X : ℕ → Ω → ℝ} {p l m r : ℕ → ℕ}
    (hcent : IsCenteredSeq X P) (hL2 : IsL2Seq X P) (hassoc : IsAssociatedSeq X P)
    (hdecomp : IsBlockDecomp l m r)
    (hHa : CondHa X P p id l m) (hHab : CondHab X P p id l m) (t : ℝ) :
    Tendsto (fun n ↦
      ‖MeasureTheory.charFun
          (P.map fun ω ↦ movingSum X p n ω / movingStdDev X P p n) t -
        ∏ j ∈ Finset.Icc 1 (m n),
          MeasureTheory.charFun (P.map (scaledBlock X (p n) (l n) j))
            (√(l n : ℝ) / movingStdDev X P p n * t)‖)
      atTop (𝓝 0) := by
  simpa only [movingSum_def, movingStdDev_eq_shiftedStdDev, id_eq] using
    tendsto_norm_charFun_shiftedSum_sub_prod_scaledBlock hcent hL2 hassoc
      hdecomp.isWindowBlockDecomp hHa hHab t

end BlockCharFunApprox

/-! ### 4. Regrouped Lyapunov and Feller–Lévy–Lindeberg central limit theorems -/

section RegroupedCLT

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]

private abbrev IndepBlockSpace (m : ℕ → ℕ) (n : ℕ) : Type := Fin (m n) → ℝ

private def indepBlockMarginal (X : ℕ → Ω → ℝ) (P : Measure Ω) (q l m : ℕ → ℕ) (n : ℕ)
    (i : Fin (m n)) : Measure ℝ :=
  P.map (regroupedBlock X (q n) (l n) (i.1 + 1))

private def indepBlockMeasure (X : ℕ → Ω → ℝ) (P : Measure Ω) (q l m : ℕ → ℕ) (n : ℕ) :
    Measure (IndepBlockSpace m n) :=
  Measure.pi (indepBlockMarginal X P q l m n)

private lemma isProbabilityMeasure_indepBlockMarginal {X : ℕ → Ω → ℝ}
    (hL2 : IsL2Seq X P) (q l m : ℕ → ℕ) (n : ℕ) (i : Fin (m n)) :
    IsProbabilityMeasure (indepBlockMarginal X P q l m n i) := by
  dsimp only [indepBlockMarginal]
  exact ⟨by rw [Measure.map_apply_of_aemeasurable
    (memLp_regroupedBlock hL2 (q n) (l n) (i.1 + 1)).aemeasurable MeasurableSet.univ,
    Set.preimage_univ, measure_univ]⟩

private lemma isProbabilityMeasure_indepBlockMeasure {X : ℕ → Ω → ℝ}
    (hL2 : IsL2Seq X P) (q l m : ℕ → ℕ) (n : ℕ) :
    IsProbabilityMeasure (indepBlockMeasure X P q l m n) := by
  let _ : ∀ i : Fin (m n), IsProbabilityMeasure (indepBlockMarginal X P q l m n i) :=
    isProbabilityMeasure_indepBlockMarginal hL2 q l m n
  dsimp only [indepBlockMeasure]
  infer_instance

private def indepBlockCoord (m : ℕ → ℕ) (n j : ℕ) (ω : IndepBlockSpace m n) : ℝ :=
  if hj : j < m n then ω ⟨j, hj⟩ else 0

private lemma identDistrib_indepBlockCoord {X : ℕ → Ω → ℝ} (hL2 : IsL2Seq X P)
    (q l m : ℕ → ℕ) (n : ℕ) {j : ℕ} (hj : j < m n) :
    ProbabilityTheory.IdentDistrib (indepBlockCoord m n j)
      (regroupedBlock X (q n) (l n) (j + 1)) (indepBlockMeasure X P q l m n) P := by
  let _ : ∀ i : Fin (m n), IsProbabilityMeasure (indepBlockMarginal X P q l m n i) :=
    isProbabilityMeasure_indepBlockMarginal hL2 q l m n
  have heq : indepBlockCoord m n j = fun ω : IndepBlockSpace m n ↦ ω ⟨j, hj⟩ :=
    funext fun ω ↦ dite_eq_left hj
  have hpres := MeasureTheory.measurePreserving_eval (indepBlockMarginal X P q l m n) ⟨j, hj⟩
  rw [heq]
  exact ⟨(measurable_pi_apply _).aemeasurable,
    (memLp_regroupedBlock hL2 (q n) (l n) (j + 1)).aemeasurable, hpres.map_eq⟩

private lemma iIndepFun_indepBlockCoord_mul {X : ℕ → Ω → ℝ} (hL2 : IsL2Seq X P)
    (q l m : ℕ → ℕ) (c : ℕ → ℝ) (n : ℕ) :
    ProbabilityTheory.iIndepFun
      ((Finset.range (m n)).restrict fun j ω ↦ c n * indepBlockCoord m n j ω)
      (indepBlockMeasure X P q l m n) := by
  let _ : ∀ i : Fin (m n), IsProbabilityMeasure (indepBlockMarginal X P q l m n i) :=
    isProbabilityMeasure_indepBlockMarginal hL2 q l m n
  rw [ProbabilityTheory.iIndepFun_restrict_range_iff_fin]
  have hpi : ProbabilityTheory.iIndepFun (fun (i : Fin (m n)) (ω : IndepBlockSpace m n) ↦ ω i)
      (indepBlockMeasure X P q l m n) :=
    ProbabilityTheory.iIndepFun_pi (X := fun _ ↦ (id : ℝ → ℝ)) fun _ ↦ aemeasurable_id
  refine (hpi.comp (fun _ (x : ℝ) ↦ c n * x) fun _ ↦ by fun_prop).congr fun i ↦
    .of_forall fun ω ↦ ?_
  change c n * ω i = c n * if hj : (i : ℕ) < m n then ω ⟨i, hj⟩ else 0
  rw [dite_eq_left i.isLt]

private lemma memLp_indepBlockCoord {X : ℕ → Ω → ℝ} (hL2 : IsL2Seq X P)
    (q l m : ℕ → ℕ) (n : ℕ) {j : ℕ} (hj : j < m n) :
    MemLp (indepBlockCoord m n j) 2 (indepBlockMeasure X P q l m n) :=
  (identDistrib_indepBlockCoord hL2 q l m n hj).symm.memLp_snd
    (memLp_regroupedBlock hL2 (q n) (l n) (j + 1))

private lemma integral_indepBlockCoord_eq_zero {X : ℕ → Ω → ℝ}
    (hcent : IsCenteredSeq X P) (hL2 : IsL2Seq X P) (q l m : ℕ → ℕ) (n : ℕ) {j : ℕ}
    (hj : j < m n) :
    ∫ ω, indepBlockCoord m n j ω ∂(indepBlockMeasure X P q l m n) = 0 := by
  rw [(identDistrib_indepBlockCoord hL2 q l m n hj).integral_eq]
  simp_rw [regroupedBlock_def]
  exact integral_shiftedSum_eq_zero hcent hL2 _ _

private lemma integral_sq_indepBlockCoord {X : ℕ → Ω → ℝ}
    (hcent : IsCenteredSeq X P) (hL2 : IsL2Seq X P) (q l m : ℕ → ℕ) (n : ℕ) {j : ℕ}
    (hj : j < m n) :
    (∫ ω, (indepBlockCoord m n j ω) ^ 2 ∂(indepBlockMeasure X P q l m n)) =
      regroupedBlockVar X P (q n) (l n) (j + 1) := by
  have hid := (identDistrib_indepBlockCoord hL2 q l m n hj).comp (u := fun x : ℝ ↦ x ^ 2)
    (continuous_pow 2).measurable
  change (∫ ω, ((fun x : ℝ ↦ x ^ 2) ∘ indepBlockCoord m n j) ω ∂(indepBlockMeasure X P q l m n)) = _
  rw [hid.integral_eq, regroupedBlockVar_eq_shiftedVar, shiftedVar_eq_integral_sq hcent hL2]
  rfl

private lemma charFun_sum_indepBlockCoord_eq_prod_scaledBlock {X : ℕ → Ω → ℝ}
    (hL2 : IsL2Seq X P) (q l m : ℕ → ℕ) {n : ℕ} (hl : 0 < l n) (s t : ℝ) :
    MeasureTheory.charFun
        ((indepBlockMeasure X P q l m n).map fun ω ↦
          (∑ j ∈ Finset.range (m n), indepBlockCoord m n j ω) / s) t =
      ∏ j ∈ Finset.Icc 1 (m n),
        MeasureTheory.charFun (P.map (scaledBlock X (q n) (l n) j)) (√(l n : ℝ) / s * t) := by
  let _ : IsProbabilityMeasure (indepBlockMeasure X P q l m n) :=
    isProbabilityMeasure_indepBlockMeasure hL2 q l m n
  have hsum_eq : (fun ω : IndepBlockSpace m n ↦
        (∑ j ∈ Finset.range (m n), indepBlockCoord m n j ω) / s) =
      fun ω ↦ ∑ j ∈ Finset.range (m n), s⁻¹ * indepBlockCoord m n j ω := by
    ext ω; rw [div_eq_inv_mul, Finset.mul_sum]
  rw [hsum_eq]
  have hindep := iIndepFun_indepBlockCoord_mul hL2 q l m (fun _ ↦ s⁻¹) n
  have hprod : MeasureTheory.charFun
        ((indepBlockMeasure X P q l m n).map fun ω ↦
          ∑ j ∈ Finset.range (m n), s⁻¹ * indepBlockCoord m n j ω) t =
      ∏ j ∈ Finset.range (m n),
        MeasureTheory.charFun
          ((indepBlockMeasure X P q l m n).map fun ω ↦ s⁻¹ * indepBlockCoord m n j ω) t := by
    simpa [Finset.prod_apply] using congr_fun (hindep.charFun_map_fun_finsetSum_eq_prod
      fun j hj ↦ ((memLp_indepBlockCoord hL2 q l m n
        (Finset.mem_range.mp hj)).const_mul s⁻¹).aemeasurable) t
  rw [hprod]
  have hterm : ∀ j ∈ Finset.range (m n),
      MeasureTheory.charFun
          ((indepBlockMeasure X P q l m n).map fun ω ↦ s⁻¹ * indepBlockCoord m n j ω) t =
        MeasureTheory.charFun (P.map (scaledBlock X (q n) (l n) (j + 1)))
          (√(l n : ℝ) / s * t) := fun j hj ↦ by
    have hjm : j < m n := Finset.mem_range.mp hj
    have hid := (identDistrib_indepBlockCoord hL2 q l m n hjm).comp (u := fun x : ℝ ↦ s⁻¹ * x)
      (measurable_const.mul measurable_id)
    have hmap1 : (indepBlockMeasure X P q l m n).map (fun ω ↦ s⁻¹ * indepBlockCoord m n j ω) =
        P.map (fun ω ↦ s⁻¹ * regroupedBlock X (q n) (l n) (j + 1) ω) := hid.map_eq
    have hscale_aem : AEMeasurable (scaledBlock X (q n) (l n) (j + 1)) P :=
      (memLp_scaledBlock hL2 (q n) (l n) (j + 1)).aemeasurable
    have hblock_eq : (fun ω ↦ s⁻¹ * regroupedBlock X (q n) (l n) (j + 1) ω) =
        fun ω ↦ (√(l n : ℝ) / s) * scaledBlock X (q n) (l n) (j + 1) ω := by
      have hsqrt_ne : √(l n : ℝ) ≠ 0 := Real.sqrt_ne_zero'.mpr (Nat.cast_pos.mpr hl)
      ext ω; rw [scaledBlock_def]; field_simp [hsqrt_ne]
    rw [hmap1, hblock_eq, charFun_map_const_mul hscale_aem (√(l n : ℝ) / s) t]
  rw [Finset.prod_congr rfl hterm]
  refine Finset.prod_bij (fun j _ ↦ j + 1) ?_ (fun _ _ _ _ h ↦ by omega) ?_ (fun _ _ ↦ rfl)
  · intro j hj; simp only [Finset.mem_range, Finset.mem_Icc] at hj ⊢; omega
  · intro k hk; simp only [Finset.mem_Icc] at hk
    exact ⟨k - 1, Finset.mem_range.mpr (by omega), by omega⟩

/-- **Lyapunov central limit theorem for associated partial sums on general windows `(q, Δ)`**:
under `0 < δ`, finite `(2 + δ)`-moments, `IsCenteredSeq`, `IsAssociatedSeq`,
`IsWindowBlockDecomp Δ l m r`, `CondHa`, `CondHab`, and `CondHc`, the normalized window sum
`shiftedSum X (q n) (Δ n) / shiftedStdDev X P (q n) (Δ n)` converges in distribution to
`gaussianReal 0 1`. -/
theorem tendstoInDistribution_shiftedSum_of_assoc_lyapunov
    {X : ℕ → Ω → ℝ} {q Δ l m r : ℕ → ℕ} {δ : ℝ} (hδ : 0 < δ)
    (hLp : ∀ k, 1 ≤ k → MemLp (X k) (ENNReal.ofReal (2 + δ)) P)
    (hcent : IsCenteredSeq X P) (hassoc : IsAssociatedSeq X P)
    (hdecomp : IsWindowBlockDecomp Δ l m r)
    (hHa : CondHa X P q Δ l m) (hHab : CondHab X P q Δ l m) (hHc : CondHc X P q Δ l m δ) :
    MeasureTheory.TendstoInDistribution
      (fun n ω ↦ shiftedSum X (q n) (Δ n) ω / shiftedStdDev X P (q n) (Δ n))
      atTop id (fun _ ↦ P) (ProbabilityTheory.gaussianReal 0 1) := by
  have hL2 : IsL2Seq X P := isL2Seq_iff.mpr fun k hk ↦
    memLp_two_of_memLp_two_add_pos hδ (hLp k hk)
  let P_row : (n : ℕ) → Measure (IndepBlockSpace m n) := indepBlockMeasure X P q l m
  let _ : ∀ n, IsProbabilityMeasure (P_row n) := isProbabilityMeasure_indepBlockMeasure hL2 q l m
  let Z : (n : ℕ) → ℕ → IndepBlockSpace m n → ℝ := fun n j ω ↦
    (shiftedStdDev X P (q n) (Δ n))⁻¹ * indepBlockCoord m n j ω
  have hZ_meas : ∀ n, ∀ j < m n, AEStronglyMeasurable (Z n j) (P_row n) := fun n j hj ↦
    ((memLp_indepBlockCoord hL2 q l m n hj).const_mul _).aestronglyMeasurable
  have hblock_Lp : ∀ n j, MemLp (regroupedBlock X (q n) (l n) (j + 1))
      (ENNReal.ofReal (2 + δ)) P := fun n j ↦ by
    have hfn : regroupedBlock X (q n) (l n) (j + 1) =
        fun ω ↦ ∑ k ∈ Finset.Ioc (q n + j * l n) (q n + (j + 1) * l n), X k ω :=
      funext (regroupedBlock_eq_sum_block_Ioc X (q n) (l n) (Nat.succ_pos j))
    rw [hfn]
    refine memLp_finsetSum _ fun k hk ↦ hLp k ?_
    have hk' := Finset.mem_Ioc.mp hk; omega
  have hZ_int : ∀ n, ∀ j < m n, Integrable (fun ω ↦ |Z n j ω| ^ (2 + δ)) (P_row n) :=
    fun n j hj ↦ by
      have hid := (identDistrib_indepBlockCoord hL2 q l m n hj).comp
        (u := fun x : ℝ ↦ |(shiftedStdDev X P (q n) (Δ n))⁻¹ * x| ^ (2 + δ))
        (((continuous_abs.comp (continuous_const.mul continuous_id)).rpow_const
          fun _ ↦ Or.inr (by linarith)).measurable)
      refine hid.integrable_iff.mpr ?_
      change Integrable (fun ω ↦ |(shiftedStdDev X P (q n) (Δ n))⁻¹ *
        regroupedBlock X (q n) (l n) (j + 1) ω| ^ (2 + δ)) P
      have heq : (fun ω ↦ |(shiftedStdDev X P (q n) (Δ n))⁻¹ *
            regroupedBlock X (q n) (l n) (j + 1) ω| ^ (2 + δ)) =
          fun ω ↦ (shiftedStdDev X P (q n) (Δ n) ^ (2 + δ))⁻¹ *
            |regroupedBlock X (q n) (l n) (j + 1) ω| ^ (2 + δ) := funext fun ω ↦ by
        rw [abs_mul, abs_inv, abs_of_nonneg (shiftedStdDev_nonneg X P (q n) (Δ n)),
          Real.mul_rpow (inv_nonneg.mpr (shiftedStdDev_nonneg X P (q n) (Δ n))) (abs_nonneg _),
          Real.inv_rpow (shiftedStdDev_nonneg X P (q n) (Δ n))]
      rw [heq]
      exact (integrable_abs_rpow_of_memLp hδ (hblock_Lp n j)).const_mul _
  have hZ_lyap : Tendsto (fun n ↦ ∑ j ∈ Finset.range (m n), ∫ ω, |Z n j ω| ^ (2 + δ) ∂(P_row n))
      atTop (𝓝 0) := by
    refine (condHc_iff.mp hHc).congr fun n ↦ ?_
    rw [← sum_range_succ_eq_sum_Icc, Finset.mul_sum]
    refine Finset.sum_congr rfl fun j hj ↦ ?_
    have hjm : j < m n := Finset.mem_range.mp hj
    have hid := (identDistrib_indepBlockCoord hL2 q l m n hjm).comp
      (u := fun x : ℝ ↦ |(shiftedStdDev X P (q n) (Δ n))⁻¹ * x| ^ (2 + δ))
      (((continuous_abs.comp (continuous_const.mul continuous_id)).rpow_const
        fun _ ↦ Or.inr (by linarith)).measurable)
    symm
    change (∫ ω, ((fun x : ℝ ↦ |(shiftedStdDev X P (q n) (Δ n))⁻¹ * x| ^ (2 + δ)) ∘
      indepBlockCoord m n j) ω ∂(P_row n)) = _
    rw [hid.integral_eq]
    dsimp only [Function.comp_def]
    have heq : (fun ω ↦ |(shiftedStdDev X P (q n) (Δ n))⁻¹ *
          regroupedBlock X (q n) (l n) (j + 1) ω| ^ (2 + δ)) =
        fun ω ↦ (shiftedStdDev X P (q n) (Δ n) ^ (2 + δ))⁻¹ *
          |regroupedBlock X (q n) (l n) (j + 1) ω| ^ (2 + δ) := funext fun ω ↦ by
      rw [abs_mul, abs_inv, abs_of_nonneg (shiftedStdDev_nonneg X P (q n) (Δ n)),
        Real.mul_rpow (inv_nonneg.mpr (shiftedStdDev_nonneg X P (q n) (Δ n))) (abs_nonneg _),
        Real.inv_rpow (shiftedStdDev_nonneg X P (q n) (Δ n))]
    rw [heq, integral_const_mul]
  have hZ_mean : ∀ n, ∀ j < m n, ∫ ω, Z n j ω ∂(P_row n) = 0 := fun n j hj ↦ by
    dsimp only [Z]
    rw [integral_const_mul, integral_indepBlockCoord_eq_zero hcent hL2 q l m n hj, mul_zero]
  have hZ_var : Tendsto (fun n ↦ ∑ j ∈ Finset.range (m n), ∫ ω, (Z n j ω) ^ 2 ∂(P_row n))
      atTop (𝓝 ((1 : ℝ≥0) : ℝ)) := by
    have hdiv := (condHa_iff_tendsto_regroupedTotalVar_div hdecomp.eventually_l_pos).mp hHa
    refine (by simpa using hdiv : Tendsto _ atTop (𝓝 ((1 : ℝ≥0) : ℝ))).congr fun n ↦ ?_
    rw [regroupedTotalVar_def, ← sum_range_succ_eq_sum_Icc, Finset.sum_div]
    refine Finset.sum_congr rfl fun j hj ↦ ?_
    dsimp only [Z]
    simp_rw [mul_pow, inv_pow, sq_shiftedStdDev, integral_const_mul]
    rw [integral_sq_indepBlockCoord hcent hL2 q l m n (Finset.mem_range.mp hj), inv_mul_eq_div]
  have hZ_clt := ProbabilityTheory.tendstoInDistribution_sum_of_lyapunov hδ hZ_meas hZ_int
    hZ_lyap (iIndepFun_indepBlockCoord_mul hL2 q l m _) hZ_mean hZ_var
    ⟨aemeasurable_id, Measure.map_id⟩
  refine MeasureTheory.TendstoInDistribution.of_tendsto_charFun
    (fun n ↦ (memLp_div_const (hL2.memLp_shiftedSum (q n) (Δ n)) _).aemeasurable)
    aemeasurable_id fun t ↦ ?_
  rw [Measure.map_id]
  have hrow_char : Tendsto (fun n ↦ MeasureTheory.charFun ((P_row n).map fun ω ↦
      ∑ j ∈ Finset.range (m n), Z n j ω) t) atTop
      (𝓝 (MeasureTheory.charFun (ProbabilityTheory.gaussianReal 0 1) t)) := by
    simpa [Measure.map_id] using hZ_clt.tendsto_charFun t
  have happrox := tendsto_norm_charFun_shiftedSum_sub_prod_scaledBlock hcent hL2 hassoc
    hdecomp hHa hHab t
  have hdiff : Tendsto (fun n ↦
      MeasureTheory.charFun
        (P.map fun ω ↦ shiftedSum X (q n) (Δ n) ω / shiftedStdDev X P (q n) (Δ n)) t -
      MeasureTheory.charFun ((P_row n).map fun ω ↦ ∑ j ∈ Finset.range (m n), Z n j ω) t)
      atTop (𝓝 0) := by
    rw [tendsto_zero_iff_norm_tendsto_zero]
    refine happrox.congr' ?_
    filter_upwards [hdecomp.eventually_l_pos] with n hln
    have hsum_eq : (fun ω ↦ ∑ j ∈ Finset.range (m n), Z n j ω) =
        fun ω ↦ (∑ j ∈ Finset.range (m n), indepBlockCoord m n j ω) /
          shiftedStdDev X P (q n) (Δ n) := by
      ext ω; dsimp only [Z]; rw [← Finset.mul_sum, div_eq_inv_mul]
    rw [hsum_eq,
      charFun_sum_indepBlockCoord_eq_prod_scaledBlock hL2 q l m hln
        (shiftedStdDev X P (q n) (Δ n)) t]
  simpa using hdiff.add hrow_char

/-- **Lyapunov central limit theorem for associated moving partial sums**: under `0 < δ`, finite
`(2 + δ)`-moments, `IsCenteredSeq`, `IsAssociatedSeq`, `IsBlockDecomp l m r`, `CondHa`, `CondHab`,
and `CondHc`, `movingSum X p n / movingStdDev X P p n` converges in distribution to
`gaussianReal 0 1`. -/
theorem tendstoInDistribution_movingSum_of_assoc_lyapunov
    {X : ℕ → Ω → ℝ} {p l m r : ℕ → ℕ} {δ : ℝ} (hδ : 0 < δ)
    (hLp : ∀ k, 1 ≤ k → MemLp (X k) (ENNReal.ofReal (2 + δ)) P)
    (hcent : IsCenteredSeq X P) (hassoc : IsAssociatedSeq X P)
    (hdecomp : IsBlockDecomp l m r)
    (hHa : CondHa X P p id l m) (hHab : CondHab X P p id l m) (hHc : CondHc X P p id l m δ) :
    MeasureTheory.TendstoInDistribution
      (fun n ω ↦ movingSum X p n ω / movingStdDev X P p n)
      atTop id (fun _ ↦ P) (ProbabilityTheory.gaussianReal 0 1) := by
  simpa only [movingSum_def, movingStdDev_eq_shiftedStdDev, id_eq] using
    tendstoInDistribution_shiftedSum_of_assoc_lyapunov hδ hLp hcent hassoc
      hdecomp.isWindowBlockDecomp hHa hHab hHc

private lemma tendstoInDistribution_indepBlockSum_iff_shiftedSum
    {X : ℕ → Ω → ℝ} {q Δ l m r : ℕ → ℕ}
    (hcent : IsCenteredSeq X P) (hL2 : IsL2Seq X P) (hassoc : IsAssociatedSeq X P)
    (hdecomp : IsWindowBlockDecomp Δ l m r)
    (hHa : CondHa X P q Δ l m) (hHab : CondHab X P q Δ l m)
    [∀ n, IsProbabilityMeasure (indepBlockMeasure X P q l m n)] :
    MeasureTheory.TendstoInDistribution
      (fun n ω ↦ ∑ j ∈ Finset.range (m n),
        (regroupedTotalStdDev X P (q n) (l n) (m n))⁻¹ * indepBlockCoord m n j ω)
      atTop id (indepBlockMeasure X P q l m) (ProbabilityTheory.gaussianReal 0 1) ↔
    MeasureTheory.TendstoInDistribution
      (fun n ω ↦ shiftedSum X (q n) (Δ n) ω / shiftedStdDev X P (q n) (Δ n))
      atTop id (fun _ ↦ P) (ProbabilityTheory.gaussianReal 0 1) := by
  let P_row : (n : ℕ) → Measure (IndepBlockSpace m n) := indepBlockMeasure X P q l m
  let Z : (n : ℕ) → ℕ → IndepBlockSpace m n → ℝ := fun n j ω ↦
    (regroupedTotalStdDev X P (q n) (l n) (m n))⁻¹ * indepBlockCoord m n j ω
  have hhl : ∀ᶠ n in atTop, 0 < l n := hdecomp.eventually_l_pos
  have hτ_pos : ∀ᶠ n in atTop, 0 < regroupedTotalVar X P (q n) (l n) (m n) :=
    hHa.eventually_regroupedTotalVar_pos hhl
  have hratio_var : Tendsto
      (fun n ↦ regroupedTotalVar X P (q n) (l n) (m n) / shiftedVar X P (q n) (Δ n))
      atTop (𝓝 1) := (condHa_iff_tendsto_regroupedTotalVar_div hhl).mp hHa
  have hratio_std : Tendsto
      (fun n ↦ regroupedTotalStdDev X P (q n) (l n) (m n) / shiftedStdDev X P (q n) (Δ n))
      atTop (𝓝 1) := by
    have hsqrt := (Real.continuous_sqrt.continuousAt.tendsto.comp hratio_var)
    rw [Function.comp_def, Real.sqrt_one] at hsqrt
    exact hsqrt.congr fun n ↦ by
      rw [Real.sqrt_div (regroupedTotalVar_nonneg _ _ _ _ _), regroupedTotalStdDev_def,
        shiftedStdDev_def]
  have hZ_mem : ∀ n, ∀ j < m n, MemLp (Z n j) 2 (P_row n) := fun n j hj ↦
    (memLp_indepBlockCoord hL2 q l m n hj).const_mul _
  have hZ_mean : ∀ n, ∀ j < m n, ∫ ω, Z n j ω ∂(P_row n) = 0 := fun n j hj ↦ by
    dsimp only [Z]
    rw [integral_const_mul, integral_indepBlockCoord_eq_zero hcent hL2 q l m n hj, mul_zero]
  have hZ_var_eq : ∀ {n : ℕ}, 0 < regroupedTotalVar X P (q n) (l n) (m n) →
      (∑ j ∈ Finset.range (m n), ∫ ω, (Z n j ω) ^ 2 ∂(P_row n)) = 1 := fun {n} hτn ↦ by
    have hterms : ∀ j ∈ Finset.range (m n),
        (∫ ω, (Z n j ω) ^ 2 ∂(P_row n)) =
          (regroupedTotalVar X P (q n) (l n) (m n))⁻¹ *
            regroupedBlockVar X P (q n) (l n) (j + 1) := fun j hj ↦ by
      dsimp only [Z]
      simp_rw [mul_pow, inv_pow, sq_regroupedTotalStdDev, integral_const_mul]
      rw [integral_sq_indepBlockCoord hcent hL2 q l m n (Finset.mem_range.mp hj)]
    rw [Finset.sum_congr rfl hterms, ← Finset.mul_sum, sum_range_succ_eq_sum_Icc,
      ← regroupedTotalVar_def, inv_mul_cancel₀ hτn.ne']
  rw [MeasureTheory.tendstoInDistribution_iff_tendsto_charFun
      (fun n ↦ Finset.aemeasurable_fun_sum _ fun j hj ↦
        (hZ_mem n j (Finset.mem_range.mp hj)).aemeasurable) aemeasurable_id,
    MeasureTheory.tendstoInDistribution_iff_tendsto_charFun
      (fun n ↦ (memLp_div_const (hL2.memLp_shiftedSum (q n) (Δ n)) _).aemeasurable)
      aemeasurable_id]
  suffices hchar_diff : ∀ t : ℝ, Tendsto (fun n ↦
      MeasureTheory.charFun
        (P.map fun ω ↦ shiftedSum X (q n) (Δ n) ω / shiftedStdDev X P (q n) (Δ n)) t -
      MeasureTheory.charFun ((P_row n).map fun ω ↦ ∑ j ∈ Finset.range (m n), Z n j ω) t)
      atTop (𝓝 0) by
    exact ⟨fun hrow t ↦ by simpa using (hchar_diff t).add (hrow t),
      fun hwin t ↦ by simpa using (hwin t).sub (hchar_diff t)⟩
  intro t
  rw [tendsto_zero_iff_norm_tendsto_zero]
  have hbridge1 : Tendsto (fun n ↦
      ‖MeasureTheory.charFun
          (P.map fun ω ↦ shiftedSum X (q n) (Δ n) ω / shiftedStdDev X P (q n) (Δ n)) t -
        MeasureTheory.charFun ((P_row n).map fun ω ↦
          (∑ j ∈ Finset.range (m n), indepBlockCoord m n j ω) /
            shiftedStdDev X P (q n) (Δ n)) t‖) atTop (𝓝 0) := by
    refine (tendsto_norm_charFun_shiftedSum_sub_prod_scaledBlock hcent hL2 hassoc
      hdecomp hHa hHab t).congr' ?_
    filter_upwards [hhl] with n hln
    rw [charFun_sum_indepBlockCoord_eq_prod_scaledBlock hL2 q l m hln
      (shiftedStdDev X P (q n) (Δ n)) t]
  have hbridge2 : Tendsto (fun n ↦
      ‖MeasureTheory.charFun ((P_row n).map fun ω ↦
          (∑ j ∈ Finset.range (m n), indepBlockCoord m n j ω) /
            shiftedStdDev X P (q n) (Δ n)) t -
        MeasureTheory.charFun ((P_row n).map fun ω ↦ ∑ j ∈ Finset.range (m n), Z n j ω) t‖)
      atTop (𝓝 0) := by
    have hscale_diff : Tendsto (fun n ↦
        |t| * |regroupedTotalStdDev X P (q n) (l n) (m n) /
          shiftedStdDev X P (q n) (Δ n) - 1|) atTop (𝓝 0) := by
      have hsub0 := hratio_std.sub tendsto_const_nhds (b := (1 : ℝ))
      rw [sub_self] at hsub0
      simpa using (continuous_abs.continuousAt.tendsto.comp hsub0).const_mul |t|
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hscale_diff
      (.of_forall fun _ ↦ norm_nonneg _) ?_
    filter_upwards [hτ_pos] with n hτn
    have hτ_std_pos : 0 < regroupedTotalStdDev X P (q n) (l n) (m n) := by
      rw [regroupedTotalStdDev_def]; exact Real.sqrt_pos.mpr hτn
    let W : IndepBlockSpace m n → ℝ := fun ω ↦ ∑ j ∈ Finset.range (m n), Z n j ω
    have hW_mem : MemLp W 2 (P_row n) :=
      memLp_finsetSum _ fun j hj ↦ hZ_mem n j (Finset.mem_range.mp hj)
    have hW_sq : (∫ ω, W ω ^ 2 ∂(P_row n)) = 1 := by
      have hW_var : ProbabilityTheory.variance W (P_row n) =
          ∑ j ∈ Finset.range (m n), ProbabilityTheory.variance (Z n j) (P_row n) := by
        have hfn : W = ∑ j ∈ Finset.range (m n), Z n j := by ext ω; simp [W]
        rw [hfn, ProbabilityTheory.IndepFun.variance_sum
          (fun j hj ↦ hZ_mem n j (Finset.mem_range.mp hj))]
        exact fun i hi j hj hij ↦ (iIndepFun_indepBlockCoord_mul hL2 q l m
          (fun n ↦ (regroupedTotalStdDev X P (q n) (l n) (m n))⁻¹) n).indepFun
          (i := ⟨i, hi⟩) (j := ⟨j, hj⟩) (Subtype.coe_ne_coe.mp hij)
      have hW_mean : ∫ ω, W ω ∂(P_row n) = 0 := by
        dsimp only [W]
        rw [integral_finsetSum _ fun j hj ↦
          (hZ_mem n j (Finset.mem_range.mp hj)).integrable one_le_two]
        exact Finset.sum_eq_zero fun j hj ↦ hZ_mean n j (Finset.mem_range.mp hj)
      have hZ_var_j : ∀ j ∈ Finset.range (m n),
          ProbabilityTheory.variance (Z n j) (P_row n) = ∫ ω, (Z n j ω) ^ 2 ∂(P_row n) :=
        fun j hj ↦ by
          rw [ProbabilityTheory.variance_eq_sub (hZ_mem n j (Finset.mem_range.mp hj)),
            hZ_mean n j (Finset.mem_range.mp hj)]; simp
      have hW_var_sq : ProbabilityTheory.variance W (P_row n) = ∫ ω, W ω ^ 2 ∂(P_row n) := by
        rw [ProbabilityTheory.variance_eq_sub hW_mem, hW_mean]; simp
      rw [← hW_var_sq, hW_var, Finset.sum_congr rfl hZ_var_j, hZ_var_eq hτn]
    let c : ℝ := regroupedTotalStdDev X P (q n) (l n) (m n) / shiftedStdDev X P (q n) (Δ n)
    have hU_eq : (fun ω ↦ (∑ j ∈ Finset.range (m n), indepBlockCoord m n j ω) /
          shiftedStdDev X P (q n) (Δ n)) = fun ω ↦ c * W ω := by
      ext ω; dsimp only [c, W, Z]; rw [← Finset.mul_sum]; field_simp [hτ_std_pos.ne']
    rw [hU_eq]
    refine (norm_charFun_map_sub_le_abs_mul_sqrt_integral_sq (hW_mem.const_mul c) hW_mem t).trans ?_
    have hint_eq : (∫ ω, (c * W ω - W ω) ^ 2 ∂(P_row n)) = (c - 1) ^ 2 := by
      rw [show (fun ω ↦ (c * W ω - W ω) ^ 2) = fun ω ↦ (c - 1) ^ 2 * W ω ^ 2 by ext; ring,
        integral_const_mul, hW_sq, mul_one]
    rw [hint_eq, Real.sqrt_sq_eq_abs]
  have hsum := hbridge1.add hbridge2
  rw [add_zero] at hsum
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hsum
    (fun _ ↦ norm_nonneg _) fun n ↦ norm_sub_le_norm_sub_add_norm_sub _ _ _

/-- **Feller–Lévy–Lindeberg equivalence for associated partial sums on general windows `(q, Δ)`**:
under `IsCenteredSeq`, `IsL2Seq`, `IsAssociatedSeq`, `IsWindowBlockDecomp Δ l m r`, `CondHa`, and
`CondHab`, the normalized window sum converges in distribution to `gaussianReal 0 1` together with
`maxRegroupedStdRatio → 0` if and only if `IsRegroupedLindeberg X P q Δ l m` holds. -/
theorem tendstoInDistribution_shiftedSum_and_maxRegroupedStdRatio_iff
    {X : ℕ → Ω → ℝ} {q Δ l m r : ℕ → ℕ}
    (hcent : IsCenteredSeq X P) (hL2 : IsL2Seq X P) (hassoc : IsAssociatedSeq X P)
    (hdecomp : IsWindowBlockDecomp Δ l m r)
    (hHa : CondHa X P q Δ l m) (hHab : CondHab X P q Δ l m) :
    (MeasureTheory.TendstoInDistribution
        (fun n ω ↦ shiftedSum X (q n) (Δ n) ω / shiftedStdDev X P (q n) (Δ n))
        atTop id (fun _ ↦ P) (ProbabilityTheory.gaussianReal 0 1) ∧
      Tendsto (fun n ↦ maxRegroupedStdRatio X P (q n) (l n) (m n)) atTop (𝓝 0)) ↔
    IsRegroupedLindeberg X P q Δ l m := by
  let P_row : (n : ℕ) → Measure (IndepBlockSpace m n) := indepBlockMeasure X P q l m
  let _ : ∀ n, IsProbabilityMeasure (P_row n) := isProbabilityMeasure_indepBlockMeasure hL2 q l m
  let Z : (n : ℕ) → ℕ → IndepBlockSpace m n → ℝ := fun n j ω ↦
    (regroupedTotalStdDev X P (q n) (l n) (m n))⁻¹ * indepBlockCoord m n j ω
  have hhl : ∀ᶠ n in atTop, 0 < l n := hdecomp.eventually_l_pos
  have hτ_pos : ∀ᶠ n in atTop, 0 < regroupedTotalVar X P (q n) (l n) (m n) :=
    hHa.eventually_regroupedTotalVar_pos hhl
  have hs_pos : ∀ᶠ n in atTop, 0 < shiftedVar X P (q n) (Δ n) := hHa.eventually_shiftedVar_pos
  have hratio_var : Tendsto
      (fun n ↦ regroupedTotalVar X P (q n) (l n) (m n) / shiftedVar X P (q n) (Δ n))
      atTop (𝓝 1) := (condHa_iff_tendsto_regroupedTotalVar_div hhl).mp hHa
  have hZ_mem : ∀ n, ∀ j < m n, MemLp (Z n j) 2 (P_row n) := fun n j hj ↦
    (memLp_indepBlockCoord hL2 q l m n hj).const_mul _
  have hZ_mean : ∀ n, ∀ j < m n, ∫ ω, Z n j ω ∂(P_row n) = 0 := fun n j hj ↦ by
    dsimp only [Z]
    rw [integral_const_mul, integral_indepBlockCoord_eq_zero hcent hL2 q l m n hj, mul_zero]
  have hZ_var_eq : ∀ {n : ℕ}, 0 < regroupedTotalVar X P (q n) (l n) (m n) →
      (∑ j ∈ Finset.range (m n), ∫ ω, (Z n j ω) ^ 2 ∂(P_row n)) = 1 := fun {n} hτn ↦ by
    have hterms : ∀ j ∈ Finset.range (m n),
        (∫ ω, (Z n j ω) ^ 2 ∂(P_row n)) =
          (regroupedTotalVar X P (q n) (l n) (m n))⁻¹ *
            regroupedBlockVar X P (q n) (l n) (j + 1) := fun j hj ↦ by
      dsimp only [Z]
      simp_rw [mul_pow, inv_pow, sq_regroupedTotalStdDev, integral_const_mul]
      rw [integral_sq_indepBlockCoord hcent hL2 q l m n (Finset.mem_range.mp hj)]
    rw [Finset.sum_congr rfl hterms, ← Finset.mul_sum, sum_range_succ_eq_sum_Icc,
      ← regroupedTotalVar_def, inv_mul_cancel₀ hτn.ne']
  have hZ_var : Tendsto (fun n ↦ ∑ j ∈ Finset.range (m n), ∫ ω, (Z n j ω) ^ 2 ∂(P_row n))
      atTop (𝓝 ((1 : ℝ≥0) : ℝ)) :=
    tendsto_const_nhds.congr' (hτ_pos.mono fun n hτn ↦ (hZ_var_eq hτn).symm)
  have hfll := ProbabilityTheory.isLindebergArray_iff_tendsto_max_sq_and_tendstoInDistribution_sum
    hZ_mem (iIndepFun_indepBlockCoord_mul hL2 q l m _) hZ_mean hZ_var
    ⟨aemeasurable_id, Measure.map_id⟩
  have hmax_iff : Tendsto
        (fun n ↦ (Finset.range (m n)).fold max (0 : ℝ) fun j ↦ ∫ ω, (Z n j ω) ^ 2 ∂(P_row n))
        atTop (𝓝 0) ↔
      Tendsto (fun n ↦ maxRegroupedStdRatio X P (q n) (l n) (m n)) atTop (𝓝 0) := by
    have hfold_eq : ∀ n,
        ((Finset.range (m n)).fold max (0 : ℝ) fun j ↦ ∫ ω, (Z n j ω) ^ 2 ∂(P_row n)) =
          (maxRegroupedStdRatio X P (q n) (l n) (m n)) ^ 2 := fun n ↦ by
      have hterm : ∀ j ∈ Finset.range (m n),
          (∫ ω, (Z n j ω) ^ 2 ∂(P_row n)) =
            (√(regroupedBlockVar X P (q n) (l n) (j + 1)) /
              regroupedTotalStdDev X P (q n) (l n) (m n)) ^ 2 := fun j hj ↦ by
        dsimp only [Z]
        simp_rw [mul_pow, inv_pow, sq_regroupedTotalStdDev, integral_const_mul]
        rw [integral_sq_indepBlockCoord hcent hL2 q l m n (Finset.mem_range.mp hj),
          div_pow, Real.sq_sqrt (regroupedBlockVar_nonneg X P (q n) (l n) (j + 1)),
          sq_regroupedTotalStdDev, inv_mul_eq_div]
      rw [Finset.fold_congr hterm, fold_max_range_succ_eq_Icc (m n) (fun j ↦
          (√(regroupedBlockVar X P (q n) (l n) j) /
            regroupedTotalStdDev X P (q n) (l n) (m n)) ^ 2),
        fold_max_zero_sq _ fun j _ ↦
          div_nonneg (Real.sqrt_nonneg _) (regroupedTotalStdDev_nonneg _ _ _ _ _),
        ← maxRegroupedStdRatio_def]
    simp_rw [hfold_eq]
    refine ⟨fun hsq ↦ ?_, fun hb ↦ by simpa using hb.pow 2⟩
    have hsqrt := Real.continuous_sqrt.continuousAt.tendsto.comp hsq
    rw [Real.sqrt_zero] at hsqrt
    exact hsqrt.congr fun n ↦ Real.sqrt_sq (by
      rw [maxRegroupedStdRatio_def]; exact fold_max_zero_nonneg _ _)
  have hdist_iff := tendstoInDistribution_indepBlockSum_iff_shiftedSum hcent hL2 hassoc hdecomp
    hHa hHab
  have hlind_iff : ProbabilityTheory.IsLindebergArray Z m P_row ↔
      IsRegroupedLindeberg X P q Δ l m := by
    rw [ProbabilityTheory.isLindebergArray_iff_ge, isRegroupedLindeberg_iff]
    have hterm_eq : ∀ (ε : ℝ) {n : ℕ}, 0 < regroupedTotalVar X P (q n) (l n) (m n) →
        (∑ j ∈ Finset.range (m n), ∫ ω in {ω | ε ≤ |Z n j ω|}, (Z n j ω) ^ 2 ∂(P_row n)) =
          (regroupedTotalVar X P (q n) (l n) (m n))⁻¹ * ∑ j ∈ Finset.Icc 1 (m n),
            ∫ ω in {ω | ε * regroupedTotalStdDev X P (q n) (l n) (m n) ≤
              |regroupedBlock X (q n) (l n) j ω|},
              |regroupedBlock X (q n) (l n) j ω| ^ 2 ∂P := fun ε {n} hτn ↦ by
      have hτ_std : 0 < regroupedTotalStdDev X P (q n) (l n) (m n) := by
        rw [regroupedTotalStdDev_def]; exact Real.sqrt_pos.mpr hτn
      rw [← sum_range_succ_eq_sum_Icc, Finset.mul_sum]
      refine Finset.sum_congr rfl fun j hj ↦ ?_
      have hjm : j < m n := Finset.mem_range.mp hj
      have hid := identDistrib_indepBlockCoord hL2 q l m n hjm
      have hset : {ω : IndepBlockSpace m n | ε ≤ |Z n j ω|} =
          {ω | ε * regroupedTotalStdDev X P (q n) (l n) (m n) ≤ |indepBlockCoord m n j ω|} := by
        ext ω; dsimp only [Z]
        rw [Set.mem_ofPred_eq, Set.mem_ofPred_eq, abs_mul, abs_inv,
          abs_of_pos hτ_std, inv_mul_eq_div, le_div_iff₀ hτ_std]
      have hfun : (fun ω ↦ (Z n j ω) ^ 2) = fun ω ↦
          (regroupedTotalVar X P (q n) (l n) (m n))⁻¹ * (indepBlockCoord m n j ω) ^ 2 := by
        ext ω; dsimp only [Z]; rw [mul_pow, inv_pow, sq_regroupedTotalStdDev]
      rw [hset, hfun, integral_const_mul]
      congr 1
      exact setIntegral_sq_abs_ge_of_identDistrib hid
        (ε * regroupedTotalStdDev X P (q n) (l n) (m n))
    refine ⟨fun ⟨_, hge⟩ ε hε ↦ ?_, fun hreg ↦ ⟨hZ_mem, fun ε hε ↦ ?_⟩⟩
    · have hinv : Tendsto
          (fun n ↦ (regroupedTotalVar X P (q n) (l n) (m n) / shiftedVar X P (q n) (Δ n)) *
            ∑ j ∈ Finset.range (m n), ∫ ω in {ω | ε ≤ |Z n j ω|}, (Z n j ω) ^ 2 ∂(P_row n))
          atTop (𝓝 0) := by simpa using hratio_var.mul (hge ε hε)
      refine hinv.congr' ?_
      filter_upwards [hτ_pos] with n hτn
      rw [hterm_eq ε hτn, ← mul_assoc, div_eq_mul_inv,
        mul_assoc _ _ (regroupedTotalVar _ _ _ _ _)⁻¹,
        mul_comm (shiftedVar _ _ _ _)⁻¹, ← mul_assoc, mul_inv_cancel₀ hτn.ne', one_mul]
    · have hmul : Tendsto
          (fun n ↦ (regroupedTotalVar X P (q n) (l n) (m n) / shiftedVar X P (q n) (Δ n))⁻¹ *
            ((shiftedVar X P (q n) (Δ n))⁻¹ * ∑ j ∈ Finset.Icc 1 (m n),
              ∫ ω in {ω | ε * regroupedTotalStdDev X P (q n) (l n) (m n) ≤
                |regroupedBlock X (q n) (l n) j ω|},
                |regroupedBlock X (q n) (l n) j ω| ^ 2 ∂P)) atTop (𝓝 0) := by
        simpa using (hratio_var.inv₀ one_ne_zero).mul (hreg ε hε)
      refine hmul.congr' ?_
      filter_upwards [hτ_pos, hs_pos] with n hτn hsn
      rw [hterm_eq ε hτn, inv_div, ← mul_assoc]
      congr 1; field_simp [hτn.ne', hsn.ne']
  rw [← hlind_iff, hfll, hmax_iff, hdist_iff, and_comm]

/-- **Feller–Lévy–Lindeberg equivalence for associated moving partial sums**: under
`IsCenteredSeq`, `IsL2Seq`, `IsAssociatedSeq`, `IsBlockDecomp l m r`, `CondHa`, and `CondHab`,
`movingSum / movingStdDev →ᵈ gaussianReal 0 1` together with `maxRegroupedStdRatio → 0` holds if
and only if `IsRegroupedLindeberg X P p id l m` holds. -/
theorem tendstoInDistribution_movingSum_and_maxRegroupedStdRatio_iff
    {X : ℕ → Ω → ℝ} {p l m r : ℕ → ℕ}
    (hcent : IsCenteredSeq X P) (hL2 : IsL2Seq X P) (hassoc : IsAssociatedSeq X P)
    (hdecomp : IsBlockDecomp l m r)
    (hHa : CondHa X P p id l m) (hHab : CondHab X P p id l m) :
    (MeasureTheory.TendstoInDistribution
        (fun n ω ↦ movingSum X p n ω / movingStdDev X P p n)
        atTop id (fun _ ↦ P) (ProbabilityTheory.gaussianReal 0 1) ∧
      Tendsto (fun n ↦ maxRegroupedStdRatio X P (p n) (l n) (m n)) atTop (𝓝 0)) ↔
    IsRegroupedLindeberg X P p id l m := by
  simpa only [movingSum_def, movingStdDev_eq_shiftedStdDev, id_eq] using
    tendstoInDistribution_shiftedSum_and_maxRegroupedStdRatio_iff hcent hL2 hassoc
      hdecomp.isWindowBlockDecomp hHa hHab

end RegroupedCLT

end Papers.arxiv_2108_10906


