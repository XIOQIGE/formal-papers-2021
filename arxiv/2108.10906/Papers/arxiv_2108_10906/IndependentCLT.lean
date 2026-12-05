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

public import Papers.arxiv_2108_10906.Defs

import PaperLib.Probability.CentralLimitTheorem.FellerNecessity
import PaperLib.Probability.CentralLimitTheorem.PolyaSlutsky
import Mathlib.MeasureTheory.Measure.LevyConvergence
import Mathlib.Probability.Independence.CharacteristicFunction
import TauCeti.Probability.Independence.DisjointBlocks
import TauCeti.Probability.Independence.InfinitePi

/-!
# Central Limit Theorems for Independent Moving Partial Sums and Non-Stationary Invariance

Formalization of the moving-window central limit theorems for independent sequences and arrays,
full-to-moving Lindeberg and Lyapunov transfer, the diagonalization threshold lemma, the
finite-dimensional non-stationary invariance principle, and a concrete non-stationary witness in
standard Lean axioms:

1. **Moving Feller–Lévy–Lindeberg equivalence**: general window `(q, Δ)` and moving `(p, n)`
   equivalences between uniform coordinate variance negligibility together with standard normal
   weak convergence and the moving Lindeberg condition.
2. **Moving Lyapunov central limit theorems**: sequence and triangular-array moving-window
   Lyapunov criteria yielding distributional convergence to `ProbabilityTheory.gaussianReal 0 1`.
3. **Full-to-moving transfer and diagonalization**: dominance of `partialStdDev` over
   `shiftedStdDev` / `movingStdDev` transfers full-sequence Lindeberg and Lyapunov conditions to
   moving windows, accompanied by the sequence diagonalization lemma `ε_n → 0` with
   `ε_n^{-2} g(ε_n, n) → 0`.
4. **Independent non-stationary invariance principle and witness**: constant-variance `(H0)`
   profile specialization, finite-dimensional convergence of `partialSumProcess` to a time-changed
   Wiener process `W(a(t))`, and the concrete non-stationary product Rademacher sequence
   `X_k(ω) = k ω_k` with nonlinear variance profile `a(t) = t^3`.

## Main declarations

* `Papers.arxiv_2108_10906.tendsto_shiftedMaxVarRatio_and_shiftedSum_iff_shiftedLindeberg`,
  `Papers.arxiv_2108_10906.tendsto_movingMaxVarRatio_and_movingSum_iff`
* `Papers.arxiv_2108_10906.tendstoInDistribution_movingSum_of_lyapunov`,
  `Papers.arxiv_2108_10906.tendstoInDistribution_movingArraySum_of_lyapunov`
* `Papers.arxiv_2108_10906.tendsto_shiftedLindeberg_of_isFullLindeberg`,
  `Papers.arxiv_2108_10906.tendsto_movingLindebergRatio_of_isFullLindeberg`,
  `Papers.arxiv_2108_10906.tendsto_movingLyapunovRatio_of_full`,
  `Papers.arxiv_2108_10906.exists_tendsto_zero_and_zpow_neg_two_mul_tendsto_zero`
* `Papers.arxiv_2108_10906.hasVarianceProfile_id_of_const_termSecondMoment`,
  `Papers.arxiv_2108_10906.tendstoFDDTimeChangedWiener_of_indep_lindeberg`
* `Papers.arxiv_2108_10906.rademacherInfinitePi`,
  `Papers.arxiv_2108_10906.weightedRademacherSeq`,
  `Papers.arxiv_2108_10906.nonstationary_indep_moving_and_invariance_witness`

## Source correspondence

* `main.tex` (`arXiv:2108.10906v1`):
  * Section 2.1, Theorem 1 (``), Remark (`main.tex:249`), and Theorem 2
    (``): `tendstoInDistribution_movingSum_of_lyapunov`,
    `tendstoInDistribution_movingArraySum_of_lyapunov`,
    `tendsto_shiftedMaxVarRatio_and_shiftedSum_iff_shiftedLindeberg`,
    `tendsto_movingMaxVarRatio_and_movingSum_iff`.
  * Section 2.1, Remark `(R1)` (``): `tendsto_shiftedLindeberg_of_isFullLindeberg`,
    `tendsto_movingLindebergRatio_of_isFullLindeberg`, `tendsto_movingLyapunovRatio_of_full`.
  * Section 2.2, step process (``), Hypotheses `(H0)`–`(H1)`, and Theorem 3
    (``): `hasVarianceProfile_id_of_const_termSecondMoment`,
    `tendstoFDDTimeChangedWiener_of_indep_lindeberg`,
    `nonstationary_indep_moving_and_invariance_witness`.
  * Section 6 (Appendix, ``, ``):
    `exists_tendsto_zero_and_zpow_neg_two_mul_tendsto_zero`.

## Formalization Notes

None for the independent moving-window and non-stationary invariance results in this module; see
`README.md#formalization-notes` for full paper-level details.
-/

public section

noncomputable section

open Filter MeasureTheory ProbabilityTheory Set WithLp
open scoped ENNReal NNReal RealInnerProductSpace Topology

namespace Papers.arxiv_2108_10906

/-! ### 1. General window `(q, Δ)` and moving `(p, n)` Feller–Lévy–Lindeberg equivalences -/

section MovingFellerLindeberg

variable {Ω : Type*} [MeasurableSpace Ω]

private lemma one_le_of_mem_Ioc_window {q m k : ℕ} (hk : k ∈ Finset.Ioc q (q + m)) : 1 ≤ k := by
  simp only [Finset.mem_Ioc] at hk; omega

private lemma sum_range_eq_sum_Ioc {β : Type*} [AddCommMonoid β] (q m : ℕ) (f : ℕ → β) :
    ∑ j ∈ Finset.range m, f (q + 1 + j) = ∑ k ∈ Finset.Ioc q (q + m), f k := by
  refine Finset.sum_bij (fun j _ ↦ q + 1 + j) ?_ (fun _ _ _ _ h ↦ by omega) ?_ (fun _ _ ↦ rfl)
  · intro j hj; simp only [Finset.mem_range, Finset.mem_Ioc] at hj ⊢; omega
  · intro k hk; simp only [Finset.mem_Ioc] at hk
    exact ⟨k - (q + 1), Finset.mem_range.mpr (by omega), by omega⟩

private lemma fold_max_range_eq_fold_max_Ioc (q m : ℕ) (f : ℕ → ℝ) :
    (Finset.range m).fold max (0 : ℝ) (fun j ↦ f (q + 1 + j)) =
      (Finset.Ioc q (q + m)).fold max (0 : ℝ) f := by
  have himg : (Finset.range m).image (fun j ↦ q + 1 + j) = Finset.Ioc q (q + m) := by
    ext k; simp only [Finset.mem_image, Finset.mem_range, Finset.mem_Ioc]
    exact ⟨by rintro ⟨j, hj, rfl⟩; omega, fun hk ↦ ⟨k - (q + 1), by omega, by omega⟩⟩
  rw [← himg, Finset.fold_image (fun a _ b _ (h : q + 1 + a = q + 1 + b) ↦ by omega)]; rfl

private def shiftedNormArray (X : ℕ → Ω → ℝ) (P : Measure Ω) (q Δ : ℕ → ℕ)
    (n j : ℕ) (ω : Ω) : ℝ :=
  if 0 < shiftedStdDev X P (q n) (Δ n) ∧ j < Δ n then
    X (q n + 1 + j) ω / shiftedStdDev X P (q n) (Δ n)
  else 0

private lemma shiftedNormArray_of_pos {X : ℕ → Ω → ℝ} {P : Measure Ω} {q Δ : ℕ → ℕ}
    {n j : ℕ} (hs : 0 < shiftedStdDev X P (q n) (Δ n)) (hj : j < Δ n) (ω : Ω) :
    shiftedNormArray X P q Δ n j ω = X (q n + 1 + j) ω / shiftedStdDev X P (q n) (Δ n) :=
  ite_eq_left ⟨hs, hj⟩

private lemma memLp_shiftedNormArray {X : ℕ → Ω → ℝ} {P : Measure Ω} (hL2 : IsL2Seq X P)
    (q Δ : ℕ → ℕ) (n j : ℕ) : MemLp (shiftedNormArray X P q Δ n j) 2 P := by
  by_cases h : 0 < shiftedStdDev X P (q n) (Δ n) ∧ j < Δ n
  · rw [show shiftedNormArray X P q Δ n j =
      fun ω ↦ (shiftedStdDev X P (q n) (Δ n))⁻¹ * X (q n + 1 + j) ω by
        ext ω; rw [shiftedNormArray, ite_eq_left h, div_eq_inv_mul]]
    exact (hL2.memLp (by omega)).const_mul _
  · rw [show shiftedNormArray X P q Δ n j = 0 from funext fun _ ↦ ite_eq_right h]
    exact MemLp.zero

private lemma iIndepFun_shiftedNormArray {X : ℕ → Ω → ℝ} {P : Measure Ω}
    (hind : IsIndepSeq X P) (q Δ : ℕ → ℕ) (n : ℕ) :
    iIndepFun ((Finset.range (Δ n)).restrict (shiftedNormArray X P q Δ n)) P := by
  let g : Finset.range (Δ n) → ℕ := fun j ↦ q n + j.1
  have hg : Function.Injective g := fun a b hab ↦ Subtype.ext (by dsimp [g] at hab; omega)
  have hpre := (isIndepSeq_iff.mp hind).precomp hg
  by_cases hs : 0 < shiftedStdDev X P (q n) (Δ n)
  · refine (hpre.comp (fun _ (x : ℝ) ↦ x / shiftedStdDev X P (q n) (Δ n))
      (fun _ ↦ by fun_prop)).congr fun j ↦ .of_forall fun ω ↦ ?_
    change X (q n + j.1 + 1) ω / shiftedStdDev X P (q n) (Δ n) =
      shiftedNormArray X P q Δ n j.1 ω
    rw [shiftedNormArray_of_pos hs (Finset.mem_range.mp j.2)]; congr 2; omega
  · refine (hpre.comp (fun _ (_ : ℝ) ↦ (0 : ℝ)) (fun _ ↦ measurable_const)).congr
      fun j ↦ .of_forall fun ω ↦ ?_
    change (0 : ℝ) = shiftedNormArray X P q Δ n j.1 ω
    symm; exact ite_eq_right fun h ↦ hs h.1

private lemma integral_shiftedNormArray_eq_zero {X : ℕ → Ω → ℝ} {P : Measure Ω}
    (hcent : IsCenteredSeq X P) (q Δ : ℕ → ℕ) (n j : ℕ) :
    ∫ ω, shiftedNormArray X P q Δ n j ω ∂P = 0 := by
  by_cases h : 0 < shiftedStdDev X P (q n) (Δ n) ∧ j < Δ n
  · rw [show shiftedNormArray X P q Δ n j =
      fun ω ↦ (shiftedStdDev X P (q n) (Δ n))⁻¹ * X (q n + 1 + j) ω by
        ext ω; rw [shiftedNormArray, ite_eq_left h, div_eq_inv_mul],
      integral_const_mul, hcent.integral_eq_zero (by omega), mul_zero]
  · rw [show shiftedNormArray X P q Δ n j = fun _ ↦ 0 from funext fun _ ↦ ite_eq_right h,
      integral_zero]

private lemma integral_sq_shiftedNormArray_of_pos {X : ℕ → Ω → ℝ} {P : Measure Ω}
    {q Δ : ℕ → ℕ} {n j : ℕ} (hs : 0 < shiftedStdDev X P (q n) (Δ n)) (hj : j < Δ n) :
    ∫ ω, shiftedNormArray X P q Δ n j ω ^ 2 ∂P =
      termSecondMoment X P (q n + 1 + j) / shiftedVar X P (q n) (Δ n) := by
  rw [show (fun ω ↦ shiftedNormArray X P q Δ n j ω ^ 2) =
      fun ω ↦ (shiftedVar X P (q n) (Δ n))⁻¹ * (X (q n + 1 + j) ω) ^ 2 by
        ext ω; rw [shiftedNormArray_of_pos hs hj, div_pow, sq_shiftedStdDev, div_eq_inv_mul],
    integral_const_mul, ← termSecondMoment_def, inv_mul_eq_div]

private lemma setIntegral_sq_shiftedNormArray_of_pos {X : ℕ → Ω → ℝ} {P : Measure Ω}
    {q Δ : ℕ → ℕ} {n j : ℕ} (hs : 0 < shiftedStdDev X P (q n) (Δ n)) (hj : j < Δ n) (ε : ℝ) :
    ∫ ω in {ω | ε ≤ |shiftedNormArray X P q Δ n j ω|},
        shiftedNormArray X P q Δ n j ω ^ 2 ∂P =
      (shiftedVar X P (q n) (Δ n))⁻¹ *
        ∫ ω in {ω | ε * shiftedStdDev X P (q n) (Δ n) ≤ |X (q n + 1 + j) ω|},
          (X (q n + 1 + j) ω) ^ 2 ∂P := by
  have hset : {ω | ε ≤ |shiftedNormArray X P q Δ n j ω|} =
      {ω | ε * shiftedStdDev X P (q n) (Δ n) ≤ |X (q n + 1 + j) ω|} := by
    ext ω; simp only [Set.mem_ofPred_eq, shiftedNormArray_of_pos hs hj, abs_div, abs_of_pos hs,
      le_div_iff₀ hs]
  rw [hset, show (fun ω ↦ shiftedNormArray X P q Δ n j ω ^ 2) =
      fun ω ↦ (shiftedVar X P (q n) (Δ n))⁻¹ * (X (q n + 1 + j) ω) ^ 2 by
        ext ω; rw [shiftedNormArray_of_pos hs hj, div_pow, sq_shiftedStdDev, div_eq_inv_mul],
    integral_const_mul]

/-- **General window `(q, Δ)` Feller–Lévy–Lindeberg equivalence**: for a mutually independent,
centered, square-integrable 1-indexed sequence `X` whose window standard deviation
`shiftedStdDev X P (q n) (Δ n)` is eventually positive, uniform coordinate variance negligibility
together with weak convergence of `shiftedSum X (q n) (Δ n) / shiftedStdDev X P (q n) (Δ n)` to
`gaussianReal 0 1` is equivalent to the window Lindeberg condition on `(q n, Δ n)`. -/
theorem tendsto_shiftedMaxVarRatio_and_shiftedSum_iff_shiftedLindeberg
    {X : ℕ → Ω → ℝ} {P : Measure Ω} [IsProbabilityMeasure P]
    (hind : IsIndepSeq X P) (hcent : IsCenteredSeq X P) (hL2 : IsL2Seq X P)
    {q Δ : ℕ → ℕ} (hpos : ∀ᶠ n in atTop, 0 < shiftedStdDev X P (q n) (Δ n)) :
    (Tendsto (fun n ↦ (Finset.Ioc (q n) (q n + Δ n)).fold max 0 fun k ↦
          (√(termSecondMoment X P k) / shiftedStdDev X P (q n) (Δ n)) ^ 2) atTop (𝓝 0) ∧
        TendstoInDistribution
          (fun n ω ↦ shiftedSum X (q n) (Δ n) ω / shiftedStdDev X P (q n) (Δ n))
          atTop (id : ℝ → ℝ) (fun _ ↦ P) (gaussianReal 0 1)) ↔
      ∀ ε > 0, Tendsto (fun n ↦ (shiftedVar X P (q n) (Δ n))⁻¹ *
        ∑ k ∈ Finset.Ioc (q n) (q n + Δ n),
          ∫ ω in {ω | ε * shiftedStdDev X P (q n) (Δ n) ≤ |X k ω|}, (X k ω) ^ 2 ∂P)
        atTop (𝓝 0) := by
  let Z := shiftedNormArray X P q Δ
  have hmem : ∀ n, ∀ j < Δ n, MemLp (Z n j) 2 P := fun n j _ ↦ memLp_shiftedNormArray hL2 q Δ n j
  have hindep : ∀ n, iIndepFun ((Finset.range (Δ n)).restrict (Z n)) P :=
    iIndepFun_shiftedNormArray hind q Δ
  have hmean : ∀ n, ∀ j < Δ n, ∫ ω, Z n j ω ∂P = 0 :=
    fun n j _ ↦ integral_shiftedNormArray_eq_zero hcent q Δ n j
  have hvar : Tendsto (fun n ↦ ∑ j ∈ Finset.range (Δ n), ∫ ω, Z n j ω ^ 2 ∂P)
      atTop (𝓝 ((1 : ℝ≥0) : ℝ)) := by
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [hpos] with n hs
    have hvar_pos : 0 < shiftedVar X P (q n) (Δ n) := by
      rw [← sq_shiftedStdDev]; exact sq_pos_of_pos hs
    have hterm : ∑ j ∈ Finset.range (Δ n), ∫ ω, Z n j ω ^ 2 ∂P =
        (∑ j ∈ Finset.range (Δ n), termSecondMoment X P (q n + 1 + j)) /
          shiftedVar X P (q n) (Δ n) := by
      rw [Finset.sum_div]
      exact Finset.sum_congr rfl fun j hj ↦
        integral_sq_shiftedNormArray_of_pos hs (Finset.mem_range.mp hj)
    rw [hterm, sum_range_eq_sum_Ioc, ← shiftedVar_eq_sum_termSecondMoment hcent hL2 hind,
      div_self hvar_pos.ne', NNReal.coe_one]
  have hfeller := isLindebergArray_iff_tendsto_max_sq_and_tendstoInDistribution_sum
    hmem hindep hmean hvar (HasLaw.id (μ := gaussianReal 0 1))
  have hlind_iff : IsLindebergArray Z Δ (fun _ ↦ P) ↔
      ∀ ε > 0, Tendsto (fun n ↦ (shiftedVar X P (q n) (Δ n))⁻¹ *
        ∑ k ∈ Finset.Ioc (q n) (q n + Δ n),
          ∫ ω in {ω | ε * shiftedStdDev X P (q n) (Δ n) ≤ |X k ω|}, (X k ω) ^ 2 ∂P)
        atTop (𝓝 0) := by
    rw [isLindebergArray_iff_ge]
    refine ⟨fun ⟨_, hl⟩ ε hε ↦ (hl ε hε).congr' ?_, fun hr ↦ ⟨hmem, fun ε hε ↦ (hr ε hε).congr' ?_⟩⟩
    · filter_upwards [hpos] with n hs
      rw [← sum_range_eq_sum_Ioc, Finset.mul_sum]
      exact Finset.sum_congr rfl fun j hj ↦
        setIntegral_sq_shiftedNormArray_of_pos hs (Finset.mem_range.mp hj) ε
    · filter_upwards [hpos] with n hs
      rw [← sum_range_eq_sum_Ioc, Finset.mul_sum]
      exact Finset.sum_congr rfl fun j hj ↦
        (setIntegral_sq_shiftedNormArray_of_pos hs (Finset.mem_range.mp hj) ε).symm
  have hmax_iff : Tendsto (fun n ↦ (Finset.range (Δ n)).fold max (0 : ℝ)
        fun j ↦ ∫ ω, Z n j ω ^ 2 ∂P) atTop (𝓝 0) ↔
      Tendsto (fun n ↦ (Finset.Ioc (q n) (q n + Δ n)).fold max 0 fun k ↦
        (√(termSecondMoment X P k) / shiftedStdDev X P (q n) (Δ n)) ^ 2) atTop (𝓝 0) := by
    refine tendsto_congr' ?_
    filter_upwards [hpos] with n hs
    have hfold_congr : (Finset.range (Δ n)).fold max (0 : ℝ) (fun j ↦ ∫ ω, Z n j ω ^ 2 ∂P) =
        (Finset.range (Δ n)).fold max (0 : ℝ)
          (fun j ↦ termSecondMoment X P (q n + 1 + j) / shiftedVar X P (q n) (Δ n)) :=
      Finset.fold_congr fun j hj ↦
        integral_sq_shiftedNormArray_of_pos hs (Finset.mem_range.mp hj)
    rw [hfold_congr,
      fold_max_range_eq_fold_max_Ioc (q n) (Δ n)
        (fun k ↦ termSecondMoment X P k / shiftedVar X P (q n) (Δ n))]
    refine Finset.fold_congr fun k _ ↦ ?_
    rw [div_pow, Real.sq_sqrt (termSecondMoment_nonneg X P k), sq_shiftedStdDev]
  have hdist_iff : TendstoInDistribution (fun n ω ↦ ∑ j ∈ Finset.range (Δ n), Z n j ω)
        atTop (id : ℝ → ℝ) (fun _ ↦ P) (gaussianReal 0 1) ↔
      TendstoInDistribution
        (fun n ω ↦ shiftedSum X (q n) (Δ n) ω / shiftedStdDev X P (q n) (Δ n))
        atTop (id : ℝ → ℝ) (fun _ ↦ P) (gaussianReal 0 1) := by
    have hY_meas : ∀ n, AEMeasurable
        (fun ω ↦ shiftedSum X (q n) (Δ n) ω / shiftedStdDev X P (q n) (Δ n)) P := fun n ↦ by
      simp_rw [shiftedSum_def]
      exact (Finset.aemeasurable_fun_sum _ fun k hk ↦
        hL2.aemeasurable (one_le_of_mem_Ioc_window hk)).div_const _
    have hZ_meas : ∀ n, AEMeasurable (fun ω ↦ ∑ j ∈ Finset.range (Δ n), Z n j ω) P :=
      fun n ↦ Finset.aemeasurable_fun_sum _ fun j hj ↦
        (hmem n j (Finset.mem_range.mp hj)).aemeasurable
    have hev : ∀ᶠ n in atTop, (fun ω ↦ ∑ j ∈ Finset.range (Δ n), Z n j ω) =
        fun ω ↦ shiftedSum X (q n) (Δ n) ω / shiftedStdDev X P (q n) (Δ n) := by
      filter_upwards [hpos] with n hs
      ext ω
      have h1 : ∑ j ∈ Finset.range (Δ n), Z n j ω =
          ∑ j ∈ Finset.range (Δ n), X (q n + 1 + j) ω / shiftedStdDev X P (q n) (Δ n) :=
        Finset.sum_congr rfl fun j hj ↦ shiftedNormArray_of_pos hs (Finset.mem_range.mp hj) ω
      rw [h1, ← Finset.sum_div, sum_range_eq_sum_Ioc (q n) (Δ n) (fun k ↦ X k ω),
        ← shiftedSum_def]
    refine ⟨fun h ↦ ⟨hY_meas, aemeasurable_id, h.tendsto.congr' ?_⟩,
      fun h ↦ ⟨hZ_meas, aemeasurable_id, h.tendsto.congr' ?_⟩⟩
    · filter_upwards [hev] with n hn; exact ProbabilityMeasure.toMeasure_injective (by rw [hn])
    · filter_upwards [hev] with n hn; exact ProbabilityMeasure.toMeasure_injective (by rw [hn])
  rw [← hlind_iff, hfeller, hmax_iff, hdist_iff]

/-- **Moving Feller–Lévy–Lindeberg equivalence**: for a mutually independent, centered,
square-integrable 1-indexed sequence `X` with eventually positive `movingStdDev X P p n`,
`movingMaxVarRatio X P p → 0` together with weak convergence of
`movingSum X p n / movingStdDev X P p n` to `gaussianReal 0 1` holds if and only if
`movingLindebergRatio X P p ε → 0` for every `ε > 0`. -/
theorem tendsto_movingMaxVarRatio_and_movingSum_iff
    {X : ℕ → Ω → ℝ} {P : Measure Ω} [IsProbabilityMeasure P]
    (hind : IsIndepSeq X P) (hcent : IsCenteredSeq X P) (hL2 : IsL2Seq X P)
    {p : ℕ → ℕ} (hpos : ∀ᶠ n in atTop, 0 < movingStdDev X P p n) :
    (Tendsto (movingMaxVarRatio X P p) atTop (𝓝 0) ∧
        TendstoInDistribution (fun n ω ↦ movingSum X p n ω / movingStdDev X P p n)
          atTop (id : ℝ → ℝ) (fun _ ↦ P) (gaussianReal 0 1)) ↔
      ∀ ε > 0, Tendsto (movingLindebergRatio X P p ε) atTop (𝓝 0) := by
  have h := tendsto_shiftedMaxVarRatio_and_shiftedSum_iff_shiftedLindeberg
    hind hcent hL2 (q := p) (Δ := id) hpos
  simpa only [id_eq, ← movingStdDev_eq_shiftedStdDev, ← movingVar_eq_shiftedVar,
    ← movingSum_def, ← movingMaxVarRatio_def, ← movingLindebergRatio_def] using h

end MovingFellerLindeberg

/-! ### 2. Moving Lyapunov central limit theorems (sequence and triangular-array versions) -/

section MovingLyapunov

private lemma memLp_two_of_memLp_two_add {Ω₀ : Type*} [MeasurableSpace Ω₀] {μ : Measure Ω₀}
    [IsFiniteMeasure μ] {Y : Ω₀ → ℝ} {δ : ℝ} (hδ : 0 < δ)
    (hY : MemLp Y (ENNReal.ofReal (2 + δ)) μ) : MemLp Y 2 μ := by
  have hle : (2 : ℝ≥0∞) ≤ ENNReal.ofReal (2 + δ) := by
    rw [← ENNReal.ofReal_ofNat 2]
    exact ENNReal.ofReal_le_ofReal (by linarith)
  exact hY.mono_exponent hle

private lemma integrable_abs_rpow_of_memLp_two_add {Ω₀ : Type*} [MeasurableSpace Ω₀]
    {μ : Measure Ω₀} [IsFiniteMeasure μ] {Y : Ω₀ → ℝ} {δ : ℝ} (hδ : 0 < δ)
    (hY : MemLp Y (ENNReal.ofReal (2 + δ)) μ) :
    Integrable (fun ω ↦ |Y ω| ^ (2 + δ)) μ := by
  have hp : (ENNReal.ofReal (2 + δ)).toReal = 2 + δ := ENNReal.toReal_ofReal (by linarith)
  simpa only [Real.norm_eq_abs, hp] using hY.integrable_norm_rpow'

/-- **Moving Lyapunov central limit theorem**: if `X` is a mutually independent, centered 1-indexed
sequence in `L^{2 + δ}(P)` (`δ > 0`) with eventually positive `movingStdDev X P p n` and
`movingLyapunovRatio X P p δ → 0`, then `movingSum X p n / movingStdDev X P p n` converges in
distribution to `gaussianReal 0 1`. -/
theorem tendstoInDistribution_movingSum_of_lyapunov
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {X : ℕ → Ω → ℝ} {p : ℕ → ℕ} {δ : ℝ}
    (hind : IsIndepSeq X P) (hcent : IsCenteredSeq X P) (hδ : 0 < δ)
    (hmem : ∀ k, 1 ≤ k → MemLp (X k) (ENNReal.ofReal (2 + δ)) P)
    (hpos : ∀ᶠ n in atTop, 0 < movingStdDev X P p n)
    (hlya : Tendsto (movingLyapunovRatio X P p δ) atTop (𝓝 0)) :
    TendstoInDistribution (fun n ω ↦ movingSum X p n ω / movingStdDev X P p n)
      atTop (id : ℝ → ℝ) (fun _ ↦ P) (gaussianReal 0 1) := by
  have hL2 : IsL2Seq X P := fun k hk ↦ memLp_two_of_memLp_two_add hδ (hmem k hk)
  refine ((tendsto_movingMaxVarRatio_and_movingSum_iff hind hcent hL2 hpos).mpr
    fun ε hε ↦ ?_).2
  have hε_pos : 0 < ε ^ δ := Real.rpow_pos_of_pos hε δ
  have hdom : Tendsto (fun n ↦ (ε ^ δ)⁻¹ * movingLyapunovRatio X P p δ n) atTop (𝓝 0) := by
    simpa using hlya.const_mul (ε ^ δ)⁻¹
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hdom
    (Eventually.of_forall fun n ↦ movingLindebergRatio_nonneg X P p ε n) ?_
  filter_upwards [hpos] with n hs
  rw [movingLindebergRatio_def, movingLyapunovRatio_def, ← mul_assoc, Finset.mul_sum,
    Finset.mul_sum]
  refine Finset.sum_le_sum fun k hk ↦ ?_
  have hk1 : 1 ≤ k := one_le_of_mem_Ioc_window hk
  have hint_sq : Integrable (fun ω ↦ (X k ω) ^ 2) P := (hL2.memLp hk1).integrable_sq
  have hint_rpow : Integrable (fun ω ↦ |X k ω| ^ (2 + δ)) P :=
    integrable_abs_rpow_of_memLp_two_add hδ (hmem k hk1)
  have hS : NullMeasurableSet {ω | ε * movingStdDev X P p n ≤ |X k ω|} P :=
    nullMeasurableSet_le aemeasurable_const (continuous_abs.measurable.comp_aemeasurable
      (hL2.aemeasurable hk1))
  have hc_nn : 0 ≤ (ε ^ δ)⁻¹ * (movingStdDev X P p n ^ (2 + δ))⁻¹ := by positivity
  have hpt : ∀ ω, ε * movingStdDev X P p n ≤ |X k ω| →
      (movingVar X P p n)⁻¹ * (X k ω) ^ 2 ≤
        ((ε ^ δ)⁻¹ * (movingStdDev X P p n ^ (2 + δ))⁻¹) * |X k ω| ^ (2 + δ) := by
    intro ω hω
    have hprod_pos : 0 < ε * movingStdDev X P p n := mul_pos hε hs
    have hx_pos : 0 < |X k ω| := hprod_pos.trans_le hω
    have hrpow_le : (ε * movingStdDev X P p n) ^ δ ≤ |X k ω| ^ δ :=
      Real.rpow_le_rpow hprod_pos.le hω hδ.le
    have hmul : (ε * movingStdDev X P p n) ^ δ * (X k ω) ^ 2 ≤ |X k ω| ^ (2 + δ) := by
      calc (ε * movingStdDev X P p n) ^ δ * (X k ω) ^ 2
          ≤ |X k ω| ^ δ * (X k ω) ^ 2 := mul_le_mul_of_nonneg_right hrpow_le (sq_nonneg _)
        _ = |X k ω| ^ (2 : ℝ) * |X k ω| ^ δ := by rw [← sq_abs, Real.rpow_two, mul_comm]
        _ = |X k ω| ^ (2 + δ) := (Real.rpow_add hx_pos 2 δ).symm
    have hden_eq : ε ^ δ * movingStdDev X P p n ^ (2 + δ) =
        (ε * movingStdDev X P p n) ^ δ * movingVar X P p n := by
      rw [Real.mul_rpow hε.le hs.le, Real.rpow_add hs 2 δ, Real.rpow_two, sq_movingStdDev]; ring
    have hvar_pos : 0 < movingVar X P p n := by rw [← sq_movingStdDev]; exact sq_pos_of_pos hs
    have hden_pos : 0 < ε ^ δ * movingStdDev X P p n ^ (2 + δ) := by positivity
    rw [← mul_inv, hden_eq, mul_inv, mul_assoc, mul_left_comm ((ε * movingStdDev X P p n) ^ δ)⁻¹]
    exact mul_le_mul_of_nonneg_left ((le_inv_mul_iff₀ (by positivity)).mpr hmul)
      (inv_nonneg.mpr hvar_pos.le)
  rw [← integral_const_mul, ← integral_const_mul]
  refine (integral_mono_ae (hint_sq.const_mul _).integrableOn
    (hint_rpow.const_mul _).integrableOn ?_).trans
    (setIntegral_le_integral (hint_rpow.const_mul _)
      (.of_forall fun ω ↦ mul_nonneg hc_nn (Real.rpow_nonneg (abs_nonneg _) _)))
  filter_upwards [ae_restrict_mem₀ hS] with ω hω
  exact hpt ω hω

/-- **Moving Lyapunov central limit theorem for triangular arrays**: for a moving-window
triangular array `{X_{n, k} : p(n) + 1 ≤ k ≤ p(n) + n}` on probability spaces `(Ω n, P n)` whose
active row slices `Finset.Ioc (p n) (p n + n)` are mutually independent, centered, and in
`L^{2 + δ}(P n)` (`δ > 0`) with eventually positive row variance sum `s_n^{\prime 2}` and
`(s'_n)^{-(2 + δ)} ∑_{k = p(n) + 1}^{p(n) + n} ∫ |X_{n, k}|^{2 + δ} dP_n → 0`, the normalized
moving row sums `(∑_{k = p(n) + 1}^{p(n) + n} X_{n, k}) / s'_n` converge in distribution to
`gaussianReal 0 1`. -/
theorem tendstoInDistribution_movingArraySum_of_lyapunov
    {Ω : ℕ → Type*} [∀ n, MeasurableSpace (Ω n)] {P : (n : ℕ) → Measure (Ω n)}
    [∀ n, IsProbabilityMeasure (P n)] {X : (n : ℕ) → ℕ → Ω n → ℝ} {p : ℕ → ℕ} {δ : ℝ}
    (hδ : 0 < δ)
    (hindep : ∀ n, iIndepFun ((Finset.Ioc (p n) (p n + n)).restrict (X n)) (P n))
    (hcent : ∀ n, ∀ k ∈ Finset.Ioc (p n) (p n + n), ∫ ω, X n k ω ∂P n = 0)
    (hmem : ∀ n, ∀ k ∈ Finset.Ioc (p n) (p n + n),
      MemLp (X n k) (ENNReal.ofReal (2 + δ)) (P n))
    (hpos : ∀ᶠ n in atTop,
      0 < √(∑ k ∈ Finset.Ioc (p n) (p n + n), ∫ ω, (X n k ω) ^ 2 ∂P n))
    (hlya : Tendsto (fun n ↦
      (√(∑ k ∈ Finset.Ioc (p n) (p n + n), ∫ ω, (X n k ω) ^ 2 ∂P n) ^ (2 + δ))⁻¹ *
        ∑ k ∈ Finset.Ioc (p n) (p n + n), ∫ ω, |X n k ω| ^ (2 + δ) ∂P n) atTop (𝓝 0)) :
    TendstoInDistribution
      (fun n ω ↦ (∑ k ∈ Finset.Ioc (p n) (p n + n), X n k ω) /
        √(∑ k ∈ Finset.Ioc (p n) (p n + n), ∫ ω, (X n k ω) ^ 2 ∂P n))
      atTop (id : ℝ → ℝ) P (gaussianReal 0 1) := by
  let s : ℕ → ℝ := fun n ↦ √(∑ k ∈ Finset.Ioc (p n) (p n + n), ∫ ω, (X n k ω) ^ 2 ∂P n)
  let Z : (n : ℕ) → ℕ → Ω n → ℝ := fun n j ω ↦
    if 0 < s n ∧ j < n then X n (p n + 1 + j) ω / s n else 0
  have hZrpow : ∀ {n j} (hs : 0 < s n) (hj : j < n),
      (fun ω ↦ |Z n j ω| ^ (2 + δ)) =
        fun ω ↦ (s n ^ (2 + δ))⁻¹ * |X n (p n + 1 + j) ω| ^ (2 + δ) := fun {n j} hs hj ↦
    funext fun ω ↦ by
      change |if 0 < s n ∧ j < n then X n (p n + 1 + j) ω / s n else 0| ^ (2 + δ) = _
      rw [ite_eq_left ⟨hs, hj⟩, abs_div, abs_of_pos hs, Real.div_rpow (abs_nonneg _) hs.le,
        div_eq_inv_mul]
  have hmem_Z : ∀ n, ∀ j < n, AEStronglyMeasurable (Z n j) (P n) := fun n j hj ↦ by
    by_cases hs : 0 < s n
    · have hk : p n + 1 + j ∈ Finset.Ioc (p n) (p n + n) := Finset.mem_Ioc.mpr ⟨by omega, by omega⟩
      rw [show Z n j = fun ω ↦ (s n)⁻¹ * X n (p n + 1 + j) ω from funext fun ω ↦ by
        change (if 0 < s n ∧ j < n then X n (p n + 1 + j) ω / s n else 0) = _
        rw [ite_eq_left ⟨hs, hj⟩, div_eq_inv_mul]]
      exact ((hmem n _ hk).aestronglyMeasurable).const_mul _
    · rw [show Z n j = 0 from funext fun _ ↦ ite_eq_right fun h ↦ hs h.1]
      exact aestronglyMeasurable_zero
  have hint_Z : ∀ n, ∀ j < n, Integrable (fun ω ↦ |Z n j ω| ^ (2 + δ)) (P n) := fun n j hj ↦ by
    by_cases hs : 0 < s n
    · have hk : p n + 1 + j ∈ Finset.Ioc (p n) (p n + n) := Finset.mem_Ioc.mpr ⟨by omega, by omega⟩
      rw [hZrpow hs hj]
      exact (integrable_abs_rpow_of_memLp_two_add hδ (hmem n _ hk)).const_mul _
    · rw [show (fun ω ↦ |Z n j ω| ^ (2 + δ)) = fun _ ↦ 0 from funext fun ω ↦ by
        change |if 0 < s n ∧ j < n then X n (p n + 1 + j) ω / s n else 0| ^ (2 + δ) = 0
        rw [ite_eq_right (fun h ↦ hs h.1), abs_zero, Real.zero_rpow (by linarith)]]
      exact integrable_zero _ _ _
  have hlyap_Z : Tendsto (fun n ↦ ∑ j ∈ Finset.range n, ∫ ω, |Z n j ω| ^ (2 + δ) ∂P n)
      atTop (𝓝 0) := by
    refine hlya.congr' ?_
    filter_upwards [hpos] with n hs
    have hterm : ∑ j ∈ Finset.range n, ∫ ω, |Z n j ω| ^ (2 + δ) ∂P n =
        (s n ^ (2 + δ))⁻¹ * ∑ j ∈ Finset.range n,
          ∫ ω, |X n (p n + 1 + j) ω| ^ (2 + δ) ∂P n := by
      rw [Finset.mul_sum]
      exact Finset.sum_congr rfl fun j hj ↦ by
        rw [hZrpow hs (Finset.mem_range.mp hj), integral_const_mul]
    rw [hterm, sum_range_eq_sum_Ioc (p n) n (fun k ↦ ∫ ω, |X n k ω| ^ (2 + δ) ∂P n)]
  have hindep_Z : ∀ n, iIndepFun ((Finset.range n).restrict (Z n)) (P n) := fun n ↦ by
    let g : Finset.range n → Finset.Ioc (p n) (p n + n) :=
      fun j ↦ ⟨p n + 1 + j.1, Finset.mem_Ioc.mpr ⟨by have := Finset.mem_range.mp j.2; omega,
        by have := Finset.mem_range.mp j.2; omega⟩⟩
    have hg : Function.Injective g := fun a b hab ↦ Subtype.ext (by
      have hval := congrArg Subtype.val hab; dsimp [g] at hval; omega)
    have hpre := (hindep n).precomp hg
    by_cases hs : 0 < s n
    · refine (hpre.comp (fun _ (x : ℝ) ↦ x / s n) (fun _ ↦ by fun_prop)).congr
        fun j ↦ .of_forall fun _ ↦ (ite_eq_left ⟨hs, Finset.mem_range.mp j.2⟩).symm
    · refine (hpre.comp (fun _ (_ : ℝ) ↦ (0 : ℝ)) (fun _ ↦ measurable_const)).congr
        fun j ↦ .of_forall fun _ ↦ (ite_eq_right fun h ↦ hs h.1).symm
  have hmean_Z : ∀ n, ∀ j < n, ∫ ω, Z n j ω ∂P n = 0 := fun n j hj ↦ by
    by_cases hs : 0 < s n
    · have hk : p n + 1 + j ∈ Finset.Ioc (p n) (p n + n) := Finset.mem_Ioc.mpr ⟨by omega, by omega⟩
      rw [show Z n j = fun ω ↦ (s n)⁻¹ * X n (p n + 1 + j) ω from funext fun _ ↦ by
          change (if _ then _ else _) = _; rw [ite_eq_left ⟨hs, hj⟩, div_eq_inv_mul],
        integral_const_mul, hcent n _ hk, mul_zero]
    · rw [show Z n j = fun _ ↦ 0 from funext fun _ ↦ ite_eq_right fun h ↦ hs h.1, integral_zero]
  have hvar_Z : Tendsto (fun n ↦ ∑ j ∈ Finset.range n, ∫ ω, Z n j ω ^ 2 ∂P n)
      atTop (𝓝 ((1 : ℝ≥0) : ℝ)) := by
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [hpos] with n hs
    have hs_sq : s n ^ 2 = ∑ k ∈ Finset.Ioc (p n) (p n + n), ∫ ω, (X n k ω) ^ 2 ∂P n :=
      Real.sq_sqrt (Finset.sum_nonneg fun _ _ ↦ integral_nonneg fun _ ↦ sq_nonneg _)
    have hterm : ∑ j ∈ Finset.range n, ∫ ω, Z n j ω ^ 2 ∂P n =
        (∑ j ∈ Finset.range n, ∫ ω, (X n (p n + 1 + j) ω) ^ 2 ∂P n) / s n ^ 2 := by
      rw [Finset.sum_div]
      refine Finset.sum_congr rfl fun j hj ↦ ?_
      rw [show (fun ω ↦ Z n j ω ^ 2) = fun ω ↦ (s n ^ 2)⁻¹ * (X n (p n + 1 + j) ω) ^ 2 from
        funext fun _ ↦ by
          change (if _ then _ else _) ^ 2 = _
          rw [ite_eq_left ⟨hs, Finset.mem_range.mp hj⟩, div_pow, div_eq_inv_mul],
        integral_const_mul, inv_mul_eq_div]
    rw [hterm, sum_range_eq_sum_Ioc (p n) n (fun k ↦ ∫ ω, (X n k ω) ^ 2 ∂P n), ← hs_sq,
      div_self (sq_pos_of_pos hs).ne', NNReal.coe_one]
  have hclt := tendstoInDistribution_sum_of_lyapunov hδ hmem_Z hint_Z hlyap_Z hindep_Z hmean_Z
    hvar_Z (HasLaw.id (μ := gaussianReal 0 1))
  have hY_meas : ∀ n, AEMeasurable
      (fun ω ↦ (∑ k ∈ Finset.Ioc (p n) (p n + n), X n k ω) / s n) (P n) := fun n ↦
    (Finset.aemeasurable_fun_sum _ fun k hk ↦
      (memLp_two_of_memLp_two_add hδ (hmem n k hk)).aemeasurable).div_const _
  refine ⟨hY_meas, aemeasurable_id, hclt.tendsto.congr' ?_⟩
  filter_upwards [hpos] with n hs
  have hfn : (fun ω ↦ ∑ j ∈ Finset.range n, Z n j ω) =
      fun ω ↦ (∑ k ∈ Finset.Ioc (p n) (p n + n), X n k ω) / s n := funext fun ω ↦ by
    rw [Finset.sum_congr rfl fun j hj ↦ ite_eq_left ⟨hs, Finset.mem_range.mp hj⟩,
      ← Finset.sum_div, sum_range_eq_sum_Ioc (p n) n (fun k ↦ X n k ω)]
  exact ProbabilityMeasure.toMeasure_injective (congrArg (fun f ↦ (P n).map f) hfn)

end MovingLyapunov

/-! ### 3. Full-to-moving Lindeberg and Lyapunov transfer and diagonalization -/

section MovingTransferAndDiagonalization

variable {Ω : Type*} [MeasurableSpace Ω]

/-- **General window `(q, Δ)` transfer of `IsFullLindeberg`**: for a positively associated (in
particular, mutually independent) square-integrable sequence `X` on a finite measure space, if
`q n + Δ n → ∞`, `shiftedStdDev X P (q n) (Δ n)` is eventually positive, and
`partialStdDev X P (q n + Δ n) ≤ ν * shiftedStdDev X P (q n) (Δ n)` eventually for some `ν > 0`,
then `IsFullLindeberg X P` implies the window Lindeberg condition on `(q n, Δ n)`. -/
theorem tendsto_shiftedLindeberg_of_isFullLindeberg
    {X : ℕ → Ω → ℝ} {P : Measure Ω} [IsFiniteMeasure P]
    (hL2 : IsL2Seq X P) (hassoc : IsAssociatedSeq X P) {q Δ : ℕ → ℕ}
    (hatTop : Tendsto (fun n ↦ q n + Δ n) atTop atTop)
    (hpos : ∀ᶠ n in atTop, 0 < shiftedStdDev X P (q n) (Δ n))
    (hdom : ∃ ν > 0, ∀ᶠ n in atTop,
      partialStdDev X P (q n + Δ n) ≤ ν * shiftedStdDev X P (q n) (Δ n))
    (hlind : IsFullLindeberg X P) :
    ∀ ε > 0, Tendsto (fun n ↦ (shiftedVar X P (q n) (Δ n))⁻¹ *
      ∑ k ∈ Finset.Ioc (q n) (q n + Δ n),
        ∫ ω in {ω | ε * shiftedStdDev X P (q n) (Δ n) ≤ |X k ω|}, (X k ω) ^ 2 ∂P)
      atTop (𝓝 0) := by
  rcases hdom with ⟨ν, hν, hν_ev⟩
  intro ε hε
  have hε' : 0 < ε / ν := div_pos hε hν
  have hfull := ((isFullLindeberg_iff.mp hlind (ε / ν) hε').comp hatTop).const_mul (ν ^ 2)
  rw [mul_zero] at hfull
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hfull
    (Eventually.of_forall fun n ↦ mul_nonneg (inv_nonneg.mpr (shiftedVar_nonneg X P (q n) (Δ n)))
      (Finset.sum_nonneg fun k _ ↦ setIntegral_nonneg_of_ae
        (Eventually.of_forall fun ω ↦ sq_nonneg (X k ω)))) ?_
  filter_upwards [hpos, hν_ev] with n hs hle
  dsimp only [Function.comp_def]
  rw [movingLindebergRatio_def, movingVar_zero_shift, movingStdDev_zero_shift, zero_add]
  have hs_var_pos : 0 < shiftedVar X P (q n) (Δ n) := by
    rw [← sq_shiftedStdDev]; exact sq_pos_of_pos hs
  have hp_var_ge : shiftedVar X P (q n) (Δ n) ≤ partialVar X P (q n + Δ n) := by
    rw [partialVar_eq_shiftedVar_zero]
    have h := shiftedVar_add_le hL2 hassoc 0 (q n) (Δ n)
    rw [zero_add] at h; linarith [shiftedVar_nonneg X P 0 (q n)]
  have hp_var_pos : 0 < partialVar X P (q n + Δ n) := hs_var_pos.trans_le hp_var_ge
  have hvar_ratio : (shiftedVar X P (q n) (Δ n))⁻¹ ≤
      ν ^ 2 * (partialVar X P (q n + Δ n))⁻¹ := by
    have h1 := pow_le_pow_left₀ (partialStdDev_nonneg X P (q n + Δ n)) hle 2
    rw [mul_pow, sq_partialStdDev, sq_shiftedStdDev] at h1
    rwa [inv_le_iff_one_le_mul₀' hs_var_pos, ← mul_assoc, ← div_eq_mul_inv,
      one_le_div hp_var_pos, mul_comm]
  have hsub : Finset.Ioc (q n) (q n + Δ n) ⊆ Finset.Ioc 0 (q n + Δ n) := fun k hk ↦ by
    simp only [Finset.mem_Ioc] at hk ⊢; omega
  have hsum_le : ∑ k ∈ Finset.Ioc (q n) (q n + Δ n),
        ∫ ω in {ω | ε * shiftedStdDev X P (q n) (Δ n) ≤ |X k ω|}, (X k ω) ^ 2 ∂P ≤
      ∑ k ∈ Finset.Ioc 0 (q n + Δ n),
        ∫ ω in {ω | ε / ν * partialStdDev X P (q n + Δ n) ≤ |X k ω|}, (X k ω) ^ 2 ∂P := by
    refine (Finset.sum_le_sum fun k hk ↦ ?_).trans
      (Finset.sum_le_sum_of_subset_of_nonneg hsub fun k _ _ ↦
        setIntegral_nonneg_of_ae (.of_forall fun ω ↦ sq_nonneg (X k ω)))
    refine setIntegral_mono_set (hL2.memLp (one_le_of_mem_Ioc_window hk)).integrable_sq.integrableOn
      (.of_forall fun ω ↦ sq_nonneg (X k ω)) (.of_forall fun ω hω ↦ ?_)
    change ε / ν * partialStdDev X P (q n + Δ n) ≤ |X k ω|
    exact ((mul_le_mul_of_nonneg_left hle hε'.le).trans_eq (by field_simp [hν.ne'])).trans hω
  rw [← mul_assoc]
  exact mul_le_mul hvar_ratio hsum_le
    (Finset.sum_nonneg fun k _ ↦ setIntegral_nonneg_of_ae (.of_forall fun ω ↦ sq_nonneg (X k ω)))
    (by positivity)

/-- **Full-to-moving Lindeberg transfer**: for a mutually independent square-integrable sequence
`X` on a probability space, if `movingStdDev X P p n` is eventually positive and
`partialStdDev X P (n + p n) ≤ ν * movingStdDev X P p n` eventually for some `ν > 0`, then
`IsFullLindeberg X P` implies `∀ ε > 0, Tendsto (movingLindebergRatio X P p ε) atTop (𝓝 0)`. -/
theorem tendsto_movingLindebergRatio_of_isFullLindeberg
    {X : ℕ → Ω → ℝ} {P : Measure Ω} [IsProbabilityMeasure P]
    (hind : IsIndepSeq X P) (hL2 : IsL2Seq X P) {p : ℕ → ℕ}
    (hpos : ∀ᶠ n in atTop, 0 < movingStdDev X P p n)
    (hdom : ∃ ν > 0, ∀ᶠ n in atTop, partialStdDev X P (n + p n) ≤ ν * movingStdDev X P p n)
    (hlind : IsFullLindeberg X P) :
    ∀ ε > 0, Tendsto (movingLindebergRatio X P p ε) atTop (𝓝 0) := by
  rcases hdom with ⟨ν, hν, hev⟩
  exact tendsto_shiftedLindeberg_of_isFullLindeberg hL2 (hind.isAssociatedSeq_of_isL2Seq hL2)
    (tendsto_atTop_mono (fun n ↦ Nat.le_add_left n (p n)) tendsto_id) hpos
    ⟨ν, hν, hev.mono fun n hn ↦ by rwa [add_comm (p n) n, ← movingStdDev_eq_shiftedStdDev]⟩ hlind

/-- **Full-to-moving Lyapunov transfer**: for a mutually independent `L^{2 + δ}` sequence `X`
(`δ > 0`) on a probability space, if `movingStdDev X P p n` is eventually positive and
`partialStdDev X P (n + p n) ≤ ν * movingStdDev X P p n` eventually for some `ν > 0`, then the
full-sequence Lyapunov condition `movingLyapunovRatio X P (fun _ ↦ 0) δ → 0` implies
`movingLyapunovRatio X P p δ → 0`. -/
theorem tendsto_movingLyapunovRatio_of_full
    {X : ℕ → Ω → ℝ} {P : Measure Ω} [IsProbabilityMeasure P]
    {p : ℕ → ℕ} {δ : ℝ} (hind : IsIndepSeq X P) (hδ : 0 < δ)
    (hmem : ∀ k, 1 ≤ k → MemLp (X k) (ENNReal.ofReal (2 + δ)) P)
    (hpos : ∀ᶠ n in atTop, 0 < movingStdDev X P p n)
    (hdom : ∃ ν > 0, ∀ᶠ n in atTop, partialStdDev X P (n + p n) ≤ ν * movingStdDev X P p n)
    (hlya : Tendsto (movingLyapunovRatio X P (fun _ ↦ 0) δ) atTop (𝓝 0)) :
    Tendsto (movingLyapunovRatio X P p δ) atTop (𝓝 0) := by
  rcases hdom with ⟨ν, hν, hν_ev⟩
  have hL2 : IsL2Seq X P := fun k hk ↦ memLp_two_of_memLp_two_add hδ (hmem k hk)
  have hassoc : IsAssociatedSeq X P := hind.isAssociatedSeq_of_isL2Seq hL2
  have hfull := (hlya.comp (tendsto_atTop_mono (fun n ↦ Nat.le_add_right n (p n))
    tendsto_id)).const_mul (ν ^ (2 + δ))
  rw [mul_zero] at hfull
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hfull
    (Eventually.of_forall fun n ↦ movingLyapunovRatio_nonneg X P p δ n) ?_
  filter_upwards [hpos, hν_ev] with n hs hle
  dsimp only [Function.comp_def]
  rw [movingLyapunovRatio_def, movingLyapunovRatio_def, movingStdDev_zero_shift, zero_add]
  have hp_pos : 0 < partialStdDev X P (n + p n) := by
    have hs_var_pos : 0 < shiftedVar X P (p n) n := by
      rw [← movingVar_eq_shiftedVar, ← sq_movingStdDev]; exact sq_pos_of_pos hs
    have h := shiftedVar_add_le hL2 hassoc 0 (p n) n
    rw [zero_add] at h
    exact Real.sqrt_pos.mpr (hs_var_pos.trans_le (by
      rw [partialVar_eq_shiftedVar_zero, add_comm n (p n)]
      linarith [shiftedVar_nonneg X P 0 (p n)]))
  have hrpow_ratio : (movingStdDev X P p n ^ (2 + δ))⁻¹ ≤
      ν ^ (2 + δ) * (partialStdDev X P (n + p n) ^ (2 + δ))⁻¹ := by
    have h1 : partialStdDev X P (n + p n) ^ (2 + δ) ≤
        ν ^ (2 + δ) * movingStdDev X P p n ^ (2 + δ) :=
      (Real.rpow_le_rpow hp_pos.le hle (by linarith)).trans_eq (Real.mul_rpow hν.le hs.le)
    rw [inv_le_iff_one_le_mul₀' (Real.rpow_pos_of_pos hs _), ← mul_assoc, ← div_eq_mul_inv,
      one_le_div (Real.rpow_pos_of_pos hp_pos _), mul_comm]
    exact h1
  have hsub : Finset.Ioc (p n) (p n + n) ⊆ Finset.Ioc 0 (n + p n) := fun k hk ↦ by
    simp only [Finset.mem_Ioc] at hk ⊢; omega
  rw [← mul_assoc]
  exact mul_le_mul hrpow_ratio
    (Finset.sum_le_sum_of_subset_of_nonneg hsub fun k _ _ ↦
      integral_nonneg fun _ ↦ Real.rpow_nonneg (abs_nonneg _) _)
    (Finset.sum_nonneg fun k _ ↦ integral_nonneg fun _ ↦ Real.rpow_nonneg (abs_nonneg _) _)
    (by positivity)

/-- **Diagonalization threshold lemma**: if `g ε n ≥ 0` and `g ε n → 0` as `n → ∞` for every
`ε > 0`, then there exists a strictly positive sequence `ε : ℕ → ℝ` such that `ε n → 0` and
`(ε n) ^ (-2 : ℤ) * g (ε n) n → 0`. -/
theorem exists_tendsto_zero_and_zpow_neg_two_mul_tendsto_zero
    {g : ℝ → ℕ → ℝ} (hnonneg : ∀ ε > 0, ∀ n, 0 ≤ g ε n)
    (htend : ∀ ε > 0, Tendsto (g ε) atTop (𝓝 0)) :
    ∃ ε : ℕ → ℝ, (∀ n, 0 < ε n) ∧ Tendsto ε atTop (𝓝 0) ∧
      Tendsto (fun n ↦ (ε n) ^ (-2 : ℤ) * g (ε n) n) atTop (𝓝 0) := by
  have hex : ∀ j : ℕ, ∃ M : ℕ, ∀ n ≥ M,
      g (((j : ℝ) + 1)⁻¹) n ≤ ((j : ℝ) + 1) ^ (-3 : ℤ) := fun j ↦ by
    obtain ⟨M, hM⟩ := eventually_atTop.mp ((tendsto_order.mp (htend (((j : ℝ) + 1)⁻¹)
      (by positivity))).2 (((j : ℝ) + 1) ^ (-3 : ℤ))
      (zpow_pos (show (0 : ℝ) < (j : ℝ) + 1 by positivity) (-3 : ℤ)))
    exact ⟨M, fun n hn ↦ (hM n hn).le⟩
  choose M hM using hex
  let N : ℕ → ℕ := fun k ↦ Nat.rec 0 (fun j prev ↦ max (prev + 1) (M (j + 1))) k
  have hN_zero : N 0 = 0 := rfl
  have hN_succ : ∀ j, N (j + 1) = max (N j + 1) (M (j + 1)) := fun _ ↦ rfl
  have hN_id : ∀ k, k ≤ N k := (strictMono_nat_of_lt_succ fun j ↦ by
    rw [hN_succ]; exact Nat.lt_of_succ_le (le_max_left _ _)).id_le
  let stepK : ℕ → ℕ → ℕ := fun n ↦
    Nat.rec 0 fun k acc ↦ if N (k + 1) ≤ n then k + 1 else acc
  have hstep_le : ∀ n m, N (stepK n m) ≤ n := fun n m ↦ by
    induction m with
    | zero => simp [stepK, hN_zero]
    | succ k ih => dsimp only [stepK]; split_ifs with h <;> [exact h; exact ih]
  have hstep_ge : ∀ n m k, k ≤ m → N k ≤ n → k ≤ stepK n m := fun n m ↦ by
    induction m with
    | zero => intro k hk _; omega
    | succ m ih =>
      intro k hk hNk; dsimp only [stepK]
      rcases eq_or_lt_of_le hk with rfl | hlt
      · rw [ite_eq_left hNk]
      · split_ifs with h <;> [omega; exact ih k (Nat.lt_succ_iff.mp hlt) hNk]
  let K : ℕ → ℕ := fun n ↦ stepK n n
  have hK_ge : ∀ k n, N k ≤ n → k ≤ K n := fun k n hkn ↦
    hstep_ge n n k ((hN_id k).trans hkn) hkn
  have hK_atTop : Tendsto K atTop atTop :=
    tendsto_atTop.mpr fun b ↦ eventually_atTop.mpr ⟨N b, fun n hn ↦ hK_ge b n hn⟩
  let ε : ℕ → ℝ := fun n ↦ (Nat.cast (K n) + 1)⁻¹
  have hε_pos : ∀ n, 0 < ε n := fun n ↦ by dsimp [ε]; positivity
  have hε_zero : Tendsto ε atTop (𝓝 0) := tendsto_inv_atTop_zero.comp
    ((tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds).comp hK_atTop)
  refine ⟨ε, hε_pos, hε_zero, tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds
    hε_zero (Eventually.of_forall fun n ↦ mul_nonneg (zpow_nonneg (hε_pos n).le _)
      (hnonneg (ε n) (hε_pos n) n)) ?_⟩
  filter_upwards [eventually_ge_atTop (N 1)] with n hn
  let j : ℕ := K n - 1
  have hj_eq : j + 1 = K n := Nat.sub_add_cancel (hK_ge 1 n hn)
  have hMj_le : M (j + 1) ≤ n := (le_max_right (N j + 1) (M (j + 1))).trans
    (by rw [← hN_succ, hj_eq]; exact hstep_le n n)
  have hg_le : g (ε n) n ≤ (Nat.cast (K n) + (1 : ℝ)) ^ (-3 : ℤ) := by
    have hcast : ((j + 1 : ℕ) : ℝ) + 1 = Nat.cast (K n) + 1 := by
      exact_mod_cast congrArg (· + 1) hj_eq
    simpa only [ε, hcast] using hM (j + 1) n hMj_le
  have hc_pos : (0 : ℝ) < Nat.cast (K n) + 1 := by positivity
  calc (ε n) ^ (-2 : ℤ) * g (ε n) n
      ≤ (ε n) ^ (-2 : ℤ) * (Nat.cast (K n) + (1 : ℝ)) ^ (-3 : ℤ) :=
        mul_le_mul_of_nonneg_left hg_le (zpow_nonneg (hε_pos n).le _)
    _ = ε n := by
        dsimp only [ε]; rw [inv_zpow, zpow_neg, inv_inv]
        change (Nat.cast (K n) + (1 : ℝ)) ^ (2 : ℕ) *
            ((Nat.cast (K n) + (1 : ℝ)) ^ (3 : ℕ))⁻¹ = (Nat.cast (K n) + 1)⁻¹
        field_simp [hc_pos.ne']

end MovingTransferAndDiagonalization

/-! ### 4. Constant-variance `(H0)` profile and independent non-stationary invariance principle -/

section IndependentInvariancePrinciple

variable {Ω : Type*} [MeasurableSpace Ω]

private lemma tendsto_floor_div_natCast {t : ℝ} (ht : 0 ≤ t) :
    Tendsto (fun n : ℕ ↦ (⌊(n : ℝ) * t⌋₊ : ℝ) / (n : ℝ)) atTop (𝓝 t) := by
  have hinv : Tendsto (fun n : ℕ ↦ (n : ℝ)⁻¹) atTop (𝓝 0) :=
    tendsto_inv_atTop_zero.comp tendsto_natCast_atTop_atTop
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le'
    (by simpa using tendsto_const_nhds.sub hinv) tendsto_const_nhds ?_ ?_
  · filter_upwards [eventually_ge_atTop 1] with n hn
    have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
    rw [le_div_iff₀ hn_pos, sub_mul, inv_mul_cancel₀ hn_pos.ne', mul_comm]
    linarith [Nat.lt_floor_add_one ((n : ℝ) * t)]
  · filter_upwards [eventually_ge_atTop 1] with n hn
    have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
    rw [div_le_iff₀ hn_pos, mul_comm]
    exact Nat.floor_le (mul_nonneg ht hn_pos.le)

/-- **Homoscedastic / i.i.d. `(H0)` variance profile specialization**: if `X` is mutually
independent, centered, and square-integrable with constant active second moment
`termSecondMoment X P k = σ ^ 2` (`σ ≠ 0`) for all `k ≥ 1`, then `HasVarianceProfile X P id`. -/
theorem hasVarianceProfile_id_of_const_termSecondMoment
    {X : ℕ → Ω → ℝ} {P : Measure Ω} [IsProbabilityMeasure P]
    (hind : IsIndepSeq X P) (hcent : IsCenteredSeq X P) (hL2 : IsL2Seq X P)
    {σ : ℝ} (hσ : σ ≠ 0) (hvar : ∀ k, 1 ≤ k → termSecondMoment X P k = σ ^ 2) :
    HasVarianceProfile X P id := by
  have hσ2 : σ ^ 2 ≠ 0 := pow_ne_zero 2 hσ
  have hpvar : ∀ m : ℕ, partialVar X P m = (m : ℝ) * σ ^ 2 := fun m ↦ by
    rw [partialVar_eq_sum_termSecondMoment hcent hL2 hind m,
      Finset.sum_congr rfl fun k hk ↦ hvar k (Finset.mem_Icc.mp hk).1,
      Finset.sum_const, Nat.card_Icc, Nat.add_sub_cancel, nsmul_eq_mul]
  rw [hasVarianceProfile_iff]
  intro t ht
  rw [id_eq]
  refine (tendsto_floor_div_natCast ht.1).congr' ?_
  filter_upwards [eventually_ge_atTop 1] with n hn
  have hn0 : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.pos_of_ne_zero (by omega)).ne'
  rw [hpvar, hpvar]
  field_simp [hσ2, hn0]

private lemma iIndepFun_shiftedSum_fin_of_disjoint
    {X : ℕ → Ω → ℝ} {P : Measure Ω} [IsProbabilityMeasure P]
    (hind : IsIndepSeq X P) (hmeas : ∀ k, 1 ≤ k → AEMeasurable (X k) P)
    {m : ℕ} (q Δ : Fin m → ℕ)
    (hdisj : Pairwise fun i j ↦ Disjoint (Finset.Ico (q i) (q i + Δ i))
      (Finset.Ico (q j) (q j + Δ j)))
    (c : ℝ) :
    iIndepFun (fun (i : Fin m) ω ↦ shiftedSum X (q i) (Δ i) ω / c) P := by
  let Y : ℕ → Ω → ℝ := fun r ↦ (hmeas (r + 1) (Nat.le_add_left 1 r)).mk (X (r + 1))
  have hY_meas : ∀ r, Measurable (Y r) :=
    fun r ↦ (hmeas (r + 1) (Nat.le_add_left 1 r)).measurable_mk
  have hY_ae : ∀ r, X (r + 1) =ᵐ[P] Y r :=
    fun r ↦ (hmeas (r + 1) (Nat.le_add_left 1 r)).ae_eq_mk
  have hY_ind : iIndepFun Y P := (isIndepSeq_iff.mp hind).congr hY_ae
  let W : Fin m → Ω → ℝ := fun i ω ↦ (∑ r ∈ Finset.Ico (q i) (q i + Δ i), Y r ω) / c
  have hW_meas : ∀ i, Measurable (W i) := fun i ↦
    (Finset.measurable_sum _ fun r _ ↦ hY_meas r).div_const c
  have hW_block : ∀ i, Measurable[TauCeti.Probability.blockSigma Y
      (Finset.Ico (q i) (q i + Δ i) : Set ℕ)] (W i) := fun i ↦ by
    let B : Finset ℕ := Finset.Ico (q i) (q i + Δ i)
    let φ : (B → ℝ) → ℝ := fun v ↦ (∑ x : B, v x) / c
    have hφ : Measurable φ :=
      (Finset.measurable_sum Finset.univ fun x _ ↦ measurable_pi_apply x).div_const c
    have hWeq : W i = φ ∘ fun ω (x : B) ↦ Y x.1 ω := by
      ext ω; dsimp only [W, φ, Function.comp_def, B]
      rw [← Finset.sum_attach, Finset.univ_eq_attach]
    rw [TauCeti.Probability.blockSigma_coe_eq_comap_finset_restrict, hWeq]
    exact hφ.comp (Measurable.of_comap_le le_rfl)
  have hW_indep : ∀ k : ℕ, ∀ g : Fin k → Fin m, Function.Injective g →
      iIndepFun (fun a ↦ W (g a)) P := by
    intro k
    induction k with
    | zero => intro _ _; exact iIndepFun.of_subsingleton
    | succ k ih =>
      intro g hg
      let g' : Fin k → Fin m := fun a ↦ g a.castSucc
      have hg' : Function.Injective g' := hg.comp (Fin.castSucc_injective k)
      let f_prev : Fin k → Set ℕ := fun a ↦ (Finset.Ico (q (g' a)) (q (g' a) + Δ (g' a)) : Set ℕ)
      have hind_prev : iIndepFun (fun a ↦ W (g' a)) P := ih g' hg'
      let S_prev : Set ℕ := ⋃ a : Fin k, f_prev a
      let S_last : Set ℕ := (Finset.Ico (q (g (Fin.last k))) (q (g (Fin.last k)) +
        Δ (g (Fin.last k))) : Set ℕ)
      have hdisj_sets : Disjoint S_prev S_last := by
        rw [Set.disjoint_iUnion_left]
        intro a
        have hne : g' a ≠ g (Fin.last k) := fun heq ↦
          (Fin.castSucc_lt_last a).ne (hg heq)
        exact Finset.disjoint_coe.mpr (hdisj hne)
      have htuple_block : Measurable[TauCeti.Probability.blockSigma Y S_prev]
          (fun ω (a : Fin k) ↦ W (g' a) ω) := by
        refine @measurable_pi_iff _ _ _ (TauCeti.Probability.blockSigma Y S_prev) _ |>.mpr
          fun a ↦ ?_
        exact (hW_block (g' a)).mono
          (TauCeti.Probability.blockSigma_mono (Set.subset_iUnion f_prev a)) le_rfl
      have hpair : IndepFun (W (g (Fin.last k))) (fun ω (a : Fin k) ↦ W (g' a) ω) P :=
        (TauCeti.Probability.indepFun_of_measurable_blockSigma
          (hY_ind.precomp Subtype.val_injective)
          (fun r _ ↦ hY_meas r) hdisj_sets htuple_block (hW_block (g (Fin.last k)))).symm
      rw [iIndepFun_iff_map_fun_eq_pi_map (fun j ↦ (hW_meas (g j)).aemeasurable)]
      let e : ℝ × (Fin k → ℝ) ≃ᵐ (Fin (k + 1) → ℝ) :=
        { toEquiv := (Fin.snocEquiv fun _ : Fin (k + 1) ↦ ℝ)
          measurable_toFun := Measurable.of_eval fun j ↦ by
            refine Fin.lastCases ?_ (fun a ↦ ?_) j
            · simp only [Fin.snocEquiv, Equiv.coe_fn_mk, Fin.snoc_last]; exact measurable_fst
            · simp only [Fin.snocEquiv, Equiv.coe_fn_mk, Fin.snoc_castSucc]
              exact (measurable_pi_apply a).comp measurable_snd
          measurable_invFun := (measurable_pi_apply (Fin.last k)).prodMk
            (Measurable.of_eval fun a ↦ measurable_pi_apply a.castSucc) }
      have hcomp_eq : (fun ω (j : Fin (k + 1)) ↦ W (g j) ω) =
          e ∘ fun ω ↦ (W (g (Fin.last k)) ω, fun a : Fin k ↦ W (g' a) ω) := by
        ext ω j; refine Fin.lastCases ?_ (fun a ↦ ?_) j
        · simp [e, Fin.snocEquiv]
        · simp [e, Fin.snocEquiv, g']
      have hmap_prev := hind_prev.map_fun_eq_pi_map fun a ↦ (hW_meas (g' a)).aemeasurable
      rw [hcomp_eq, ← Measure.map_map e.measurable
        ((hW_meas _).prodMk (measurable_pi_iff.mpr fun a ↦ hW_meas (g' a))),
        hpair.map_prod_eq_prod_map_map (hW_meas _).aemeasurable
          (measurable_pi_iff.mpr fun a ↦ hW_meas (g' a)).aemeasurable,
        hmap_prev]
      symm
      refine Measure.pi_eq fun s hs ↦ ?_
      rw [Measure.map_apply e.measurable (MeasurableSet.univ_pi hs)]
      have hpre : e ⁻¹' Set.univ.pi s =
          s (Fin.last k) ×ˢ (Set.univ.pi fun a : Fin k ↦ s a.castSucc) := by
        ext ⟨u, v⟩; simp only [Set.mem_preimage, Set.mem_pi, Set.mem_univ, forall_const,
          Set.mem_prod, e, Fin.snocEquiv]
        refine ⟨fun h ↦ ⟨by simpa using h (Fin.last k), fun a ↦ by simpa using h a.castSucc⟩,
          fun ⟨h1, h2⟩ j ↦ Fin.lastCases (by simpa using h1) (fun a ↦ by simpa using h2 a) j⟩
      rw [hpre, Measure.prod_prod, Measure.pi_pi, mul_comm,
        Fin.prod_univ_castSucc (fun j : Fin (k + 1) ↦ (P.map (W (g j))) (s j))]
  refine (hW_indep m id Function.injective_id).congr fun i ↦ ?_
  have hae_sum : ∀ᵐ ω ∂P, ∀ r ∈ Finset.Ico (q i) (q i + Δ i), Y r ω = X (r + 1) ω :=
    ae_ball_iff (Finset.countable_toSet _) |>.mpr fun r _ ↦ (hY_ae r).symm
  filter_upwards [hae_sum] with ω hω
  dsimp only [id_eq, W]
  rw [Finset.sum_congr rfl fun r hr ↦ hω r hr, ← shiftedSum_eq_sum_Ico_succ]

private lemma tendstoInDistribution_gaussianReal_zero_of_tendsto_integral_sq
    {Z : ℕ → Ω → ℝ} {P : Measure Ω} [IsProbabilityMeasure P]
    (hmem : ∀ n, MemLp (Z n) 2 P)
    (hsq : Tendsto (fun n ↦ ∫ ω, (Z n ω) ^ 2 ∂P) atTop (𝓝 0)) :
    TendstoInDistribution Z atTop (id : ℝ → ℝ) (fun _ ↦ P) (gaussianReal 0 0) := by
  have hinMeas : TendstoInMeasure P Z atTop (fun _ : Ω ↦ (0 : ℝ)) := by
    rw [tendstoInMeasure_iff_norm]
    intro ε hε
    have hε2 : 0 < ε ^ 2 := sq_pos_of_pos hε
    have hdom_real : Tendsto (fun n ↦ (ε ^ 2)⁻¹ * ∫ ω, (Z n ω) ^ 2 ∂P) atTop (𝓝 0) := by
      simpa using hsq.const_mul (ε ^ 2)⁻¹
    have hreal : Tendsto (fun n ↦ P.real {ω | ε ≤ ‖Z n ω - 0‖}) atTop (𝓝 0) := by
      refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hdom_real
        (fun _ ↦ measureReal_nonneg) fun n ↦ ?_
      have hS : NullMeasurableSet {ω | ε ≤ ‖Z n ω - 0‖} P := by
        simp only [sub_zero]
        exact nullMeasurableSet_le aemeasurable_const (hmem n).aemeasurable.norm
      have hint : Integrable (fun ω ↦ (Z n ω) ^ 2) P := (hmem n).integrable_sq
      have hle_int : ε ^ 2 * P.real {ω | ε ≤ ‖Z n ω - 0‖} ≤ ∫ ω, (Z n ω) ^ 2 ∂P := by
        calc ε ^ 2 * P.real {ω | ε ≤ ‖Z n ω - 0‖}
            = ∫ _ in {ω | ε ≤ ‖Z n ω - 0‖}, ε ^ 2 ∂P := by
              rw [setIntegral_const, smul_eq_mul, mul_comm]
          _ ≤ ∫ ω in {ω | ε ≤ ‖Z n ω - 0‖}, (Z n ω) ^ 2 ∂P := by
              refine integral_mono_ae (integrable_const _) hint.integrableOn ?_
              filter_upwards [ae_restrict_mem₀ hS] with ω (hω : ε ≤ ‖Z n ω - 0‖)
              rw [sub_zero, Real.norm_eq_abs] at hω
              have hpow := pow_le_pow_left₀ hε.le hω 2
              rwa [sq_abs] at hpow
          _ ≤ ∫ ω, (Z n ω) ^ 2 ∂P :=
              setIntegral_le_integral hint (.of_forall fun ω ↦ sq_nonneg (Z n ω))
      exact (le_inv_mul_iff₀ hε2).mpr (by linarith)
    have hofReal : Tendsto (fun n ↦ ENNReal.ofReal (P.real {ω | ε ≤ ‖Z n ω - 0‖}))
        atTop (𝓝 0) := by simpa only [ENNReal.ofReal_zero] using ENNReal.tendsto_ofReal hreal
    exact hofReal.congr fun _ ↦ MeasureTheory.ofReal_measureReal
  have hdist0 := hinMeas.tendstoInDistribution fun n ↦ (hmem n).aemeasurable
  refine ⟨hdist0.forall_aemeasurable, aemeasurable_id, ?_⟩
  have hlim_eq : (⟨P.map (fun _ : Ω ↦ (0 : ℝ)), inferInstance⟩ : ProbabilityMeasure ℝ) =
      ⟨(gaussianReal 0 0).map (id : ℝ → ℝ), inferInstance⟩ := by
    refine ProbabilityMeasure.toMeasure_injective ?_
    change P.map (fun _ : Ω ↦ (0 : ℝ)) = (gaussianReal 0 0).map id
    rw [Measure.map_const, measure_univ, one_smul, Measure.map_id, gaussianReal_zero_var]
  exact hlim_eq ▸ hdist0.tendsto

private lemma sum_filter_le_sub_eq_indep {m : ℕ} {f : Fin (m + 1) → ℝ} (hf0 : f 0 = 0)
    (k : ℕ) (hk : k < m) :
    ∑ i ∈ Finset.univ.filter (fun i : Fin m ↦ i ≤ ⟨k, hk⟩),
        (f i.succ - f i.castSucc) = f ⟨k + 1, Nat.succ_lt_succ hk⟩ := by
  induction k with
  | zero =>
    have hflt : Finset.univ.filter (fun i : Fin m ↦ i ≤ ⟨0, hk⟩) = {⟨0, hk⟩} := by
      ext i; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton,
        Fin.le_def, Fin.ext_iff]; omega
    rw [hflt, Finset.sum_singleton, show (⟨0, hk⟩ : Fin m).castSucc = 0 by ext; simp,
      show (⟨0, hk⟩ : Fin m).succ = ⟨1, Nat.succ_lt_succ hk⟩ by ext; simp, hf0, sub_zero]
  | succ k ih =>
    have hk' : k < m := Nat.lt_of_succ_lt hk
    have hflt : Finset.univ.filter (fun i : Fin m ↦ i ≤ ⟨k + 1, hk⟩) =
        insert ⟨k + 1, hk⟩ (Finset.univ.filter (fun i : Fin m ↦ i ≤ ⟨k, hk'⟩)) := by
      ext i; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
        Fin.le_def, Fin.ext_iff]; omega
    have hnot : (⟨k + 1, hk⟩ : Fin m) ∉ Finset.univ.filter (fun i : Fin m ↦ i ≤ ⟨k, hk'⟩) := by
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Fin.le_def]; omega
    rw [hflt, Finset.sum_insert hnot, ih hk',
      show (⟨k + 1, hk⟩ : Fin m).castSucc = ⟨k + 1, Nat.succ_lt_succ hk'⟩ by ext; simp,
      show (⟨k + 1, hk⟩ : Fin m).succ = ⟨k + 2, Nat.succ_lt_succ hk⟩ by ext; simp]; ring

private lemma tendstoInDistribution_indep_increment_coord
    {X : ℕ → Ω → ℝ} {P : Measure Ω} [IsProbabilityMeasure P]
    (hind : IsIndepSeq X P) (hcent : IsCenteredSeq X P) (hL2 : IsL2Seq X P)
    (hpos : ∀ᶠ n in atTop, 0 < partialStdDev X P n)
    (hlind : IsFullLindeberg X P) {a : ℝ → ℝ} (ha : HasVarianceProfile X P a)
    {s₁ s₂ : ℝ} (hs₁ : s₁ ∈ Set.Icc (0 : ℝ) 1) (hs₂ : s₂ ∈ Set.Ioc (0 : ℝ) 1) (hs₁₂ : s₁ < s₂) :
    TendstoInDistribution
      (fun (n : ℕ) ω ↦ shiftedSum X ⌊(n : ℝ) * s₁⌋₊ (⌊(n : ℝ) * s₂⌋₊ - ⌊(n : ℝ) * s₁⌋₊) ω /
        partialStdDev X P n)
      atTop
      (fun ω₀ ↦ gluedWienerProcess (Real.toNNReal (a s₂)) ω₀ -
        gluedWienerProcess (Real.toNNReal (a s₁)) ω₀)
      (fun _ ↦ P) stdWienerInfinitePi := by
  have hassoc : IsAssociatedSeq X P := hind.isAssociatedSeq_of_isL2Seq hL2
  have ha0 : a 0 = 0 := ha.apply_zero
  have ha_mono : MonotoneOn a (Set.Icc 0 1) := ha.monotoneOn hL2 hassoc
  have hs₂_Icc : s₂ ∈ Set.Icc (0 : ℝ) 1 := ⟨hs₂.1.le, hs₂.2⟩
  have ha₁_nn : 0 ≤ a s₁ := ha0 ▸ ha_mono ⟨le_rfl, zero_le_one⟩ hs₁ hs₁.1
  have ha₂_nn : 0 ≤ a s₂ := ha0 ▸ ha_mono ⟨le_rfl, zero_le_one⟩ hs₂_Icc hs₂_Icc.1
  have hτ_le : Real.toNNReal (a s₁) ≤ Real.toNNReal (a s₂) :=
    Real.toNNReal_mono (ha_mono hs₁ hs₂_Icc hs₁₂.le)
  let q : ℕ → ℕ := fun n ↦ ⌊(n : ℝ) * s₁⌋₊
  let Δ : ℕ → ℕ := fun n ↦ ⌊(n : ℝ) * s₂⌋₊ - ⌊(n : ℝ) * s₁⌋₊
  let Z : ℕ → Ω → ℝ := fun n ω ↦ shiftedSum X (q n) (Δ n) ω / partialStdDev X P n
  let ΔW : (ℕ → C(unitInterval, ℝ)) → ℝ := fun ω₀ ↦
    gluedWienerProcess (Real.toNNReal (a s₂)) ω₀ - gluedWienerProcess (Real.toNNReal (a s₁)) ω₀
  let vi : ℝ≥0 := Real.toNNReal (a s₂) - Real.toNNReal (a s₁)
  have hΔW_meas : AEMeasurable ΔW stdWienerInfinitePi :=
    (isPreBrownianReal_gluedWienerProcess.aemeasurable _).sub
      (isPreBrownianReal_gluedWienerProcess.aemeasurable _)
  have hZ_meas : ∀ n, AEMeasurable (Z n) P := fun n ↦ by
    dsimp only [Z]; simp_rw [shiftedSum_def]
    exact (Finset.aemeasurable_fun_sum _ fun k hk ↦
      hL2.aemeasurable (one_le_of_mem_Ioc_window hk)).div_const _
  have hΔW_law : HasLaw ΔW (gaussianReal 0 vi) stdWienerInfinitePi :=
    hasLaw_sub_gluedWienerProcess hτ_le
  have hvi_coe : (vi : ℝ) = a s₂ - a s₁ := by
    dsimp only [vi]
    rw [NNReal.coe_sub hτ_le, Real.coe_toNNReal _ ha₂_nn, Real.coe_toNNReal _ ha₁_nn]
  have hvar_ratio : Tendsto (fun n ↦ shiftedVar X P (q n) (Δ n) / partialVar X P n)
      atTop (𝓝 (a s₂ - a s₁)) := by
    refine ((ha s₂ hs₂_Icc).sub (ha s₁ hs₁)).congr fun n ↦ ?_
    rw [← sub_div, partialVar_sub_partialVar_eq_shiftedVar hcent hL2 hind
      (Nat.floor_le_floor (mul_le_mul_of_nonneg_left hs₁₂.le (Nat.cast_nonneg n)))]
  rcases eq_or_lt_of_le (sub_nonneg.mpr (ha_mono hs₁ hs₂_Icc hs₁₂.le)) with hzero | hgt
  · have hvi0 : vi = 0 := NNReal.coe_eq_zero.mp (hvi_coe.trans hzero.symm)
    have hsq_zero : Tendsto (fun n ↦ ∫ ω, (Z n ω) ^ 2 ∂P) atTop (𝓝 0) := by
      rw [← hzero] at hvar_ratio
      refine hvar_ratio.congr' ?_
      filter_upwards [hpos] with n _
      dsimp only [Z]; simp_rw [div_pow, div_eq_mul_inv]
      rw [integral_mul_const, ← shiftedVar_eq_integral_sq hcent hL2, sq_partialStdDev,
        ← div_eq_mul_inv]
    have hmem_Z : ∀ n, MemLp (Z n) 2 P := fun n ↦ by
      rw [show Z n = fun ω ↦ (partialStdDev X P n)⁻¹ * shiftedSum X (q n) (Δ n) ω by
        ext; dsimp only [Z]; rw [div_eq_inv_mul]]
      exact (hL2.memLp_shiftedSum (q n) (Δ n)).const_mul _
    have hg0 := tendstoInDistribution_gaussianReal_zero_of_tendsto_integral_sq hmem_Z hsq_zero
    refine ⟨hg0.forall_aemeasurable, hΔW_meas, ?_⟩
    have hlim_eq : (⟨(gaussianReal 0 0).map (id : ℝ → ℝ), inferInstance⟩ : ProbabilityMeasure ℝ) =
        ⟨stdWienerInfinitePi.map ΔW, inferInstance⟩ :=
      ProbabilityMeasure.toMeasure_injective (Measure.map_id.trans (hvi0 ▸ hΔW_law.map_eq.symm))
    exact hlim_eq ▸ hg0.tendsto
  · have hqΔ_eq : ∀ n, q n + Δ n = ⌊(n : ℝ) * s₂⌋₊ := fun n ↦
      Nat.add_sub_of_le (Nat.floor_le_floor (mul_le_mul_of_nonneg_left hs₁₂.le (Nat.cast_nonneg n)))
    have hs_pos : ∀ᶠ n in atTop, 0 < shiftedStdDev X P (q n) (Δ n) := by
      refine (((tendsto_order.mp hvar_ratio).1 ((a s₂ - a s₁) / 2)
        (half_lt_self hgt)).and hpos).mono fun n ⟨hn, _⟩ ↦ Real.sqrt_pos.mpr ?_
      by_contra hle; push Not at hle
      rw [le_antisymm hle (shiftedVar_nonneg _ _ _ _), zero_div] at hn; linarith
    have hatTop_qΔ : Tendsto (fun n ↦ q n + Δ n) atTop atTop := by
      refine Filter.tendsto_atTop_atTop.mpr fun M ↦ ?_
      obtain ⟨N, hN⟩ := exists_nat_gt (((M : ℝ) + 1) / s₂)
      refine ⟨N, fun n hn ↦ ?_⟩
      rw [hqΔ_eq n]
      have h1 : (M : ℝ) + 1 < (n : ℝ) * s₂ :=
        (div_lt_iff₀ hs₂.1).mp (hN.trans_le (Nat.cast_le.mpr hn))
      exact (Nat.cast_lt.mp (by linarith [Nat.lt_floor_add_one ((n : ℝ) * s₂)] :
        (M : ℝ) < (⌊(n : ℝ) * s₂⌋₊ : ℝ))).le
    let c : ℝ := √(vi : ℝ)
    have hc_pos : 0 < c := Real.sqrt_pos.mpr (hvi_coe ▸ hgt)
    have hdom : ∃ ν > 0, ∀ᶠ n in atTop,
        partialStdDev X P (q n + Δ n) ≤ ν * shiftedStdDev X P (q n) (Δ n) := by
      refine ⟨2 / c, div_pos zero_lt_two hc_pos, ?_⟩
      filter_upwards [(tendsto_order.mp hvar_ratio).1 ((vi : ℝ) / 4) (by rw [hvi_coe]; linarith),
        hpos] with n hn hp
      have hle_n : q n + Δ n ≤ n := by
        rw [hqΔ_eq n]
        exact Nat.floor_le_of_le (mul_le_of_le_one_right (Nat.cast_nonneg n) hs₂.2)
      have hp_var_pos : 0 < partialVar X P n := by rw [← sq_partialStdDev]; exact sq_pos_of_pos hp
      have hsq_le : partialVar X P n ≤ (2 / c) ^ 2 * shiftedVar X P (q n) (Δ n) := by
        have h1 : (vi : ℝ) / 4 * partialVar X P n < shiftedVar X P (q n) (Δ n) :=
          (lt_div_iff₀ hp_var_pos).mp hn
        rw [div_pow, show (2 : ℝ) ^ 2 = 4 by norm_num, Real.sq_sqrt (hvi_coe ▸ hgt.le),
          div_mul_eq_mul_div, le_div_iff₀ (hvi_coe ▸ hgt : 0 < (vi : ℝ))]
        linarith
      have hstd_le : partialStdDev X P n ≤ 2 / c * shiftedStdDev X P (q n) (Δ n) := by
        have h1 := Real.sqrt_le_sqrt hsq_le
        rwa [Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq (div_pos zero_lt_two hc_pos).le,
          ← partialStdDev_def, ← shiftedStdDev_def] at h1
      exact (Real.sqrt_le_sqrt (partialVar_mono hL2 hassoc hle_n)).trans hstd_le
    have hclt_block := ((tendsto_shiftedMaxVarRatio_and_shiftedSum_iff_shiftedLindeberg
      hind hcent hL2 hs_pos).mpr
        (tendsto_shiftedLindeberg_of_isFullLindeberg hL2 hassoc hatTop_qΔ hs_pos hdom hlind)).2
    have hscale_tendsto : Tendsto
        (fun n ↦ shiftedStdDev X P (q n) (Δ n) / partialStdDev X P n) atTop (𝓝 c) := by
      have hsq := (Real.continuous_sqrt.tendsto _).comp hvar_ratio
      rw [← hvi_coe] at hsq
      exact hsq.congr fun n ↦ by
        dsimp only [Function.comp_def]
        rw [Real.sqrt_div (shiftedVar_nonneg _ _ _ _), ← shiftedStdDev_def, ← partialStdDev_def]
    have hscale_inMeas : TendstoInMeasure P
        (fun n (_ : Ω) ↦ shiftedStdDev X P (q n) (Δ n) / partialStdDev X P n)
        atTop (fun _ ↦ c) := by
      rw [tendstoInMeasure_iff_norm]; intro ε hε
      refine tendsto_const_nhds.congr' ?_
      filter_upwards [(tendsto_iff_norm_sub_tendsto_zero.mp hscale_tendsto).eventually
        (gt_mem_nhds hε)] with n hn
      exact ((congrArg P (Set.eq_empty_of_forall_notMem fun _ hge ↦ hn.not_ge hge)).trans
        measure_empty).symm
    have hslutsky := hclt_block.continuous_comp_prodMk_of_tendstoInMeasure_const
      continuous_mul hscale_inMeas (fun _ ↦ aemeasurable_const)
    have hgauss_scale : HasLaw (fun x : ℝ ↦ x * c) (gaussianReal 0 vi) (gaussianReal 0 1) := by
      have h1 := gaussianReal_const_mul (HasLaw.id (μ := gaussianReal 0 1)) c
      rw [mul_zero, show NNReal.mk (c ^ 2) (sq_nonneg c) * 1 = vi by
        ext; simp [c, Real.sq_sqrt vi.coe_nonneg]] at h1
      exact h1.congr (.of_forall fun x ↦ by dsimp only [id_eq]; exact mul_comm x c)
    refine ⟨hZ_meas, hΔW_meas, ?_⟩
    have hlim_eq : (⟨(gaussianReal 0 1).map (fun x : ℝ ↦ id x * c), inferInstance⟩ :
          ProbabilityMeasure ℝ) = ⟨stdWienerInfinitePi.map ΔW, inferInstance⟩ :=
      ProbabilityMeasure.toMeasure_injective (hgauss_scale.map_eq.trans hΔW_law.map_eq.symm)
    refine (hlim_eq ▸ hslutsky.tendsto).congr' ?_
    filter_upwards [hs_pos] with n hs
    exact ProbabilityMeasure.toMeasure_injective (congrArg (fun f ↦ P.map f)
      (funext fun ω ↦ by dsimp only [q, Δ] at hs ⊢; field_simp [hs.ne']))

/-- **Non-stationary finite-dimensional invariance principle for independent sequences**: if `X`
is a mutually independent, centered, square-integrable 1-indexed sequence with eventually positive
`partialStdDev X P n` satisfying `IsFullLindeberg X P` and `HasVarianceProfile X P a`, then
`partialSumProcess X P` converges in finite-dimensional distributions on `[0, 1]` to a
time-changed Wiener process `t ↦ W (Real.toNNReal (a t))`. -/
theorem tendstoFDDTimeChangedWiener_of_indep_lindeberg
    {X : ℕ → Ω → ℝ} {P : Measure Ω} [IsProbabilityMeasure P]
    (hind : IsIndepSeq X P) (hcent : IsCenteredSeq X P) (hL2 : IsL2Seq X P)
    (hpos : ∀ᶠ n in atTop, 0 < partialStdDev X P n)
    (hlind : IsFullLindeberg X P) {a : ℝ → ℝ} (ha : HasVarianceProfile X P a) :
    TendstoFDDTimeChangedWiener (partialSumProcess X P) P a := by
  have hassoc : IsAssociatedSeq X P := hind.isAssociatedSeq_of_isL2Seq hL2
  have ha0 : a 0 = 0 := ha.apply_zero
  have ha_mono : MonotoneOn a (Set.Icc 0 1) := ha.monotoneOn hL2 hassoc
  refine @tendstoFDDTimeChangedWiener_of_strictMono_Ioc Ω _ _ P _ a ha0.le
    (fun n ↦ .of_forall (partialSumProcess_zero_right X P n))
    (ℕ → C(unitInterval, ℝ)) inferInstance stdWienerInfinitePi inferInstance gluedWienerProcess
    isPreBrownianReal_gluedWienerProcess fun m s hs_mono hs_mem ↦ ?_
  let s₀ : Fin (m + 1) → ℝ := Fin.cases 0 s
  have hs₀_mem : ∀ j : Fin (m + 1), s₀ j ∈ Set.Icc (0 : ℝ) 1 :=
    Fin.cases ⟨le_rfl, zero_le_one⟩ fun i ↦ ⟨(hs_mem i).1.le, (hs_mem i).2⟩
  have hs₀_strict : StrictMono s₀ := by
    intro j₁ j₂
    refine Fin.cases ?_ (fun i₁ ↦ ?_) j₁
    · refine Fin.cases (fun h ↦ (lt_irrefl (0 : Fin (m + 1)) h).elim)
        (fun i₂ _ ↦ by simpa [s₀] using (hs_mem i₂).1) j₂
    · refine Fin.cases (fun h ↦ (Fin.not_lt_zero _ h).elim)
        (fun i₂ h ↦ by simpa [s₀] using hs_mono (Fin.succ_lt_succ_iff.mp h)) j₂
  let q : ℕ → Fin m → ℕ := fun n i ↦ ⌊(n : ℝ) * s₀ i.castSucc⌋₊
  let Δ : ℕ → Fin m → ℕ := fun n i ↦ ⌊(n : ℝ) * s₀ i.succ⌋₊ - ⌊(n : ℝ) * s₀ i.castSucc⌋₊
  let Z : ℕ → Ω → (Fin m → ℝ) := fun n ω i ↦
    shiftedSum X (q n i) (Δ n i) ω / partialStdDev X P n
  let τ : Fin (m + 1) → ℝ≥0 := fun j ↦ Real.toNNReal (a (s₀ j))
  have hτ_mono : Monotone τ := fun j₁ j₂ hj ↦
    Real.toNNReal_mono (ha_mono (hs₀_mem j₁) (hs₀_mem j₂) (hs₀_strict.monotone hj))
  let W₀ := gluedWienerProcess
  let P₀ := stdWienerInfinitePi
  let ΔW : (ℕ → C(unitInterval, ℝ)) → (Fin m → ℝ) :=
    fun ω₀ i ↦ W₀ (τ i.succ) ω₀ - W₀ (τ i.castSucc) ω₀
  have hZ_indep : ∀ n, iIndepFun (fun i ω ↦ Z n ω i) P := fun n ↦ by
    refine iIndepFun_shiftedSum_fin_of_disjoint hind (fun _ hk ↦ hL2.aemeasurable hk)
      (q n) (Δ n) (fun i₁ i₂ hne ↦ ?_) (partialStdDev X P n)
    change Disjoint (Finset.Ico (q n i₁) (q n i₁ + Δ n i₁))
      (Finset.Ico (q n i₂) (q n i₂ + Δ n i₂))
    have hle_floor : ∀ i : Fin m, q n i + Δ n i = ⌊(n : ℝ) * s₀ i.succ⌋₊ := fun i ↦
      Nat.add_sub_of_le (Nat.floor_le_floor (mul_le_mul_of_nonneg_left
        (hs₀_strict i.castSucc_lt_succ).le (Nat.cast_nonneg n)))
    rcases lt_trichotomy i₁ i₂ with hlt | rfl | hgt
    · rw [Finset.disjoint_left]; intro r hr₁ hr₂
      rw [hle_floor i₁, Finset.mem_Ico] at hr₁; rw [Finset.mem_Ico] at hr₂
      have hmid : ⌊(n : ℝ) * s₀ i₁.succ⌋₊ ≤ ⌊(n : ℝ) * s₀ i₂.castSucc⌋₊ :=
        Nat.floor_le_floor (mul_le_mul_of_nonneg_left
          (hs₀_strict.monotone (Fin.succ_le_castSucc_iff.mpr hlt)) (Nat.cast_nonneg n))
      dsimp [q] at hr₂; omega
    · exact (hne rfl).elim
    · rw [Finset.disjoint_left]; intro r hr₁ hr₂
      rw [Finset.mem_Ico] at hr₁; rw [hle_floor i₂, Finset.mem_Ico] at hr₂
      have hmid : ⌊(n : ℝ) * s₀ i₂.succ⌋₊ ≤ ⌊(n : ℝ) * s₀ i₁.castSucc⌋₊ :=
        Nat.floor_le_floor (mul_le_mul_of_nonneg_left
          (hs₀_strict.monotone (Fin.succ_le_castSucc_iff.mpr hgt)) (Nat.cast_nonneg n))
      dsimp [q] at hr₁; omega
  have hΔW_indep : iIndepFun (fun i ω₀ ↦ ΔW ω₀ i) P₀ :=
    hasIndepIncrements_gluedWienerProcess m τ hτ_mono
  have hZ_meas : ∀ n i, AEMeasurable (fun ω ↦ Z n ω i) P := fun n i ↦ by
    dsimp only [Z]; simp_rw [shiftedSum_def]
    exact (Finset.aemeasurable_fun_sum _ fun k hk ↦
      hL2.aemeasurable (one_le_of_mem_Ioc_window hk)).div_const _
  have hΔW_meas : ∀ i, AEMeasurable (fun ω₀ ↦ ΔW ω₀ i) P₀ := fun i ↦
    (isPreBrownianReal_gluedWienerProcess.aemeasurable _).sub
      (isPreBrownianReal_gluedWienerProcess.aemeasurable _)
  have hcoord : ∀ i : Fin m,
      TendstoInDistribution (fun n ω ↦ Z n ω i) atTop (fun ω₀ ↦ ΔW ω₀ i) (fun _ ↦ P) P₀ :=
    fun i ↦ tendstoInDistribution_indep_increment_coord hind hcent hL2 hpos hlind ha
      (hs₀_mem i.castSucc) (hs_mem i) (hs₀_strict i.castSucc_lt_succ)
  have hZ_lp_dist : TendstoInDistribution (fun n ω ↦ toLp 2 (Z n ω)) atTop
      (fun ω₀ ↦ toLp 2 (ΔW ω₀)) (fun _ ↦ P) P₀ := by
    refine TendstoInDistribution.of_tendsto_charFun
      (fun n ↦ (PiLp.continuous_toLp 2 _).measurable.comp_aemeasurable
        (aemeasurable_pi_iff.mpr (hZ_meas n)))
      ((PiLp.continuous_toLp 2 _).measurable.comp_aemeasurable
        (aemeasurable_pi_iff.mpr hΔW_meas)) fun ξ ↦ ?_
    simp_rw [fun n ↦ (iIndepFun_iff_charFun_pi (hZ_meas n)).mp (hZ_indep n) ξ,
      (iIndepFun_iff_charFun_pi hΔW_meas).mp hΔW_indep ξ]
    exact tendsto_finsetProd Finset.univ fun i _ ↦ (hcoord i).tendsto_charFun (ξ i)
  let A : EuclideanSpace ℝ (Fin m) → (Fin m → ℝ) :=
    fun z j ↦ ∑ i ∈ Finset.univ.filter (· ≤ j), z.ofLp i
  have hcomp := hZ_lp_dist.continuous_comp (continuous_pi fun j ↦ by fun_prop : Continuous A)
  have hAZ_eq : ∀ n ω, (A ∘ fun ω' ↦ toLp 2 (Z n ω')) ω =
      fun j : Fin m ↦ partialSumProcess X P n (s j) ω := fun n ω ↦ by
    ext j
    change (∑ i ∈ Finset.univ.filter (· ≤ j),
        shiftedSum X (q n i) (Δ n i) ω / partialStdDev X P n) =
      partialSumProcess X P n (s j) ω
    rw [← Finset.sum_div, partialSumProcess_eq_div]; congr 1
    let f : Fin (m + 1) → ℝ := fun r ↦ partialSum X ⌊(n : ℝ) * s₀ r⌋₊ ω
    have hf0 : f 0 = 0 := by
      dsimp only [f, s₀]; rw [Fin.cases_zero, mul_zero, Nat.floor_zero, partialSum_zero]
    have hterm : ∀ i : Fin m, shiftedSum X (q n i) (Δ n i) ω = f i.succ - f i.castSucc := fun i ↦
      (partialSum_sub_partialSum X (Nat.floor_le_floor (mul_le_mul_of_nonneg_left
        (hs₀_strict i.castSucc_lt_succ).le (Nat.cast_nonneg n))) ω).symm
    simp_rw [hterm]; simpa [f, s₀] using sum_filter_le_sub_eq_indep hf0 j.1 j.2
  have hAW_eq : ∀ ω₀, (A ∘ fun ω₀' ↦ toLp 2 (ΔW ω₀')) ω₀ =
      fun j : Fin m ↦ W₀ (Real.toNNReal (a (s j))) ω₀ := fun ω₀ ↦ by
    ext j
    change (∑ i ∈ Finset.univ.filter (· ≤ j), (W₀ (τ i.succ) ω₀ - W₀ (τ i.castSucc) ω₀)) =
      W₀ (Real.toNNReal (a (s j))) ω₀
    let f : Fin (m + 1) → ℝ := fun r ↦ W₀ (τ r) ω₀
    have hf0 : f 0 = 0 := by
      dsimp only [f, W₀, τ, s₀]
      rw [Fin.cases_zero, ha0, Real.toNNReal_zero, gluedWienerProcess_zero]
    simpa [f, τ, s₀] using sum_filter_le_sub_eq_indep hf0 j.1 j.2
  exact hcomp.congr (fun n ↦ .of_forall (hAZ_eq n)) (.of_forall hAW_eq)

end IndependentInvariancePrinciple

/-! ### 5. Non-stationary independent product Rademacher witness (`a(t) = t^3`) -/

section NonStationaryWitness

/-- Infinite product of `TauCeti.Probability.rademacherMeasure` on `ℕ → ℝ`. -/
def rademacherInfinitePi : Measure (ℕ → ℝ) :=
  Measure.infinitePi fun _ : ℕ ↦ TauCeti.Probability.rademacherMeasure

/-- `rademacherInfinitePi` is a probability measure on `ℕ → ℝ`. -/
instance instIsProbabilityMeasureRademacherInfinitePi :
    IsProbabilityMeasure rademacherInfinitePi := by
  dsimp [rademacherInfinitePi]; infer_instance

/-- Weighted non-stationary Rademacher sequence `X_k(ω) = k * ω_k` on `ℕ → ℝ`. -/
def weightedRademacherSeq (k : ℕ) (ω : ℕ → ℝ) : ℝ :=
  (k : ℝ) * ω k

private lemma sum_sq_Icc_eq (m : ℕ) :
    ∑ k ∈ Finset.Icc 1 m, (k : ℝ) ^ 2 =
      (m : ℝ) * ((m : ℝ) + 1) * (2 * (m : ℝ) + 1) / 6 := by
  induction m with
  | zero => simp
  | succ m ih =>
    have hIcc : Finset.Icc 1 (m + 1) = insert (m + 1) (Finset.Icc 1 m) := by
      ext k; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
    have hnot : m + 1 ∉ Finset.Icc 1 m := by simp
    rw [hIcc, Finset.sum_insert hnot, ih]; push_cast; ring

private lemma sum_fourth_Icc_le (m : ℕ) :
    ∑ k ∈ Finset.Icc 1 m, (k : ℝ) ^ 4 ≤ (m : ℝ) ^ 5 := by
  calc ∑ k ∈ Finset.Icc 1 m, (k : ℝ) ^ 4
      ≤ ∑ _k ∈ Finset.Icc 1 m, (m : ℝ) ^ 4 :=
        Finset.sum_le_sum fun k hk ↦ pow_le_pow_left₀ (Nat.cast_nonneg k)
          (Nat.cast_le.mpr (Finset.mem_Icc.mp hk).2) 4
    _ = (m : ℝ) ^ 5 := by
        rw [Finset.sum_const, Nat.card_Icc, Nat.add_sub_cancel, nsmul_eq_mul]; ring

private lemma isIndepSeq_weightedRademacherSeq :
    IsIndepSeq weightedRademacherSeq rademacherInfinitePi := by
  rw [isIndepSeq_iff]
  have heval := TauCeti.Probability.iIndepFun_eval_infinitePi
    (fun _ : ℕ ↦ TauCeti.Probability.rademacherMeasure)
  have hpre := heval.precomp (g := fun r : ℕ ↦ r + 1) (fun a b (h : a + 1 = b + 1) ↦ by omega)
  exact hpre.comp (fun r x ↦ ((r + 1 : ℕ) : ℝ) * x) fun _ ↦ measurable_const_mul _

private lemma hasLaw_eval_rademacherInfinitePi (k : ℕ) :
    HasLaw (fun ω : ℕ → ℝ ↦ ω k) TauCeti.Probability.rademacherMeasure rademacherInfinitePi :=
  ⟨(measurable_pi_apply k).aemeasurable,
    Measure.infinitePi_map_eval (fun _ : ℕ ↦ TauCeti.Probability.rademacherMeasure) k⟩

private lemma isCenteredSeq_weightedRademacherSeq :
    IsCenteredSeq weightedRademacherSeq rademacherInfinitePi := fun k _ ↦ by
  dsimp only [weightedRademacherSeq]
  rw [integral_const_mul, (hasLaw_eval_rademacherInfinitePi k).integral_eq,
    TauCeti.Probability.integral_id_rademacherMeasure, mul_zero]

private lemma memLp_four_weightedRademacherSeq (k : ℕ) :
    MemLp (weightedRademacherSeq k) (ENNReal.ofReal (2 + 2)) rademacherInfinitePi := by
  refine MemLp.of_bound ((measurable_const.mul (measurable_pi_apply k)).aestronglyMeasurable)
    (k : ℝ) ?_
  have hae_one : ∀ᵐ x ∂TauCeti.Probability.rademacherMeasure, ‖x‖ ≤ 1 := by
    rw [ae_iff]
    have hsub : {x : ℝ | ¬ ‖x‖ ≤ 1} ⊆ ({(-1 : ℝ), 1} : Set ℝ)ᶜ := fun x hx hmem ↦ by
      rcases Set.mem_insert_iff.mp hmem with rfl | h1
      · simp at hx
      · rw [Set.mem_singleton_iff.mp h1] at hx; simp at hx
    refine measure_mono_null hsub ?_
    rw [TauCeti.Probability.rademacherMeasure_eq]; simp
  have hae_coord : ∀ᵐ ω ∂rademacherInfinitePi, ‖ω k‖ ≤ 1 :=
    (ae_map_iff (measurable_pi_apply k).aemeasurable
      (measurableSet_le measurable_norm measurable_const)).mp
      ((hasLaw_eval_rademacherInfinitePi k).map_eq.symm ▸ hae_one)
  filter_upwards [hae_coord] with ω hω
  dsimp only [weightedRademacherSeq]
  rw [norm_mul, Real.norm_of_nonneg (Nat.cast_nonneg k)]
  exact mul_le_of_le_one_right (Nat.cast_nonneg k) hω

private lemma isL2Seq_weightedRademacherSeq :
    IsL2Seq weightedRademacherSeq rademacherInfinitePi :=
  fun k _ ↦ memLp_two_of_memLp_two_add zero_lt_two (memLp_four_weightedRademacherSeq k)

private lemma termSecondMoment_weightedRademacherSeq (k : ℕ) :
    termSecondMoment weightedRademacherSeq rademacherInfinitePi k = (k : ℝ) ^ 2 := by
  rw [termSecondMoment_def]
  dsimp only [weightedRademacherSeq]; simp_rw [mul_pow]; rw [integral_const_mul]
  have h1 := integral_map (measurable_pi_apply k).aemeasurable
    (continuous_pow 2).aestronglyMeasurable (μ := rademacherInfinitePi)
  rw [(hasLaw_eval_rademacherInfinitePi k).map_eq,
    TauCeti.Probability.integral_pow_rademacherMeasure 2] at h1
  have hint_sq : ∫ ω, (ω k) ^ 2 ∂rademacherInfinitePi = 1 := by simpa using h1.symm
  rw [hint_sq, mul_one]

private lemma partialVar_weightedRademacherSeq (m : ℕ) :
    partialVar weightedRademacherSeq rademacherInfinitePi m =
      (m : ℝ) * ((m : ℝ) + 1) * (2 * (m : ℝ) + 1) / 6 := by
  rw [partialVar_eq_sum_termSecondMoment isCenteredSeq_weightedRademacherSeq
    isL2Seq_weightedRademacherSeq isIndepSeq_weightedRademacherSeq m]
  simp_rw [termSecondMoment_weightedRademacherSeq]; exact sum_sq_Icc_eq m

private lemma integral_abs_fourth_weightedRademacherSeq (k : ℕ) :
    ∫ ω, |weightedRademacherSeq k ω| ^ (2 + (2 : ℝ)) ∂rademacherInfinitePi = (k : ℝ) ^ 4 := by
  have hrpow : ∀ x : ℝ, |x| ^ (2 + (2 : ℝ)) = x ^ 4 := fun x ↦ by
    rw [show (2 + (2 : ℝ)) = ((4 : ℕ) : ℝ) by norm_num, Real.rpow_natCast,
      show |x| ^ 4 = (|x| ^ 2) ^ 2 by ring, sq_abs]; ring
  simp_rw [hrpow, weightedRademacherSeq, mul_pow]; rw [integral_const_mul]
  have h1 := integral_map (measurable_pi_apply k).aemeasurable
    (continuous_pow 4).aestronglyMeasurable (μ := rademacherInfinitePi)
  rw [(hasLaw_eval_rademacherInfinitePi k).map_eq,
    TauCeti.Probability.integral_pow_rademacherMeasure 4, ite_eq_left ⟨2, rfl⟩] at h1
  rw [h1.symm, mul_one]

private lemma tendsto_fullLyapunov_weightedRademacherSeq :
    Tendsto (movingLyapunovRatio weightedRademacherSeq rademacherInfinitePi (fun _ ↦ 0) 2)
      atTop (𝓝 0) := by
  have hinv : Tendsto (fun n : ℕ ↦ (9 : ℝ) * (n : ℝ)⁻¹) atTop (𝓝 0) := by
    simpa using (tendsto_inv_atTop_zero.comp tendsto_natCast_atTop_atTop).const_mul (9 : ℝ)
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hinv
    (Eventually.of_forall fun n ↦ movingLyapunovRatio_nonneg _ _ _ _ n) ?_
  filter_upwards [eventually_ge_atTop 1] with n hn
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  rw [movingLyapunovRatio_def, movingStdDev_zero_shift, zero_add]
  have hpvar_ge : (n : ℝ) ^ 3 / 3 ≤ partialVar weightedRademacherSeq rademacherInfinitePi n := by
    rw [partialVar_weightedRademacherSeq]; nlinarith [sq_nonneg (n : ℝ)]
  have hstd_fourth :
      partialStdDev weightedRademacherSeq rademacherInfinitePi n ^ (2 + (2 : ℝ)) =
        (partialVar weightedRademacherSeq rademacherInfinitePi n) ^ 2 := by
    rw [show (2 + (2 : ℝ)) = ((4 : ℕ) : ℝ) by norm_num, Real.rpow_natCast,
      show partialStdDev weightedRademacherSeq rademacherInfinitePi n ^ 4 =
        (partialStdDev weightedRademacherSeq rademacherInfinitePi n ^ 2) ^ 2 by ring,
      sq_partialStdDev]
  have hIoc_eq : Finset.Ioc 0 n = Finset.Icc 1 n := by
    ext k; simp only [Finset.mem_Ioc, Finset.mem_Icc]; omega
  rw [hstd_fourth, hIoc_eq]; simp_rw [integral_abs_fourth_weightedRademacherSeq]
  have hinv_le : ((partialVar weightedRademacherSeq rademacherInfinitePi n) ^ 2)⁻¹ ≤
      (((n : ℝ) ^ 3 / 3) ^ 2)⁻¹ :=
    inv_anti₀ (by positivity) (pow_le_pow_left₀ (by positivity) hpvar_ge 2)
  calc ((partialVar weightedRademacherSeq rademacherInfinitePi n) ^ 2)⁻¹ *
        ∑ k ∈ Finset.Icc 1 n, (k : ℝ) ^ 4
      ≤ (((n : ℝ) ^ 3 / 3) ^ 2)⁻¹ * (n : ℝ) ^ 5 :=
        mul_le_mul hinv_le (sum_fourth_Icc_le n)
          (Finset.sum_nonneg fun _ _ ↦ by positivity) (by positivity)
    _ = 9 * (n : ℝ)⁻¹ := by field_simp [hn_pos.ne']; ring

private lemma isFullLindeberg_weightedRademacherSeq :
    IsFullLindeberg weightedRademacherSeq rademacherInfinitePi := by
  have hpos : ∀ᶠ n in atTop,
      0 < movingStdDev weightedRademacherSeq rademacherInfinitePi (fun _ ↦ 0) n := by
    filter_upwards [eventually_ge_atTop 1] with n hn
    rw [movingStdDev_zero_shift, partialStdDev_def, partialVar_weightedRademacherSeq]
    have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
    exact Real.sqrt_pos.mpr (by positivity)
  have hclt := tendstoInDistribution_movingSum_of_lyapunov isIndepSeq_weightedRademacherSeq
    isCenteredSeq_weightedRademacherSeq zero_lt_two (fun k _ ↦ memLp_four_weightedRademacherSeq k)
    hpos tendsto_fullLyapunov_weightedRademacherSeq
  have hmax : Tendsto (movingMaxVarRatio weightedRademacherSeq rademacherInfinitePi (fun _ ↦ 0))
      atTop (𝓝 0) := by
    have hdom : Tendsto (fun n : ℕ ↦ (3 : ℝ) * (n : ℝ)⁻¹) atTop (𝓝 0) := by
      simpa using (tendsto_inv_atTop_zero.comp tendsto_natCast_atTop_atTop).const_mul (3 : ℝ)
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hdom
      (Eventually.of_forall fun n ↦ by
        rw [movingMaxVarRatio_def]; exact (Finset.le_fold_max 0).mpr (.inl le_rfl)) ?_
    filter_upwards [eventually_ge_atTop 1] with n hn
    have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
    have hpvar_ge : (n : ℝ) ^ 3 / 3 ≤ partialVar weightedRademacherSeq rademacherInfinitePi n := by
      rw [partialVar_weightedRademacherSeq]; nlinarith [sq_nonneg (n : ℝ)]
    rw [movingMaxVarRatio_def, movingStdDev_zero_shift, zero_add, Finset.fold_max_le]
    refine ⟨by positivity, fun k hk ↦ ?_⟩
    have hk_le : (k : ℝ) ≤ n := Nat.cast_le.mpr (Finset.mem_Ioc.mp hk).2
    rw [div_pow, Real.sq_sqrt (termSecondMoment_nonneg _ _ _), sq_partialStdDev,
      termSecondMoment_weightedRademacherSeq]
    exact (div_le_div₀ (sq_nonneg _) (pow_le_pow_left₀ (Nat.cast_nonneg k) hk_le 2)
      (by positivity) hpvar_ge).trans_eq (by field_simp [hn_pos.ne'])
  exact isFullLindeberg_iff.mpr
    ((tendsto_movingMaxVarRatio_and_movingSum_iff isIndepSeq_weightedRademacherSeq
      isCenteredSeq_weightedRademacherSeq isL2Seq_weightedRademacherSeq hpos).mp ⟨hmax, hclt⟩)

private lemma hasVarianceProfile_weightedRademacherSeq :
    HasVarianceProfile weightedRademacherSeq rademacherInfinitePi (fun t ↦ t ^ 3) := by
  rw [hasVarianceProfile_iff]; intro t ht
  have hf := tendsto_floor_div_natCast ht.1
  have hinv : Tendsto (fun n : ℕ ↦ (n : ℝ)⁻¹) atTop (𝓝 0) :=
    tendsto_inv_atTop_zero.comp tendsto_natCast_atTop_atTop
  let u : ℕ → ℝ := fun n ↦ (⌊(n : ℝ) * t⌋₊ : ℝ) / (n : ℝ)
  have hnum := (hf.mul (hf.add hinv)).mul ((hf.const_mul 2).add hinv)
  have hden : Tendsto (fun n : ℕ ↦ 1 * (1 + (n : ℝ)⁻¹) * (2 + (n : ℝ)⁻¹))
      atTop (𝓝 (1 * (1 + 0) * (2 + 0))) :=
    (tendsto_const_nhds.mul (tendsto_const_nhds.add hinv)).mul (tendsto_const_nhds.add hinv)
  have hquot := hnum.div hden (by norm_num)
  rw [show t * (t + 0) * (2 * t + 0) / (1 * (1 + 0) * (2 + 0)) = t ^ 3 by ring] at hquot
  refine hquot.congr' ?_
  filter_upwards [eventually_ge_atTop 1] with n hn
  have hn0 : (n : ℝ) ≠ 0 := (Nat.cast_pos.mpr hn).ne'
  change (u n * (u n + (n : ℝ)⁻¹) * (2 * u n + (n : ℝ)⁻¹)) /
      (1 * (1 + (n : ℝ)⁻¹) * (2 + (n : ℝ)⁻¹)) =
    partialVar weightedRademacherSeq rademacherInfinitePi ⌊(n : ℝ) * t⌋₊ /
      partialVar weightedRademacherSeq rademacherInfinitePi n
  rw [partialVar_weightedRademacherSeq, partialVar_weightedRademacherSeq]
  dsimp only [u]; field_simp [hn0]

/-- **Genuine non-stationary independent witness**: on `(ℕ → ℝ, rademacherInfinitePi)` with
`X_k(ω) = k * ω_k` and moving shift `p(n) = n`, all hypotheses of the moving Lyapunov CLT,
moving Feller–Lévy–Lindeberg theorem, full-to-moving transfer, and independent non-stationary
invariance principle hold simultaneously with nonlinear variance profile `a(t) = t^3 ≠ t` and
strictly varying term variances (`termSecondMoment X P 1 ≠ termSecondMoment X P 2`). -/
theorem nonstationary_indep_moving_and_invariance_witness :
    Nontrivial (ℕ → ℝ) ∧
      IsIndepSeq weightedRademacherSeq rademacherInfinitePi ∧
      IsCenteredSeq weightedRademacherSeq rademacherInfinitePi ∧
      IsL2Seq weightedRademacherSeq rademacherInfinitePi ∧
      termSecondMoment weightedRademacherSeq rademacherInfinitePi 1 ≠
        termSecondMoment weightedRademacherSeq rademacherInfinitePi 2 ∧
      (∃ p : ℕ → ℕ, (∀ n, 1 ≤ n → p n ≠ 0) ∧
        (∀ᶠ n in atTop, 0 < movingStdDev weightedRademacherSeq rademacherInfinitePi p n) ∧
        (∃ ν > 0, ∀ᶠ n in atTop,
          partialStdDev weightedRademacherSeq rademacherInfinitePi (n + p n) ≤
            ν * movingStdDev weightedRademacherSeq rademacherInfinitePi p n) ∧
        Tendsto (movingLyapunovRatio weightedRademacherSeq rademacherInfinitePi p 2)
          atTop (𝓝 0) ∧
        (∀ ε > 0, Tendsto (movingLindebergRatio weightedRademacherSeq rademacherInfinitePi p ε)
          atTop (𝓝 0)) ∧
        TendstoInDistribution
          (fun n ω ↦ movingSum weightedRademacherSeq p n ω /
            movingStdDev weightedRademacherSeq rademacherInfinitePi p n)
          atTop (id : ℝ → ℝ) (fun _ ↦ rademacherInfinitePi) (gaussianReal 0 1)) ∧
      IsFullLindeberg weightedRademacherSeq rademacherInfinitePi ∧
      HasVarianceProfile weightedRademacherSeq rademacherInfinitePi (fun t ↦ t ^ 3) ∧
      ((1 / 2 : ℝ) ^ 3 ≠ 1 / 2) ∧
      TendstoFDDTimeChangedWiener
        (partialSumProcess weightedRademacherSeq rademacherInfinitePi)
        rademacherInfinitePi (fun t ↦ t ^ 3) := by
  let p : ℕ → ℕ := fun n ↦ n
  have hpos_partial : ∀ᶠ n in atTop,
      0 < partialStdDev weightedRademacherSeq rademacherInfinitePi n := by
    filter_upwards [eventually_ge_atTop 1] with n hn
    rw [partialStdDev_def, partialVar_weightedRademacherSeq]
    have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
    exact Real.sqrt_pos.mpr (by positivity)
  have hmvar : ∀ n, movingVar weightedRademacherSeq rademacherInfinitePi p n =
      partialVar weightedRademacherSeq rademacherInfinitePi (2 * n) -
        partialVar weightedRademacherSeq rademacherInfinitePi n := fun n ↦ by
    have h := partialVar_sub_partialVar_eq_shiftedVar isCenteredSeq_weightedRademacherSeq
      isL2Seq_weightedRademacherSeq isIndepSeq_weightedRademacherSeq (Nat.le_add_right n n)
    rw [Nat.add_sub_cancel_left, ← two_mul] at h; rw [movingVar_eq_shiftedVar]; exact h.symm
  have hpos_moving : ∀ᶠ n in atTop,
      0 < movingStdDev weightedRademacherSeq rademacherInfinitePi p n := by
    filter_upwards [eventually_ge_atTop 1] with n hn
    rw [movingStdDev_def, hmvar n, partialVar_weightedRademacherSeq,
      partialVar_weightedRademacherSeq]
    have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
    exact Real.sqrt_pos.mpr (by push_cast; nlinarith [sq_nonneg (n : ℝ)])
  have hdom : ∃ ν > 0, ∀ᶠ n in atTop,
      partialStdDev weightedRademacherSeq rademacherInfinitePi (n + p n) ≤
        ν * movingStdDev weightedRademacherSeq rademacherInfinitePi p n := by
    refine ⟨2, zero_lt_two, ?_⟩
    filter_upwards [eventually_ge_atTop 1] with n hn
    have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
    have hsq_le : partialVar weightedRademacherSeq rademacherInfinitePi (n + p n) ≤
        (2 : ℝ) ^ 2 * movingVar weightedRademacherSeq rademacherInfinitePi p n := by
      dsimp only [p]; rw [hmvar n, ← two_mul, partialVar_weightedRademacherSeq,
        partialVar_weightedRademacherSeq]; push_cast; nlinarith [sq_nonneg (n : ℝ)]
    have hsqrt := Real.sqrt_le_sqrt hsq_le
    rwa [Real.sqrt_mul (by positivity), Real.sqrt_sq zero_le_two,
      ← partialStdDev_def, ← movingStdDev_def] at hsqrt
  have hlya_mov := tendsto_movingLyapunovRatio_of_full isIndepSeq_weightedRademacherSeq
    zero_lt_two (fun k _ ↦ memLp_four_weightedRademacherSeq k) hpos_moving hdom
    tendsto_fullLyapunov_weightedRademacherSeq
  have hlind_mov := tendsto_movingLindebergRatio_of_isFullLindeberg
    isIndepSeq_weightedRademacherSeq isL2Seq_weightedRademacherSeq hpos_moving hdom
    isFullLindeberg_weightedRademacherSeq
  have hclt_mov := tendstoInDistribution_movingSum_of_lyapunov isIndepSeq_weightedRademacherSeq
    isCenteredSeq_weightedRademacherSeq zero_lt_two (fun k _ ↦ memLp_four_weightedRademacherSeq k)
    hpos_moving hlya_mov
  refine ⟨inferInstance, isIndepSeq_weightedRademacherSeq, isCenteredSeq_weightedRademacherSeq,
    isL2Seq_weightedRademacherSeq, ?_, ⟨p, fun _ hn ↦ by dsimp [p]; omega,
      hpos_moving, hdom, hlya_mov, hlind_mov, hclt_mov⟩,
    isFullLindeberg_weightedRademacherSeq, hasVarianceProfile_weightedRademacherSeq, by norm_num,
    tendstoFDDTimeChangedWiener_of_indep_lindeberg isIndepSeq_weightedRademacherSeq
      isCenteredSeq_weightedRademacherSeq isL2Seq_weightedRademacherSeq hpos_partial
      isFullLindeberg_weightedRademacherSeq hasVarianceProfile_weightedRademacherSeq⟩
  rw [termSecondMoment_weightedRademacherSeq, termSecondMoment_weightedRademacherSeq]; norm_num

end NonStationaryWitness

end Papers.arxiv_2108_10906
