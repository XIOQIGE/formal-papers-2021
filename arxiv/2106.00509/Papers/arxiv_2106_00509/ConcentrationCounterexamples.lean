module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Peng Sun, Liantao Wu, Zhi Wang, "Towards
   Efficient Compressive Data Collection in the Internet of Things", arXiv:2106.00509 (v1),
   https://arxiv.org/abs/2106.00509. Original paper copyright (c) 2021 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2106_00509.SparseGaussianMatrix

import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Mathlib.MeasureTheory.Measure.Prod
import Mathlib.Probability.Independence.Integration

/-!
# Concentration Counterexamples for `arXiv:2106.00509v1` (Lemmas 3 and 4)

This module establishes self-contained measure-theoretic counterexamples on canonical Gaussian
probability spaces justifying the hypothesis and exponent adjustments for Lemma 3 (``,
Eq. 12) and Lemma 4 (``, Eq. 13) in Section 3.2 of Peng Sun, Liantao Wu, and Zhi Wang,
*Towards Efficient Compressive Data Collection in the Internet of Things* (`arXiv:2106.00509v1`):

1. **Standard normal interval lower bound (`gaussianReal_Icc_gt_third_exp`)**: lower-bounds
   $\mathcal{N}(0, 1)([a, b])$ on any interval $[a, b] \subseteq [0, \infty)$ of length at least $1$
   by $\frac{1}{3} \exp(-b^2 / 2)$.
2. **Lemma 3 (``, Eq. 12) without $\delta_d \le 1$**:
   `lemma3_unbounded_delta_counterexample` proves that at $n = 2$, $k = 1/2 \in (0, 1)$, and
   $\delta_d = 32 > 1$, the two-sided chi-squared tail probability strictly exceeds
   $2 \exp(-n k \delta_d^2 / 16)$.
3. **Lemma 4 (``, Eq. 13) omitting the sparsity factor $k$ in the exponent**:
   - `lemma4_missing_sparsity_factor_counterexample` refutes the printed bound
     $2 \exp(-n t^2 / (4 + 2t))$ for deterministic $kn$-sparse supports at $n = 60$, $k = 1/60$,
     and $t = 1 \in [0, 1]$.
   - `lemma4_uniform_random_supports_counterexample` refutes the printed bound even when the two
     singleton supports of size $kn = 1$ are drawn independently and uniformly at random at
     $n = 180$, $k = 1/180$, and $t = 1 \in [0, 1]$.

## Main declarations

- `gaussianReal_Icc_gt_third_exp`.
- `lemma3_unbounded_delta_counterexample`.
- `lemma4_missing_sparsity_factor_counterexample`,
  `lemma4_uniform_random_supports_counterexample`.

## Source correspondence

- `globecom21.tex` (`arXiv:2106.00509v1`, Section 3.2):
  - `` (Lemma 3, Eq. 12): `lemma3_unbounded_delta_counterexample`.
  - `` (Lemma 4, Eq. 13): `lemma4_missing_sparsity_factor_counterexample`,
    `lemma4_uniform_random_supports_counterexample`.

## Formalization Notes

Accompanies the repaired concentration inequalities in `GramConcentration.lean`; see
`README.md#formalization-notes`.
-/

public section

namespace Papers.arxiv_2106_00509

open MeasureTheory ProbabilityTheory Set
open scoped BigOperators ENNReal Matrix NNReal

/-! ### 1. Standard normal interval probability lower bound -/

section GaussianIntervalLowerBound

/-- On any interval $[a, b] \subseteq [0, \infty)$ of length $b - a \ge 1$, the standard normal
measure $\mathcal{N}(0, 1)([a, b])$ strictly exceeds $\frac{1}{3} \exp(-b^2 / 2)$. -/
theorem gaussianReal_Icc_gt_third_exp {a b : ℝ} (ha : 0 ≤ a) (hab : a + 1 ≤ b) :
    (1 / 3 : ℝ) * Real.exp (-(b ^ 2 / 2)) <
      (gaussianReal (0 : ℝ) (1 : ℝ≥0)).real (Set.Icc a b) := by
  have hv : (1 : ℝ≥0) ≠ 0 := one_ne_zero
  rw [measureReal_def, gaussianReal_apply_eq_integral 0 hv (Set.Icc a b),
    ENNReal.toReal_ofReal (integral_nonneg fun x ↦ gaussianPDFReal_nonneg 0 1 x)]
  set c : ℝ := (Real.sqrt (2 * Real.pi))⁻¹ * Real.exp (-(b ^ 2 / 2))
  have hpi_pos : 0 < 2 * Real.pi := by positivity
  have hsqrt_pos : 0 < Real.sqrt (2 * Real.pi) := Real.sqrt_pos.mpr hpi_pos
  have hsqrt_lt3 : Real.sqrt (2 * Real.pi) < 3 :=
    (Real.sqrt_lt' (by norm_num)).mpr (by linarith [Real.pi_lt_four])
  have hc_pos : 0 < c := by positivity
  have hthird_lt_c : (1 / 3 : ℝ) * Real.exp (-(b ^ 2 / 2)) < c := by
    dsimp [c]
    refine mul_lt_mul_of_pos_right ?_ (Real.exp_pos _)
    rw [one_div]
    exact inv_strictAnti₀ hsqrt_pos hsqrt_lt3
  have hpt : ∀ x ∈ Set.Icc a b, c ≤ gaussianPDFReal 0 1 x := by
    intro x hx
    rw [gaussianPDFReal_def]
    simp only [NNReal.coe_one, mul_one, sub_zero]
    dsimp [c]
    refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) (by positivity)
    have hsq : x ^ 2 ≤ b ^ 2 := sq_le_sq' (by linarith [hx.1]) hx.2
    linarith
  have hint_const : IntegrableOn (fun _ : ℝ ↦ c) (Set.Icc a b) volume :=
    integrableOn_const (hs := isCompact_Icc.measure_lt_top.ne)
  have hint_pdf : IntegrableOn (gaussianPDFReal 0 1) (Set.Icc a b) volume :=
    (integrable_gaussianPDFReal 0 1).integrableOn
  have hmono : (∫ _ in Set.Icc a b, c) ≤ ∫ x in Set.Icc a b, gaussianPDFReal 0 1 x :=
    setIntegral_mono_on hint_const hint_pdf measurableSet_Icc hpt
  have hconst_val : (∫ _ in Set.Icc a b, c) = (b - a) * c := by
    rw [MeasureTheory.setIntegral_const, smul_eq_mul, Real.volume_real_Icc_of_le (by linarith)]
  have hc_le : c ≤ (b - a) * c := by nlinarith
  exact hthird_lt_c.trans_le (hc_le.trans (hconst_val ▸ hmono))

private lemma three_lt_exp_two : (3 : ℝ) < Real.exp 2 := by
  linarith [Real.add_one_lt_exp (two_ne_zero : (2 : ℝ) ≠ 0)]

end GaussianIntervalLowerBound

/-! ### 2. Discrepancy 1: chi-squared tail bound without $\delta_d \le 1$ -/

section Lemma3Counterexample

/-- Without the upper range hypothesis $\delta_d \le 1$, the sub-Gaussian chi-squared tail bound
$2 \exp(-n k \delta_d^2 / 16)$ fails at $n = 2$, $k = 1/2 \in (0, 1)$, and $\delta_d = 32 > 1$:
for a $2$-entry vector with $kn = 1$ nonzero entry distributed as $\mathcal{N}(0, 1/(kn))$,
$$\Pr\!\left(\left|\sum_{i=1}^2 x_i^2 - 1\right| \ge 32\right)
  > 2\exp\!\left(-\frac{2 \cdot (1/2) \cdot 32^2}{16}\right).$$ -/
theorem lemma3_unbounded_delta_counterexample :
    let n : ℕ := 2
    let k : ℝ := 1 / 2
    let v : ℝ≥0 := 1
    let S : Finset (Fin 2) := {0}
    let P : Measure (Fin 2 → Fin 1 → ℝ) := gaussianMatrixMeasure 2 1 v
    let x : Fin 2 → (Fin 2 → Fin 1 → ℝ) → ℝ := fun i G ↦ if i ∈ S then G i 0 else 0
    let δd : ℝ := 32
    0 < k ∧ k < 1 ∧ (S.card : ℝ) = k * (n : ℝ) ∧ (v : ℝ) = 1 / (k * (n : ℝ)) ∧
    iIndepFun x P ∧ (∀ i ∈ S, HasLaw (x i) (gaussianReal 0 v) P) ∧
    (∀ i ∉ S, x i = 0) ∧ 0 < δd ∧
    P.real {G | δd ≤ |∑ i : Fin 2, (x i G) ^ 2 - 1|} >
      2 * Real.exp (-((n : ℝ) * k * δd ^ 2 / 16)) := by
  dsimp only
  set S : Finset (Fin 2) := {0}
  set P : Measure (Fin 2 → Fin 1 → ℝ) := gaussianMatrixMeasure 2 1 1
  let x : Fin 2 → (Fin 2 → Fin 1 → ℝ) → ℝ := fun i G ↦ if i ∈ S then G i 0 else 0
  have hindCoord : iIndepFun (fun (i : Fin 2) (G : Fin 2 → Fin 1 → ℝ) ↦ G i 0) P :=
    (iIndepFun_coord_gaussianMatrixMeasure 2 1 1).precomp
      (fun _ _ h ↦ (Prod.ext_iff.mp h).1 : Function.Injective fun i : Fin 2 ↦ (i, (0 : Fin 1)))
  have hindX : iIndepFun x P := by
    have hg : ∀ i : Fin 2, Measurable fun r : ℝ ↦ if i ∈ S then r else 0 := fun i ↦ by
      split_ifs <;> fun_prop
    exact hindCoord.comp (fun i r ↦ if i ∈ S then r else 0) hg
  have hx_law : ∀ i ∈ S, HasLaw (x i) (gaussianReal 0 1) P := fun i hi ↦ by
    simpa [x, hi] using hasLaw_coord_gaussianMatrixMeasure 2 1 1 i 0
  have hx_zero : ∀ i ∉ S, x i = 0 := fun i hi ↦ by ext G; simp [x, hi]
  refine ⟨by norm_num, by norm_num, by simp [S], by norm_num, hindX, hx_law, hx_zero,
    by norm_num, ?_⟩
  have hlaw0 : HasLaw (fun G : Fin 2 → Fin 1 → ℝ ↦ G 0 0) (gaussianReal 0 1) P :=
    hasLaw_coord_gaussianMatrixMeasure 2 1 1 0 0
  have hsub : (fun G : Fin 2 → Fin 1 → ℝ ↦ G 0 0) ⁻¹' Set.Icc (6 : ℝ) 7 ⊆
      {G : Fin 2 → Fin 1 → ℝ | (32 : ℝ) ≤ |∑ i : Fin 2, (x i G) ^ 2 - 1|} := by
    intro G hG
    simp only [Set.mem_preimage, Set.mem_Icc] at hG
    have hsum : (∑ i : Fin 2, (x i G) ^ 2) = (G 0 0) ^ 2 := by
      rw [Fin.sum_univ_two]
      simp [x, S]
    simp only [Set.mem_ofPred_eq, hsum]
    have hsq : (36 : ℝ) ≤ (G 0 0) ^ 2 := by nlinarith [hG.1]
    rw [abs_of_nonneg (by linarith)]
    linarith
  have hmeas_eq : P.real ((fun G : Fin 2 → Fin 1 → ℝ ↦ G 0 0) ⁻¹' Set.Icc (6 : ℝ) 7) =
      (gaussianReal (0 : ℝ) (1 : ℝ≥0)).real (Set.Icc 6 7) := by
    rw [measureReal_def, measureReal_def,
      ← Measure.map_apply_of_aemeasurable hlaw0.aemeasurable measurableSet_Icc, hlaw0.map_eq]
  have hlow1 := gaussianReal_Icc_gt_third_exp (a := 6) (b := 7) (by norm_num) (by norm_num)
  have hlow2 : 2 * Real.exp (-((2 : ℝ) * (1 / 2) * 32 ^ 2 / 16)) <
      (1 / 3 : ℝ) * Real.exp (-(7 ^ 2 / 2 : ℝ)) := by
    have hexp : (6 : ℝ) < Real.exp (79 / 2) := by
      linarith [Real.add_one_lt_exp (by norm_num : (79 / 2 : ℝ) ≠ 0)]
    have hmul : 6 * Real.exp (-64 : ℝ) < Real.exp (79 / 2) * Real.exp (-64 : ℝ) :=
      mul_lt_mul_of_pos_right hexp (Real.exp_pos _)
    rw [← Real.exp_add] at hmul
    have hexp_eq1 : (79 / 2 : ℝ) + (-64) = -(7 ^ 2 / 2 : ℝ) := by norm_num
    have hexp_eq2 : -((2 : ℝ) * (1 / 2) * 32 ^ 2 / 16) = (-64 : ℝ) := by norm_num
    rw [hexp_eq1] at hmul
    rw [hexp_eq2]
    linarith
  exact (hlow2.trans hlow1).trans_le (hmeas_eq ▸ measureReal_mono hsub)

end Lemma3Counterexample

/-! ### 3. Discrepancy 2: inner-product tail bound omitting the sparsity factor $k$ -/

section Lemma4Counterexample

private lemma gaussianMatrixMeasure_two_coords_Icc_gt (m : ℕ) [NeZero m] :
    (1 / 9 : ℝ) * Real.exp (-4) <
      (gaussianMatrixMeasure m 2 1).real
        {G | G 0 0 ∈ Set.Icc (1 : ℝ) 2 ∧ G 0 1 ∈ Set.Icc (1 : ℝ) 2} := by
  set P := gaussianMatrixMeasure m 2 1
  have hind := iIndepFun_coord_gaussianMatrixMeasure m 2 1
  have hpair : IndepFun (fun G : Fin m → Fin 2 → ℝ ↦ G 0 0)
      (fun G : Fin m → Fin 2 → ℝ ↦ G 0 1) P :=
    hind.indepFun (i := ((0 : Fin m), (0 : Fin 2))) (j := ((0 : Fin m), (1 : Fin 2))) (by simp)
  have h0 : HasLaw (fun G : Fin m → Fin 2 → ℝ ↦ G 0 0) (gaussianReal 0 1) P :=
    hasLaw_coord_gaussianMatrixMeasure m 2 1 0 0
  have h1 : HasLaw (fun G : Fin m → Fin 2 → ℝ ↦ G 0 1) (gaussianReal 0 1) P :=
    hasLaw_coord_gaussianMatrixMeasure m 2 1 0 1
  have hset : {G : Fin m → Fin 2 → ℝ | G 0 0 ∈ Set.Icc (1 : ℝ) 2 ∧ G 0 1 ∈ Set.Icc (1 : ℝ) 2} =
      ((fun G : Fin m → Fin 2 → ℝ ↦ G 0 0) ⁻¹' Set.Icc 1 2) ∩
        ((fun G : Fin m → Fin 2 → ℝ ↦ G 0 1) ⁻¹' Set.Icc 1 2) := rfl
  have hprod : P.real
      {G : Fin m → Fin 2 → ℝ | G 0 0 ∈ Set.Icc (1 : ℝ) 2 ∧ G 0 1 ∈ Set.Icc (1 : ℝ) 2} =
      ((gaussianReal (0 : ℝ) (1 : ℝ≥0)).real (Set.Icc 1 2)) ^ 2 := by
    rw [hset, measureReal_def,
      indepFun_iff_measure_inter_preimage_eq_mul.mp hpair _ _ measurableSet_Icc measurableSet_Icc,
      ENNReal.toReal_mul,
      ← Measure.map_apply_of_aemeasurable h0.aemeasurable measurableSet_Icc, h0.map_eq,
      ← Measure.map_apply_of_aemeasurable h1.aemeasurable measurableSet_Icc, h1.map_eq,
      ← measureReal_def, sq]
  have h1d := gaussianReal_Icc_gt_third_exp (a := 1) (b := 2) (by norm_num) (by norm_num)
  have hpos : 0 < (1 / 3 : ℝ) * Real.exp (-(2 ^ 2 / 2 : ℝ)) := by positivity
  have hsq : ((1 / 3 : ℝ) * Real.exp (-(2 ^ 2 / 2 : ℝ))) ^ 2 <
      ((gaussianReal (0 : ℝ) (1 : ℝ≥0)).real (Set.Icc 1 2)) ^ 2 :=
    pow_lt_pow_left₀ h1d hpos.le two_ne_zero
  have hlhs : ((1 / 3 : ℝ) * Real.exp (-(2 ^ 2 / 2 : ℝ))) ^ 2 =
      (1 / 9 : ℝ) * Real.exp (-4) := by
    rw [mul_pow, ← Real.exp_nat_mul]
    norm_num
  exact (hlhs ▸ hsq).trans_eq hprod.symm

/-- Omitting the sparsity factor $k$ in the exponential rate of the sparse Gaussian inner-product
tail bound makes $2 \exp(-n t^2 / (4 + 2t))$ false under all stated hypotheses: at $n = 60$,
$k = 1/60 \in (0, 1)$ ($kn = 1$ nonzero entry of variance $1 / (kn) = 1$ in each vector), and
$t = 1 \in [0, 1]$,
$$\Pr\!\left(\left|\sum_{i=1}^{60} x_i y_i\right| \ge 1\right)
  > 2\exp\!\left(-\frac{60 \cdot 1^2}{4 + 2 \cdot 1}\right).$$ -/
theorem lemma4_missing_sparsity_factor_counterexample :
    let n : ℕ := 60
    let k : ℝ := 1 / 60
    let v : ℝ≥0 := 1
    let Sx : Finset (Fin 60) := {0}
    let Sy : Finset (Fin 60) := {0}
    let P : Measure (Fin 60 → Fin 2 → ℝ) := gaussianMatrixMeasure 60 2 v
    let x : Fin 60 → (Fin 60 → Fin 2 → ℝ) → ℝ := fun i G ↦ if i ∈ Sx then G i 0 else 0
    let y : Fin 60 → (Fin 60 → Fin 2 → ℝ) → ℝ := fun i G ↦ if i ∈ Sy then G i 1 else 0
    let t : ℝ := 1
    0 < k ∧ k < 1 ∧ (Sx.card : ℝ) = k * (n : ℝ) ∧ (Sy.card : ℝ) = k * (n : ℝ) ∧
    (v : ℝ) = 1 / (k * (n : ℝ)) ∧ iIndepFun (Sum.elim x y) P ∧
    (∀ i ∈ Sx, HasLaw (x i) (gaussianReal 0 v) P) ∧
    (∀ i ∈ Sy, HasLaw (y i) (gaussianReal 0 v) P) ∧
    (∀ i ∉ Sx, x i = 0) ∧ (∀ i ∉ Sy, y i = 0) ∧ 0 ≤ t ∧ t ≤ 1 ∧
    P.real {G | t ≤ |∑ i : Fin 60, x i G * y i G|} >
      2 * Real.exp (-((n : ℝ) * t ^ 2 / (4 + 2 * t))) := by
  dsimp only
  let Sx : Finset (Fin 60) := {0}
  let Sy : Finset (Fin 60) := {0}
  set P : Measure (Fin 60 → Fin 2 → ℝ) := gaussianMatrixMeasure 60 2 1
  let x : Fin 60 → (Fin 60 → Fin 2 → ℝ) → ℝ := fun i G ↦ if i ∈ Sx then G i 0 else 0
  let y : Fin 60 → (Fin 60 → Fin 2 → ℝ) → ℝ := fun i G ↦ if i ∈ Sy then G i 1 else 0
  let emb : Fin 60 ⊕ Fin 60 ↪ Fin 60 × Fin 2 :=
    { toFun := Sum.elim (fun i ↦ (i, 0)) (fun i ↦ (i, 1))
      inj' := fun u₁ u₂ h ↦ by
        rcases u₁ with i₁ | i₁ <;> rcases u₂ with i₂ | i₂
        · exact congrArg Sum.inl (Prod.ext_iff.mp h).1
        · exact absurd (Prod.ext_iff.mp h).2 (by simp)
        · exact absurd (Prod.ext_iff.mp h).2 (by simp)
        · exact congrArg Sum.inr (Prod.ext_iff.mp h).1 }
  have hindCoord : iIndepFun (Sum.elim (fun (i : Fin 60) (G : Fin 60 → Fin 2 → ℝ) ↦ G i 0)
      (fun (i : Fin 60) (G : Fin 60 → Fin 2 → ℝ) ↦ G i 1)) P := by
    convert (iIndepFun_coord_gaussianMatrixMeasure 60 2 1).precomp emb.injective using 1
    ext u G
    rcases u with i | i <;> rfl
  let g : Fin 60 ⊕ Fin 60 → ℝ → ℝ :=
    Sum.elim (fun i r ↦ if i ∈ Sx then r else 0) (fun i r ↦ if i ∈ Sy then r else 0)
  have hg_meas : ∀ u : Fin 60 ⊕ Fin 60, Measurable (g u) := fun u ↦ by
    rcases u with i | i
    · change Measurable fun r : ℝ ↦ if i ∈ Sx then r else 0; split_ifs <;> fun_prop
    · change Measurable fun r : ℝ ↦ if i ∈ Sy then r else 0; split_ifs <;> fun_prop
  have hindXY : iIndepFun (Sum.elim x y) P := by
    convert hindCoord.comp g hg_meas using 1
    ext u G
    rcases u with i | i <;> simp [g, x, y]
  have hx_law : ∀ i ∈ Sx, HasLaw (x i) (gaussianReal 0 1) P := fun i hi ↦ by
    simpa [x, hi] using hasLaw_coord_gaussianMatrixMeasure 60 2 1 i 0
  have hy_law : ∀ i ∈ Sy, HasLaw (y i) (gaussianReal 0 1) P := fun i hi ↦ by
    simpa [y, hi] using hasLaw_coord_gaussianMatrixMeasure 60 2 1 i 1
  have hx0 : ∀ i ∉ Sx, x i = 0 := fun i hi ↦ by ext G; simp [x, hi]
  have hy0 : ∀ i ∉ Sy, y i = 0 := fun i hi ↦ by ext G; simp [y, hi]
  refine ⟨by norm_num, by norm_num, by simp, by simp, by norm_num,
    hindXY, hx_law, hy_law, hx0, hy0, by norm_num, by norm_num, ?_⟩
  have hsub : {G : Fin 60 → Fin 2 → ℝ |
      G 0 0 ∈ Set.Icc (1 : ℝ) 2 ∧ G 0 1 ∈ Set.Icc (1 : ℝ) 2} ⊆
      {G : Fin 60 → Fin 2 → ℝ | (1 : ℝ) ≤ |∑ i : Fin 60, x i G * y i G|} := by
    intro G ⟨h0, h1⟩
    simp only [Set.mem_ofPred_eq]
    have hsum : (∑ i : Fin 60, x i G * y i G) = G 0 0 * G 0 1 := by
      have hrew : (fun i : Fin 60 ↦ x i G * y i G) =
          fun i : Fin 60 ↦ if i = 0 then G 0 0 * G 0 1 else 0 := by
        ext i
        by_cases hi : i = 0
        · subst hi; simp [x, y, Sx, Sy]
        · simp [x, y, Sx, Sy, hi]
      rw [hrew, Finset.sum_ite_eq']
      simp
    rw [hsum]
    have hprod_ge : (1 : ℝ) ≤ G 0 0 * G 0 1 := by nlinarith [h0.1, h1.1]
    exact hprod_ge.trans (le_abs_self _)
  have hlow := gaussianMatrixMeasure_two_coords_Icc_gt 60
  have hexp6 : (18 : ℝ) < Real.exp 6 := by
    have h3 : (3 : ℝ) ^ 3 < (Real.exp 2) ^ 3 :=
      pow_lt_pow_left₀ three_lt_exp_two (by norm_num) (by norm_num)
    rw [← Real.exp_nat_mul] at h3
    norm_num at h3 ⊢
    linarith
  have hcmp : 2 * Real.exp (-((60 : ℝ) * 1 ^ 2 / (4 + 2 * 1))) <
      (1 / 9 : ℝ) * Real.exp (-4) := by
    have hmul : 18 * Real.exp (-10 : ℝ) < Real.exp 6 * Real.exp (-10 : ℝ) :=
      mul_lt_mul_of_pos_right hexp6 (Real.exp_pos _)
    rw [← Real.exp_add] at hmul
    have h10 : -((60 : ℝ) * 1 ^ 2 / (4 + 2 * 1)) = (-10 : ℝ) := by norm_num
    have h4 : (6 : ℝ) + (-10) = -4 := by norm_num
    rw [h4] at hmul
    rw [h10]
    linarith
  exact (hcmp.trans hlow).trans_le (measureReal_mono hsub)

/-- Omitting the sparsity factor $k$ in the sparse Gaussian inner-product tail bound remains false
even when the two singleton support locations $(i_x, i_y) \in \mathrm{Fin}\,180 \times
\mathrm{Fin}\,180$ ($k = 1/180$, $kn = 1$) are drawn independently and uniformly at random: at
$t = 1 \in [0, 1]$,
$$\Pr_{(i_x, i_y), G}\!\left(\left|\sum_{i=1}^{180} x_i y_i\right| \ge 1\right)
  > 2\exp\!\left(-\frac{180 \cdot 1^2}{4 + 2 \cdot 1}\right).$$ -/
theorem lemma4_uniform_random_supports_counterexample :
    let n : ℕ := 180
    let k : ℝ := 1 / 180
    let μ₁ : Measure (Fin 180) :=
      Measure.sum fun i : Fin 180 ↦ (180 : ℝ≥0∞)⁻¹ • Measure.dirac i
    let μSupp : Measure (Fin 180 × Fin 180) := μ₁.prod μ₁
    let P : Measure ((Fin 180 × Fin 180) × (Fin 180 → Fin 2 → ℝ)) :=
      μSupp.prod (gaussianMatrixMeasure 180 2 1)
    let t : ℝ := 1
    IsProbabilityMeasure μ₁ ∧ IsProbabilityMeasure μSupp ∧
    (∀ i : Fin 180, μ₁ {i} = (180 : ℝ≥0∞)⁻¹) ∧
    0 < k ∧ k < 1 ∧ 0 ≤ t ∧ t ≤ 1 ∧
    P.real {ω | t ≤ |∑ i : Fin 180,
        (if i = ω.1.1 then ω.2 i 0 else 0) * (if i = ω.1.2 then ω.2 i 1 else 0)|} >
      2 * Real.exp (-((n : ℝ) * t ^ 2 / (4 + 2 * t))) := by
  dsimp only
  let μ₁ : Measure (Fin 180) :=
    Measure.sum fun i : Fin 180 ↦ (180 : ℝ≥0∞)⁻¹ • Measure.dirac i
  have hprob₁ : IsProbabilityMeasure μ₁ := ⟨by
    rw [Measure.sum_apply _ MeasurableSet.univ, tsum_fintype]
    have hterm : ∀ i : Fin 180,
        (((180 : ℝ≥0∞)⁻¹ • Measure.dirac i) Set.univ) = (180 : ℝ≥0∞)⁻¹ := fun i ↦ by
      rw [smul_apply, Measure.dirac_apply' _ MeasurableSet.univ, Set.indicator_univ,
        Pi.one_apply, smul_eq_mul, mul_one]
    simp_rw [hterm]
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    norm_num
    exact ENNReal.mul_inv_cancel (by norm_num) (by norm_num)⟩
  have hsingle : ∀ i : Fin 180, μ₁ {i} = (180 : ℝ≥0∞)⁻¹ := fun i ↦ by
    rw [Measure.sum_apply _ (measurableSet_singleton i), tsum_fintype, Finset.sum_eq_single i]
    · rw [smul_apply, Measure.dirac_apply' _ (measurableSet_singleton i),
        Set.indicator_of_mem (Set.mem_singleton i), Pi.one_apply, smul_eq_mul, mul_one]
    · intro j _ hj
      rw [smul_apply, Measure.dirac_apply' _ (measurableSet_singleton i),
        Set.indicator_of_notMem (Set.mem_singleton_iff.not.mpr hj), smul_zero]
    · intro h
      exact absurd (Finset.mem_univ i) h
  have hprob : IsProbabilityMeasure (μ₁.prod μ₁) := inferInstance
  have h00 : (μ₁.prod μ₁) {((0 : Fin 180), (0 : Fin 180))} = (32400 : ℝ≥0∞)⁻¹ := by
    have hpair : ({((0 : Fin 180), (0 : Fin 180))} : Set (Fin 180 × Fin 180)) =
        ({0} : Set (Fin 180)) ×ˢ ({0} : Set (Fin 180)) := by
      ext ⟨a, b⟩
      simp
    rw [hpair, Measure.prod_prod, hsingle 0, ← ENNReal.mul_inv (Or.inl (by norm_num))
      (Or.inl (by norm_num))]
    norm_num
  refine ⟨hprob₁, hprob, hsingle, by norm_num, by norm_num, by norm_num, by norm_num, ?_⟩
  let A : Set (Fin 180 → Fin 2 → ℝ) :=
    {G | G 0 0 ∈ Set.Icc (1 : ℝ) 2 ∧ G 0 1 ∈ Set.Icc (1 : ℝ) 2}
  have hsub : ({((0 : Fin 180), (0 : Fin 180))} : Set (Fin 180 × Fin 180)) ×ˢ A ⊆
      {ω : (Fin 180 × Fin 180) × (Fin 180 → Fin 2 → ℝ) | (1 : ℝ) ≤ |∑ i : Fin 180,
        (if i = ω.1.1 then ω.2 i 0 else 0) * (if i = ω.1.2 then ω.2 i 1 else 0)|} := by
    rintro ⟨⟨i₁, i₂⟩, G⟩ ⟨hp, hG0, hG1⟩
    simp only [Set.mem_singleton_iff, Prod.mk.injEq] at hp
    rcases hp with ⟨rfl, rfl⟩
    simp only [Set.mem_ofPred_eq]
    have hrew : (fun i : Fin 180 ↦ (if i = 0 then G i 0 else 0) * (if i = 0 then G i 1 else 0)) =
        fun i : Fin 180 ↦ if i = 0 then G 0 0 * G 0 1 else 0 := by
      ext i; by_cases hi : i = 0 <;> simp [hi]
    rw [hrew, Finset.sum_ite_eq']
    simp only [Finset.mem_univ, ↓reduceIte]
    have hprod_ge : (1 : ℝ) ≤ G 0 0 * G 0 1 := by nlinarith [hG0.1, hG1.1]
    exact hprod_ge.trans (le_abs_self _)
  have hrect : ((μ₁.prod μ₁).prod (gaussianMatrixMeasure 180 2 1)).real
      (({((0 : Fin 180), (0 : Fin 180))} : Set (Fin 180 × Fin 180)) ×ˢ A) =
      (1 / 32400 : ℝ) * (gaussianMatrixMeasure 180 2 1).real A := by
    rw [measureReal_def, Measure.prod_prod, h00, ENNReal.toReal_mul, ENNReal.toReal_inv,
      ← measureReal_def]
    norm_num
  have hlowA := gaussianMatrixMeasure_two_coords_Icc_gt 180
  have hexp26 : (583200 : ℝ) < Real.exp 26 := by
    have h13 : (3 : ℝ) ^ 13 < (Real.exp 2) ^ 13 :=
      pow_lt_pow_left₀ three_lt_exp_two (by norm_num) (by norm_num)
    rw [← Real.exp_nat_mul] at h13
    norm_num at h13 ⊢
    linarith
  have hcmp : 2 * Real.exp (-((180 : ℝ) * 1 ^ 2 / (4 + 2 * 1))) <
      (1 / 32400 : ℝ) * ((1 / 9 : ℝ) * Real.exp (-4)) := by
    have hmul : 583200 * Real.exp (-30 : ℝ) < Real.exp 26 * Real.exp (-30 : ℝ) :=
      mul_lt_mul_of_pos_right hexp26 (Real.exp_pos _)
    rw [← Real.exp_add] at hmul
    have h30 : -((180 : ℝ) * 1 ^ 2 / (4 + 2 * 1)) = (-30 : ℝ) := by norm_num
    have h4 : (26 : ℝ) + (-30) = -4 := by norm_num
    rw [h4] at hmul
    rw [h30]
    linarith
  have hlt : 2 * Real.exp (-((180 : ℝ) * 1 ^ 2 / (4 + 2 * 1))) <
      ((μ₁.prod μ₁).prod (gaussianMatrixMeasure 180 2 1)).real
        (({((0 : Fin 180), (0 : Fin 180))} : Set (Fin 180 × Fin 180)) ×ˢ A) := by
    rw [hrect]
    exact hcmp.trans (mul_lt_mul_of_pos_left hlowA (by norm_num))
  exact hlt.trans_le (measureReal_mono hsub)

end Lemma4Counterexample

end Papers.arxiv_2106_00509
