module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Aristomenis Tsopelakos, Georgios Fellouris,
   "Sequential anomaly detection with sampling constraints", arXiv:2111.09989,
   https://arxiv.org/abs/2111.09989. Original paper copyright (c) 2021 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Topology.MetricSpace.Pseudo.Defs
public import Papers.arxiv_2111_09989.Optimization

import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Tactic.Positivity

/-!
# Appendix C Max-Min Optimization and Continuity in the Exponent Ratio

This module formalizes the max-min reduction from the $M$-dimensional sampling simplex
$\mathcal{D}_K$ to the 2-dimensional reduced budget $\mathcal{D}'_K$, the exact max-min
attainment theorems on $\mathcal{D}'_K$, structural properties of the sharp maximizers
`lowerMaxPair` and `upperMaxPair`, and Lipschitz continuity of optimal max-min values in the
error-exponent ratio $r'$.

## Main declarations

- **Simplex reduction and lifting**: `budgetSimplex`, `reducedBudget`, `liftSampling`,
  `liftSampling_mem_budgetSimplex`, `reducedBudget_to_budgetSimplex`, and
  `budgetSimplex_to_reducedBudget`.
- **Exact max-min optimization**: `linObj`, `intObj`, `lowerObj`, `upperObj`, `linMaxPair`,
  `intMaxPair`, `lowerMaxPair`, `upperMaxPair`, `nullMax_attained`, `anomMax_attained`,
  `linMax_attained`, `intMax_attained`, `lowerMaxPair_attained`, `lowerMax_attained_paper`,
  `upperMaxPair_attained`, `upperMax_attained_of_one_le`, `upperMax_attained_paper`, and
  monotonicity, saturation, and budget-equality APIs for `lowerMaxPair` and `upperMaxPair`.
- **Continuity in the exponent ratio**: `intOptVal`, `lowerOptVal`, `upperOptVal`,
  `abs_intOptVal_sub_le`, `abs_lowerOptVal_sub_le`, `abs_upperOptVal_sub_le`,
  `tendsto_intOptVal`, `tendsto_lowerOptVal`, and `tendsto_upperOptVal`.

## Source correspondence

Covers `arxiv.tex` Appendix C (`\label{domain}`–`\label{denom}`,
lines 1672–1845) and Theorem 5.1 (`\label{theo:lowerbound}`, lines 473–602).

## Formalization Notes

In `arxiv.tex` (arXiv:2111.09989), equations `(35)`–`(36)`
(`\label{LB_gap_int_1}`, $|A| = \ell > 0, r > 1$) and `(38)`–`(39)`
(`\label{LB_gap_int_11}`, $|A| = u < M, r < 1$) match `lowerMaxPair` and
`upperMaxPair` under the slope conditions $\hat{K}_A \le \theta_A \check{K}_A$ (or $z_A \ge 1$
and $K \ge \check{K}_A + \hat{K}_A / z_A$) and $\theta_A \check{K}_A \le \hat{K}_A$ (or
$w_A \ge 1$ and $K \ge \hat{K}_A + \check{K}_A / w_A$), respectively. See
`Papers/arxiv_2111_09989/OptimizationSharp.lean` for concrete counterexamples and the lifted
sharp parameters.
-/

@[expose] public section

namespace Papers.arxiv_2111_09989

section BudgetReduction

/-- Sampling-constraint simplex $\mathcal{D}_K = \{ c \in [0, 1]^M : \sum_i c_i \le K \}$. -/
def budgetSimplex (M : ℕ) (K : ℝ) : Set (Fin M → ℝ) :=
  { c | (∀ i, 0 ≤ c i ∧ c i ≤ 1) ∧ ∑ i, c i ≤ K }

theorem budgetSimplex_def (M : ℕ) (K : ℝ) :
    budgetSimplex M K = { c | (∀ i, 0 ≤ c i ∧ c i ≤ 1) ∧ ∑ i, c i ≤ K } := rfl

@[simp]
theorem mem_budgetSimplex_iff {M : ℕ} {K : ℝ} {c : Fin M → ℝ} :
    c ∈ budgetSimplex M K ↔ (∀ i, 0 ≤ c i ∧ c i ≤ 1) ∧ ∑ i, c i ≤ K := Iff.rfl

/-- Reduced 2D budget
$\mathcal{D}'_K = \{ (p, q) \in [0, 1]^2 : p\hat{K}_A + q\check{K}_A \le K \}$. -/
def reducedBudget (Ka Kc K : ℝ) : Set (ℝ × ℝ) :=
  { p | 0 ≤ p.1 ∧ p.1 ≤ 1 ∧ 0 ≤ p.2 ∧ p.2 ≤ 1 ∧ p.1 * Ka + p.2 * Kc ≤ K }

theorem reducedBudget_def (Ka Kc K : ℝ) :
    reducedBudget Ka Kc K =
      { p | 0 ≤ p.1 ∧ p.1 ≤ 1 ∧ 0 ≤ p.2 ∧ p.2 ≤ 1 ∧ p.1 * Ka + p.2 * Kc ≤ K } := rfl

@[simp]
theorem mem_reducedBudget_iff {Ka Kc K : ℝ} {p : ℝ × ℝ} :
    p ∈ reducedBudget Ka Kc K ↔
      0 ≤ p.1 ∧ p.1 ≤ 1 ∧ 0 ≤ p.2 ∧ p.2 ≤ 1 ∧ p.1 * Ka + p.2 * Kc ≤ K := Iff.rfl

/-- Lift a 2D pair `(p, q)` to the $M$-dimensional sampling vector `c_i = p I_A^* / I_i` on `A`
and `c_j = q J_A^* / J_j` on `Aᶜ`. -/
noncomputable def liftSampling {M : ℕ} (I J : Fin M → ℝ) (A : Finset (Fin M)) (p q : ℝ)
    (i : Fin M) : ℝ :=
  if i ∈ A then p * minAnomKL I A / I i else q * minNullKL J A / J i

theorem liftSampling_def {M : ℕ} (I J : Fin M → ℝ) (A : Finset (Fin M)) (p q : ℝ) (i : Fin M) :
    liftSampling I J A p q i =
      if i ∈ A then p * minAnomKL I A / I i else q * minNullKL J A / J i := rfl

@[simp]
theorem liftSampling_of_mem {M : ℕ} (I J : Fin M → ℝ) {A : Finset (Fin M)} {p q : ℝ}
    {i : Fin M} (hi : i ∈ A) :
    liftSampling I J A p q i = p * minAnomKL I A / I i := by
  simp [liftSampling_def, hi]

@[simp]
theorem liftSampling_of_notMem {M : ℕ} (I J : Fin M → ℝ) {A : Finset (Fin M)} {p q : ℝ}
    {i : Fin M} (hi : i ∉ A) :
    liftSampling I J A p q i = q * minNullKL J A / J i := by
  simp [liftSampling_def, hi]

/-- Total sampling rate of a lifted profile equals `p * K̂_A + q * Ǩ_A`. -/
theorem sum_liftSampling_eq {M : ℕ} (I J : Fin M → ℝ) (A : Finset (Fin M)) (p q : ℝ) :
    ∑ i, liftSampling I J A p q i = p * anomBudget I A + q * nullBudget J A := by
  rw [← Finset.sum_add_sum_compl A]
  have h1 : ∑ i ∈ A, liftSampling I J A p q i = p * anomBudget I A := by
    calc ∑ i ∈ A, liftSampling I J A p q i = ∑ i ∈ A, p * (minAnomKL I A / I i) :=
          Finset.sum_congr rfl fun i hi ↦ by rw [liftSampling_of_mem I J hi, mul_div_assoc]
      _ = p * anomBudget I A := by rw [← Finset.mul_sum, anomBudget_def]
  have h2 : ∑ i ∈ Aᶜ, liftSampling I J A p q i = q * nullBudget J A := by
    calc ∑ i ∈ Aᶜ, liftSampling I J A p q i = ∑ i ∈ Aᶜ, q * (minNullKL J A / J i) :=
          Finset.sum_congr rfl fun i hi ↦ by
            rw [liftSampling_of_notMem I J (Finset.mem_compl.1 hi), mul_div_assoc]
      _ = q * nullBudget J A := by
          rw [← Finset.mul_sum, nullBudget_def, anomBudget_def, minNullKL_def]
  rw [h1, h2]

/-- Any feasible reduced pair `(p, q) ∈ D'_K` lifts into `budgetSimplex M K`. -/
theorem liftSampling_mem_budgetSimplex {M : ℕ} {I J : Fin M → ℝ} {A : Finset (Fin M)}
    {p q K : ℝ} (hI : ∀ i, 0 < I i) (hJ : ∀ i, 0 < J i)
    (hp : (p, q) ∈ reducedBudget (anomBudget I A) (nullBudget J A) K) :
    liftSampling I J A p q ∈ budgetSimplex M K := by
  rw [mem_reducedBudget_iff] at hp
  rw [mem_budgetSimplex_iff]
  refine ⟨fun i ↦ ?_, by rw [sum_liftSampling_eq]; exact hp.2.2.2.2⟩
  by_cases hi : i ∈ A
  · rw [liftSampling_of_mem I J hi]
    refine ⟨div_nonneg (mul_nonneg hp.1 (minAnomKL_nonneg fun k ↦ (hI k).le)) (hI i).le, ?_⟩
    rw [div_le_one (hI i)]
    calc p * minAnomKL I A ≤ 1 * I i :=
        mul_le_mul hp.2.1 (minAnomKL_le hi) (minAnomKL_nonneg fun k ↦ (hI k).le) zero_le_one
      _ = I i := one_mul _
  · rw [liftSampling_of_notMem I J hi]
    refine ⟨div_nonneg (mul_nonneg hp.2.2.1 (minNullKL_nonneg fun k ↦ (hJ k).le)) (hJ i).le, ?_⟩
    rw [div_le_one (hJ i)]
    calc q * minNullKL J A ≤ 1 * J i :=
        mul_le_mul hp.2.2.2.1 (minNullKL_le hi) (minNullKL_nonneg fun k ↦ (hJ k).le) zero_le_one
      _ = J i := one_mul _

/-- Minimum weighted anomalous KL value of a lifted profile equals `p * I_A^*`. -/
theorem inf'_liftSampling_anom {M : ℕ} {I J : Fin M → ℝ} {A : Finset (Fin M)}
    (hA : A.Nonempty) (hI : ∀ i, 0 < I i) (p q : ℝ) :
    A.inf' hA (fun i ↦ liftSampling I J A p q i * I i) = p * minAnomKL I A := by
  have hconst : ∀ i ∈ A, liftSampling I J A p q i * I i = p * minAnomKL I A := fun i hi ↦ by
    rw [liftSampling_of_mem I J hi, div_mul_cancel₀ _ (hI i).ne']
  apply le_antisymm
  · obtain ⟨i₀, hi₀⟩ := hA
    exact (Finset.inf'_le _ hi₀).trans_eq (hconst i₀ hi₀)
  · exact Finset.le_inf' hA _ fun i hi ↦ (hconst i hi).ge

/-- Minimum weighted null KL value of a lifted profile equals `q * J_A^*`. -/
theorem inf'_liftSampling_null {M : ℕ} {I J : Fin M → ℝ} {A : Finset (Fin M)}
    (hAc : Aᶜ.Nonempty) (hJ : ∀ i, 0 < J i) (p q : ℝ) :
    Aᶜ.inf' hAc (fun j ↦ liftSampling I J A p q j * J j) = q * minNullKL J A := by
  have hconst : ∀ j ∈ Aᶜ, liftSampling I J A p q j * J j = q * minNullKL J A := fun j hj ↦ by
    rw [liftSampling_of_notMem I J (Finset.mem_compl.1 hj), div_mul_cancel₀ _ (hJ j).ne']
  apply le_antisymm
  · obtain ⟨j₀, hj₀⟩ := hAc
    exact (Finset.inf'_le _ hj₀).trans_eq (hconst j₀ hj₀)
  · exact Finset.le_inf' hAc _ fun j hj ↦ (hconst j hj).ge

/-- Full lifting theorem from `reducedBudget` to `budgetSimplex`. -/
theorem reducedBudget_to_budgetSimplex {M : ℕ} {I J : Fin M → ℝ} {A : Finset (Fin M)}
    {p q K : ℝ} (hI : ∀ i, 0 < I i) (hJ : ∀ i, 0 < J i)
    (hp : (p, q) ∈ reducedBudget (anomBudget I A) (nullBudget J A) K) :
    ∃ c ∈ budgetSimplex M K,
      (∀ hA : A.Nonempty, A.inf' hA (fun i ↦ c i * I i) = p * minAnomKL I A) ∧
      (∀ hAc : Aᶜ.Nonempty, Aᶜ.inf' hAc (fun j ↦ c j * J j) = q * minNullKL J A) :=
  ⟨liftSampling I J A p q, liftSampling_mem_budgetSimplex hI hJ hp,
    fun hA ↦ inf'_liftSampling_anom hA hI p q, fun hAc ↦ inf'_liftSampling_null hAc hJ p q⟩

/-- Every feasible sampling profile `c ∈ D_K` reduces to a pair `(p, q) ∈ D'_K` matching
`inf_{i ∈ A} (c_i I_i)` and `inf_{j ∉ A} (c_j J_j)`. -/
theorem budgetSimplex_to_reducedBudget {M : ℕ} {I J : Fin M → ℝ} (A : Finset (Fin M)) {K : ℝ}
    {c : Fin M → ℝ} (hI : ∀ i, 0 < I i) (hJ : ∀ i, 0 < J i) (hc : c ∈ budgetSimplex M K) :
    ∃ p ∈ reducedBudget (anomBudget I A) (nullBudget J A) K,
      (∀ hA : A.Nonempty, p.1 * minAnomKL I A = A.inf' hA (fun i ↦ c i * I i)) ∧
      (∀ hAc : Aᶜ.Nonempty, p.2 * minNullKL J A = Aᶜ.inf' hAc (fun j ↦ c j * J j)) := by
  classical
  let p : ℝ := if hA : A.Nonempty then A.inf' hA (fun i ↦ c i * I i) / minAnomKL I A else 0
  let q : ℝ := if hAc : Aᶜ.Nonempty then Aᶜ.inf' hAc (fun j ↦ c j * J j) / minNullKL J A else 0
  rw [mem_budgetSimplex_iff] at hc
  have hp_eq : ∀ hA : A.Nonempty, p * minAnomKL I A = A.inf' hA (fun i ↦ c i * I i) := fun hA ↦ by
    simp only [p, dite_eq_left hA]; exact div_mul_cancel₀ _ (minAnomKL_pos hA hI).ne'
  have hq_eq : ∀ hAc : Aᶜ.Nonempty, q * minNullKL J A = Aᶜ.inf' hAc (fun j ↦ c j * J j) :=
    fun hAc ↦ by simp only [q, dite_eq_left hAc]; exact div_mul_cancel₀ _ (minNullKL_pos hAc hJ).ne'
  have hp_bounds : 0 ≤ p ∧ p ≤ 1 := by
    by_cases hA : A.Nonempty
    · simp only [p, dite_eq_left hA]
      have hpos := minAnomKL_pos hA hI
      refine ⟨div_nonneg (Finset.le_inf' hA _ fun i _ ↦ mul_nonneg (hc.1 i).1 (hI i).le) hpos.le,
        (div_le_one hpos).2 ?_⟩
      obtain ⟨i₀, hi₀, hmin⟩ := exists_mem_minAnomKL (I := I) hA
      calc A.inf' hA (fun i ↦ c i * I i) ≤ c i₀ * I i₀ := Finset.inf'_le _ hi₀
        _ ≤ 1 * minAnomKL I A := by rw [hmin]; exact mul_le_mul_of_nonneg_right (hc.1 i₀).2 hpos.le
        _ = minAnomKL I A := one_mul _
    · simp [p, hA]
  have hq_bounds : 0 ≤ q ∧ q ≤ 1 := by
    by_cases hAc : Aᶜ.Nonempty
    · simp only [q, dite_eq_left hAc]
      have hpos := minNullKL_pos hAc hJ
      refine ⟨div_nonneg (Finset.le_inf' hAc _ fun j _ ↦ mul_nonneg (hc.1 j).1 (hJ j).le) hpos.le,
        (div_le_one hpos).2 ?_⟩
      obtain ⟨j₀, hj₀, hmin⟩ := exists_mem_compl_minNullKL (J := J) hAc
      calc Aᶜ.inf' hAc (fun j ↦ c j * J j) ≤ c j₀ * J j₀ :=
            Finset.inf'_le _ (Finset.mem_compl.2 hj₀)
        _ ≤ 1 * minNullKL J A := by rw [hmin]; exact mul_le_mul_of_nonneg_right (hc.1 j₀).2 hpos.le
        _ = minNullKL J A := one_mul _
    · simp [q, hAc]
  have hp_sum : p * anomBudget I A ≤ ∑ i ∈ A, c i := by
    by_cases hA : A.Nonempty
    · rw [anomBudget_def, Finset.mul_sum]
      refine Finset.sum_le_sum fun i hi ↦ ?_
      rw [mul_div_assoc', div_le_iff₀ (hI i), hp_eq hA]
      exact Finset.inf'_le _ hi
    · simp only [p, dite_eq_right hA, zero_mul]
      exact Finset.sum_nonneg fun i _ ↦ (hc.1 i).1
  have hq_sum : q * nullBudget J A ≤ ∑ j ∈ Aᶜ, c j := by
    by_cases hAc : Aᶜ.Nonempty
    · rw [nullBudget_def, anomBudget_def, ← minNullKL_def, Finset.mul_sum]
      refine Finset.sum_le_sum fun j hj ↦ ?_
      rw [mul_div_assoc', div_le_iff₀ (hJ j), hq_eq hAc]
      exact Finset.inf'_le _ hj
    · simp only [q, dite_eq_right hAc, zero_mul]
      exact Finset.sum_nonneg fun j _ ↦ (hc.1 j).1
  have htot : p * anomBudget I A + q * nullBudget J A ≤ K := by
    calc p * anomBudget I A + q * nullBudget J A ≤ ∑ i ∈ A, c i + ∑ j ∈ Aᶜ, c j :=
          add_le_add hp_sum hq_sum
      _ = ∑ i, c i := Finset.sum_add_sum_compl A c
      _ ≤ K := hc.2
  exact ⟨(p, q), ⟨hp_bounds.1, hp_bounds.2, hq_bounds.1, hq_bounds.2, htot⟩, hp_eq, hq_eq⟩

/-- Lifted `xOpt`, `yOpt` profile matches `cStar` pointwise. -/
theorem liftSampling_xyOpt_eq_cStar (l u : ℕ) {M : ℕ} (I J : Fin M → ℝ) (A : Finset (Fin M))
    (r K : ℝ) :
    liftSampling I J A (xOpt l u I J A r K) (yOpt l u I J A r K) = cStar l u I J A r K := by
  ext i
  by_cases hi : i ∈ A
  · rw [liftSampling_of_mem I J hi, cStar_of_mem l u I J hi]
  · rw [liftSampling_of_notMem I J hi, cStar_of_notMem l u I J hi]

end BudgetReduction

section MaxMinObjectives

/-- Linear objective `p I_A^* + q J_A^*` for `|A| = ℓ = u`. -/
def linObj (Ia Ja : ℝ) (p : ℝ × ℝ) : ℝ := p.1 * Ia + p.2 * Ja

theorem linObj_def (Ia Ja : ℝ) (p : ℝ × ℝ) : linObj Ia Ja p = p.1 * Ia + p.2 * Ja := rfl

/-- Interior max-min objective `min(p I_A^*, r' q J_A^*)` for `ℓ < |A| < u`. -/
def intObj (Ia Ja r' : ℝ) (p : ℝ × ℝ) : ℝ := min (p.1 * Ia) (r' * (p.2 * Ja))

theorem intObj_def (Ia Ja r' : ℝ) (p : ℝ × ℝ) :
    intObj Ia Ja r' p = min (p.1 * Ia) (r' * (p.2 * Ja)) := rfl

/-- Lower-boundary max-min objective `min(r' q J_A^*, p I_A^* + q J_A^*)` for `|A| = ℓ > 0`. -/
def lowerObj (Ia Ja r' : ℝ) (p : ℝ × ℝ) : ℝ := min (r' * (p.2 * Ja)) (p.1 * Ia + p.2 * Ja)

theorem lowerObj_def (Ia Ja r' : ℝ) (p : ℝ × ℝ) :
    lowerObj Ia Ja r' p = min (r' * (p.2 * Ja)) (p.1 * Ia + p.2 * Ja) := rfl

/-- Upper-boundary max-min objective `min(p I_A^*, r' (p I_A^* + q J_A^*))` for `|A| = u < M`. -/
def upperObj (Ia Ja r' : ℝ) (p : ℝ × ℝ) : ℝ := min (p.1 * Ia) (r' * (p.1 * Ia + p.2 * Ja))

theorem upperObj_def (Ia Ja r' : ℝ) (p : ℝ × ℝ) :
    upperObj Ia Ja r' p = min (p.1 * Ia) (r' * (p.1 * Ia + p.2 * Ja)) := rfl

/-- Symmetry relating `upperObj` at `r'` and `lowerObj` at `1 / r'`. -/
theorem upperObj_eq_mul_lowerObj {Ia Ja r' : ℝ} (hr : 0 < r') (p : ℝ × ℝ) :
    upperObj Ia Ja r' p = r' * lowerObj Ja Ia (1 / r') p.swap := by
  rw [upperObj_def, lowerObj_def, mul_min_of_nonneg _ _ hr.le]
  have h1 : r' * (1 / r' * (p.swap.2 * Ia)) = p.1 * Ia := by
    simp only [Prod.snd_swap]; field_simp [hr.ne']
  have h2 : r' * (p.swap.1 * Ja + p.swap.2 * Ia) = r' * (p.1 * Ia + p.2 * Ja) := by
    simp only [Prod.fst_swap, Prod.snd_swap]; ring
  rw [h1, h2]

/-- Optimal reduced pair for the linear problem `(31)`–`(32)`. -/
noncomputable def linMaxPair (Ka Kc Ia Ja K : ℝ) : ℝ × ℝ :=
  if Ka ≤ (Ia / Ja) * Kc then (min (K / Ka) 1, min (max (K - Ka) 0 / Kc) 1)
  else (min (max (K - Kc) 0 / Ka) 1, min (K / Kc) 1)

theorem linMaxPair_def (Ka Kc Ia Ja K : ℝ) :
    linMaxPair Ka Kc Ia Ja K =
      if Ka ≤ (Ia / Ja) * Kc then (min (K / Ka) 1, min (max (K - Ka) 0 / Kc) 1)
      else (min (max (K - Kc) 0 / Ka) 1, min (K / Kc) 1) := rfl

/-- Optimal reduced pair for the interior problem `(33)`. -/
noncomputable def intMaxPair (Ka Kc Ia Ja r' K : ℝ) : ℝ × ℝ :=
  let α := r' / (Ia / Ja)
  (min (min (K / (Ka + α⁻¹ * Kc)) α) 1, min (min (K / (Kc + α * Ka)) α⁻¹) 1)

theorem intMaxPair_def (Ka Kc Ia Ja r' K : ℝ) :
    intMaxPair Ka Kc Ia Ja r' K =
      let α := r' / (Ia / Ja)
      (min (min (K / (Ka + α⁻¹ * Kc)) α) 1, min (min (K / (Kc + α * Ka)) α⁻¹) 1) := rfl

/-- Boundary optimizer branch `(z⁻¹, 1)` vs linear vertex optimizer when `θ_A Ǩ_A < K̂_A`. -/
noncomputable def upperSlopePair (Ka Kc z K : ℝ) : ℝ × ℝ :=
  if 1 ≤ z ∧ Kc + z⁻¹ * Ka ≤ K then (z⁻¹, 1)
  else (min (max (K - Kc) 0 / Ka) 1, min (K / Kc) 1)

theorem upperSlopePair_def (Ka Kc z K : ℝ) :
    upperSlopePair Ka Kc z K =
      if 1 ≤ z ∧ Kc + z⁻¹ * Ka ≤ K then (z⁻¹, 1)
      else (min (max (K - Kc) 0 / Ka) 1, min (K / Kc) 1) := rfl

/-- Sharp global maximizer `(p*, q*)` of `lowerObj` on `reducedBudget Ka Kc K` for all `r' > 0`. -/
noncomputable def lowerMaxPair (Ka Kc Ia Ja r' K : ℝ) : ℝ × ℝ :=
  if r' ≤ 1 then (0, min (K / Kc) 1)
  else
    let θ := Ia / Ja
    let z := θ / (r' - 1)
    if Ka ≤ θ * Kc then
      if 1 ≤ z ∨ K ≤ Ka + z * Kc then intMaxPair Ka Kc Ia Ja (r' - 1) K
      else (1, min ((K - Ka) / Kc) 1)
    else upperSlopePair Ka Kc z K

theorem lowerMaxPair_def (Ka Kc Ia Ja r' K : ℝ) :
    lowerMaxPair Ka Kc Ia Ja r' K =
      if r' ≤ 1 then (0, min (K / Kc) 1)
      else
        let θ := Ia / Ja
        let z := θ / (r' - 1)
        if Ka ≤ θ * Kc then
          if 1 ≤ z ∨ K ≤ Ka + z * Kc then intMaxPair Ka Kc Ia Ja (r' - 1) K
          else (1, min ((K - Ka) / Kc) 1)
        else upperSlopePair Ka Kc z K := rfl

/-- Sharp global maximizer `(p*, q*)` of `upperObj` on `reducedBudget Ka Kc K` for all `r' > 0`. -/
noncomputable def upperMaxPair (Ka Kc Ia Ja r' K : ℝ) : ℝ × ℝ :=
  (lowerMaxPair Kc Ka Ja Ia (1 / r') K).swap

theorem upperMaxPair_def (Ka Kc Ia Ja r' K : ℝ) :
    upperMaxPair Ka Kc Ia Ja r' K = (lowerMaxPair Kc Ka Ja Ia (1 / r') K).swap := rfl

private lemma reducedBudget_swap {Ka Kc K : ℝ} {p : ℝ × ℝ} :
    p ∈ reducedBudget Ka Kc K ↔ p.swap ∈ reducedBudget Kc Ka K := by
  simp only [mem_reducedBudget_iff, Prod.fst_swap, Prod.snd_swap]
  constructor <;> rintro ⟨h1, h2, h3, h4, h5⟩ <;> exact ⟨h3, h4, h1, h2, by linarith⟩

private lemma min_div_one_mul_add_max_sub' {a b K : ℝ} (ha : 0 < a) (hb : 0 < b) :
    min (K / a) 1 * a + min (max (K - a) 0 / b) 1 * b = min K (a + b) := by
  have h1 : min (K / a) 1 * a = min K a := by
    rw [min_mul_of_nonneg _ _ ha.le, div_mul_cancel₀ _ ha.ne', one_mul]
  have h2 : min (max (K - a) 0 / b) 1 * b = min (max (K - a) 0) b := by
    rw [min_mul_of_nonneg _ _ hb.le, div_mul_cancel₀ _ hb.ne', one_mul]
  rw [h1, h2]
  rcases le_or_gt K a with hKa | haK
  · rw [max_eq_right (sub_nonpos.2 hKa), min_eq_left hb.le, add_zero, min_eq_left hKa,
      min_eq_left (by linarith)]
  · rw [max_eq_left (sub_nonneg.2 haK.le), min_eq_right haK.le]
    rcases le_or_gt (K - a) b with hKb | hbK
    · rw [min_eq_left hKb, min_eq_left (by linarith)]; ring
    · rw [min_eq_right hbK.le, min_eq_right (by linarith)]

private lemma linMax_attained_le {Ka Kc Ia Ja K : ℝ} (hKa : 0 < Ka) (hKc : 0 < Kc)
    (hIa : 0 < Ia) (hJa : 0 < Ja) (hK : 0 ≤ K) (hslope : Ka ≤ (Ia / Ja) * Kc) :
    (min (K / Ka) 1, min (max (K - Ka) 0 / Kc) 1) ∈ reducedBudget Ka Kc K ∧
      ∀ p ∈ reducedBudget Ka Kc K,
        linObj Ia Ja p ≤ linObj Ia Ja (min (K / Ka) 1, min (max (K - Ka) 0 / Kc) 1) := by
  refine ⟨⟨le_min (div_nonneg hK hKa.le) zero_le_one, min_le_right _ _,
    le_min (div_nonneg (le_max_right _ _) hKc.le) zero_le_one, min_le_right _ _,
    by rw [min_div_one_mul_add_max_sub' hKa hKc]; exact min_le_left _ _⟩, ?_⟩
  rintro ⟨p, q⟩ ⟨hp0, hp1, hq0, hq1, hbud⟩
  have hprod : Ja * Ka ≤ Ia * Kc := by
    have := mul_le_mul_of_nonneg_right hslope hJa.le
    rw [div_mul_eq_mul_div, div_mul_cancel₀ _ hJa.ne'] at this
    linarith
  simp only [linObj_def]
  rcases le_or_gt K Ka with hKKa | hKaK
  · rw [min_eq_left ((div_le_one hKa).2 hKKa), max_eq_right (sub_nonpos.2 hKKa), zero_div,
      min_eq_left zero_le_one, zero_mul, add_zero]
    have hmul : (p * Ia + q * Ja) * (Ka * Kc) ≤ ((K / Ka) * Ia) * (Ka * Kc) := by
      have hk : p * Ka * (Ia * Kc) + q * Kc * (Ja * Ka) ≤ (p * Ka + q * Kc) * (Ia * Kc) := by
        nlinarith [mul_nonneg hq0 hKc.le]
      calc (p * Ia + q * Ja) * (Ka * Kc) = p * Ka * (Ia * Kc) + q * Kc * (Ja * Ka) := by ring
        _ ≤ (p * Ka + q * Kc) * (Ia * Kc) := hk
        _ ≤ K * (Ia * Kc) := mul_le_mul_of_nonneg_right hbud (by positivity)
        _ = ((K / Ka) * Ia) * (Ka * Kc) := by field_simp [hKa.ne']
    exact le_of_mul_le_mul_right hmul (mul_pos hKa hKc)
  · rw [min_eq_right ((one_le_div hKa).2 hKaK.le), max_eq_left (sub_nonneg.2 hKaK.le), one_mul]
    rcases le_or_gt (K - Ka) Kc with hKb | hKcK
    · rw [min_eq_left ((div_le_one hKc).2 hKb)]
      have hmul : (p * Ia + q * Ja) * Kc ≤ (Ia + (K - Ka) / Kc * Ja) * Kc := by
        calc (p * Ia + q * Ja) * Kc = p * (Ia * Kc) + (q * Kc) * Ja := by ring
          _ ≤ p * (Ia * Kc) + (K - p * Ka) * Ja := by nlinarith
          _ = K * Ja + p * (Ia * Kc - Ja * Ka) := by ring
          _ ≤ K * Ja + 1 * (Ia * Kc - Ja * Ka) := by nlinarith
          _ = (Ia + (K - Ka) / Kc * Ja) * Kc := by field_simp [hKc.ne']; ring
      exact le_of_mul_le_mul_right hmul hKc
    · rw [min_eq_right ((one_le_div hKc).2 hKcK.le), one_mul]
      exact add_le_add (mul_le_of_le_one_left hIa.le hp1) (mul_le_of_le_one_left hJa.le hq1)

/-- Attainment of `nullMax` for `|A| = ℓ` with `ℓ = 0 ∨ r' ≤ 1` (`(34)` `\label{LB_00}`). -/
theorem nullMax_attained {Ka Kc Ja K : ℝ} (hKa : 0 ≤ Ka) (hKc : 0 < Kc) (hJa : 0 ≤ Ja)
    (hK : 0 ≤ K) :
    (0, min (K / Kc) 1) ∈ reducedBudget Ka Kc K ∧
      ∀ p ∈ reducedBudget Ka Kc K, p.2 * Ja ≤ min (K / Kc) 1 * Ja := by
  refine ⟨⟨le_rfl, zero_le_one, le_min (div_nonneg hK hKc.le) zero_le_one, min_le_right _ _, ?_⟩,
    ?_⟩
  · rw [zero_mul, zero_add, min_mul_of_nonneg _ _ hKc.le, div_mul_cancel₀ _ hKc.ne', one_mul]
    exact min_le_left _ _
  · rintro ⟨p, q⟩ ⟨hp0, _, _, hq1, hbud⟩
    refine mul_le_mul_of_nonneg_right (le_min ?_ hq1) hJa
    rw [le_div_iff₀ hKc]
    nlinarith

/-- Attainment of `anomMax` for `|A| = u` with `u = M ∨ 1 ≤ r'` (`(37)` `\label{LB_11}`). -/
theorem anomMax_attained {Ka Kc Ia K : ℝ} (hKa : 0 < Ka) (hKc : 0 ≤ Kc) (hIa : 0 ≤ Ia)
    (hK : 0 ≤ K) :
    (min (K / Ka) 1, 0) ∈ reducedBudget Ka Kc K ∧
      ∀ p ∈ reducedBudget Ka Kc K, p.1 * Ia ≤ min (K / Ka) 1 * Ia := by
  have h := nullMax_attained hKc hKa hIa hK
  refine ⟨reducedBudget_swap.2 h.1, fun p hp ↦ h.2 p.swap (reducedBudget_swap.1 hp)⟩

/-- Exact attainment of the linear objective `linObj` on `reducedBudget` (`(31)`–`(32)`
`\label{xy_gap1}`). -/
theorem linMax_attained {Ka Kc Ia Ja K : ℝ} (hKa : 0 < Ka) (hKc : 0 < Kc) (hIa : 0 < Ia)
    (hJa : 0 < Ja) (hK : 0 ≤ K) :
    linMaxPair Ka Kc Ia Ja K ∈ reducedBudget Ka Kc K ∧
      ∀ p ∈ reducedBudget Ka Kc K, linObj Ia Ja p ≤ linObj Ia Ja (linMaxPair Ka Kc Ia Ja K) := by
  by_cases hslope : Ka ≤ (Ia / Ja) * Kc
  · simp only [linMaxPair_def, ite_eq_left hslope]
    exact linMax_attained_le hKa hKc hIa hJa hK hslope
  · have hslope' : Kc ≤ (Ja / Ia) * Ka := by
      have hlt := lt_of_not_ge hslope
      have h1 : Ia * Kc < Ja * Ka := by
        have := mul_lt_mul_of_pos_right hlt hJa
        field_simp [hJa.ne'] at this
        linarith
      rw [div_mul_eq_mul_div, le_div_iff₀ hIa]
      linarith
    have hswap := linMax_attained_le hKc hKa hJa hIa hK hslope'
    have hpair : linMaxPair Ka Kc Ia Ja K =
        (min (K / Kc) 1, min (max (K - Kc) 0 / Ka) 1).swap := by
      simp [linMaxPair_def, hslope]
    rw [hpair]
    refine ⟨reducedBudget_swap.2 hswap.1, fun p hp ↦ ?_⟩
    have := hswap.2 p.swap (reducedBudget_swap.1 hp)
    simpa [linObj_def, Prod.fst_swap, Prod.snd_swap, add_comm] using this

/-- Balance identity `p.1 * Ia = r' * (p.2 * Ja)` for the interior maximizer `intMaxPair`. -/
theorem intMaxPair_ratio_eq {Ka Kc Ia Ja r' K : ℝ} (hIa : 0 < Ia) (hJa : 0 < Ja)
    (hr : 0 < r') :
    let p := intMaxPair Ka Kc Ia Ja r' K
    p.1 * Ia = r' * (p.2 * Ja) := by
  simp only [intMaxPair_def]
  set α := r' / (Ia / Ja)
  have hα : 0 < α := div_pos hr (div_pos hIa hJa)
  have hαi : 0 < α⁻¹ := inv_pos.2 hα
  have hrat : α⁻¹ * min (min (K / (Ka + α⁻¹ * Kc)) α) 1 =
      min (min (K / (Kc + α * Ka)) α⁻¹) 1 := by
    rw [mul_min_of_nonneg _ _ hαi.le, mul_min_of_nonneg _ _ hαi.le, mul_one, inv_mul_cancel₀ hα.ne']
    have hdiv : α⁻¹ * (K / (Ka + α⁻¹ * Kc)) = K / (Kc + α * Ka) := by
      field_simp [hα.ne']; ring
    rw [hdiv]
    rcases le_or_gt α 1 with hle | hgt
    · have hge : 1 ≤ α⁻¹ := (one_le_inv₀ hα).2 hle
      rw [min_assoc, min_eq_left hge, min_assoc, min_eq_right hge]
    · have hle1 : α⁻¹ ≤ 1 := inv_le_one_of_one_le₀ hgt.le
      rw [min_assoc, min_eq_right hle1]
      symm
      rw [min_assoc, min_eq_left hle1]
  have heq : min (min (K / (Ka + α⁻¹ * Kc)) α) 1 =
      α * min (min (K / (Kc + α * Ka)) α⁻¹) 1 := by
    rw [← hrat, ← mul_assoc, mul_inv_cancel₀ hα.ne', one_mul]
  rw [heq]
  simp only [α]
  field_simp [hIa.ne', hJa.ne']

private lemma intMaxPair_mem {Ka Kc Ia Ja r' K : ℝ} (hKa : 0 < Ka) (hKc : 0 < Kc)
    (hIa : 0 < Ia) (hJa : 0 < Ja) (hr : 0 < r') (hK : 0 ≤ K) :
    intMaxPair Ka Kc Ia Ja r' K ∈ reducedBudget Ka Kc K := by
  have hrat := intMaxPair_ratio_eq (Ka := Ka) (Kc := Kc) hIa hJa hr (K := K)
  set α := r' / (Ia / Ja)
  have hα : 0 < α := div_pos hr (div_pos hIa hJa)
  have hαi : 0 < α⁻¹ := inv_pos.2 hα
  have hden : 0 < Ka + α⁻¹ * Kc := by positivity
  have hp0 : 0 ≤ (intMaxPair Ka Kc Ia Ja r' K).1 := by
    simp only [intMaxPair_def]; positivity
  have hp1 : (intMaxPair Ka Kc Ia Ja r' K).1 ≤ 1 := by
    simp only [intMaxPair_def]; exact min_le_right _ _
  have hq0 : 0 ≤ (intMaxPair Ka Kc Ia Ja r' K).2 := by
    simp only [intMaxPair_def]; positivity
  have hq1 : (intMaxPair Ka Kc Ia Ja r' K).2 ≤ 1 := by
    simp only [intMaxPair_def]; exact min_le_right _ _
  have hq_eq : (intMaxPair Ka Kc Ia Ja r' K).2 = α⁻¹ * (intMaxPair Ka Kc Ia Ja r' K).1 := by
    have : (intMaxPair Ka Kc Ia Ja r' K).2 * (r' * Ja) =
        ((Ia / (r' * Ja)) * (intMaxPair Ka Kc Ia Ja r' K).1) * (r' * Ja) := by
      have hmul : r' * ((intMaxPair Ka Kc Ia Ja r' K).2 * Ja) =
          (intMaxPair Ka Kc Ia Ja r' K).2 * (r' * Ja) := by ring
      rw [← hmul, ← hrat]
      field_simp [hr.ne', hJa.ne']
    have hq' := mul_right_cancel₀ (mul_pos hr hJa).ne' this
    rw [hq']; simp only [α]; field_simp [hIa.ne', hJa.ne', hr.ne']
  have hp_le : (intMaxPair Ka Kc Ia Ja r' K).1 ≤ K / (Ka + α⁻¹ * Kc) := by
    simp only [intMaxPair_def]; exact (min_le_left _ _).trans (min_le_left _ _)
  have hbud : (intMaxPair Ka Kc Ia Ja r' K).1 * Ka + (intMaxPair Ka Kc Ia Ja r' K).2 * Kc ≤ K := by
    calc (intMaxPair Ka Kc Ia Ja r' K).1 * Ka + (intMaxPair Ka Kc Ia Ja r' K).2 * Kc
          = (intMaxPair Ka Kc Ia Ja r' K).1 * (Ka + α⁻¹ * Kc) := by rw [hq_eq]; ring
      _ ≤ (K / (Ka + α⁻¹ * Kc)) * (Ka + α⁻¹ * Kc) := mul_le_mul_of_nonneg_right hp_le hden.le
      _ = K := div_mul_cancel₀ _ hden.ne'
  exact ⟨hp0, hp1, hq0, hq1, hbud⟩

/-- Exact attainment of the interior max-min objective `intObj` on `reducedBudget` (`(33)`
`\label{LB_int}`). -/
theorem intMax_attained {Ka Kc Ia Ja r' K : ℝ} (hKa : 0 < Ka) (hKc : 0 < Kc)
    (hIa : 0 < Ia) (hJa : 0 < Ja) (hr : 0 < r') (hK : 0 ≤ K) :
    intMaxPair Ka Kc Ia Ja r' K ∈ reducedBudget Ka Kc K ∧
      ∀ p ∈ reducedBudget Ka Kc K,
        intObj Ia Ja r' p ≤ intObj Ia Ja r' (intMaxPair Ka Kc Ia Ja r' K) := by
  refine ⟨intMaxPair_mem hKa hKc hIa hJa hr hK, ?_⟩
  have hrat := intMaxPair_ratio_eq (Ka := Ka) (Kc := Kc) hIa hJa hr (K := K)
  have hint : intObj Ia Ja r' (intMaxPair Ka Kc Ia Ja r' K) =
      (intMaxPair Ka Kc Ia Ja r' K).1 * Ia := by
    rw [intObj_def, ← hrat, min_self]
  rw [hint]
  rintro ⟨p, q⟩ ⟨hp0, hp1, hq0, hq1, hbud⟩
  rw [intObj_def]
  rcases le_or_gt p (intMaxPair Ka Kc Ia Ja r' K).1 with hp | hp
  · exact (min_le_left _ _).trans (mul_le_mul_of_nonneg_right hp hIa.le)
  · refine (min_le_right _ _).trans ?_
    rw [hrat]
    refine mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right ?_ hJa.le) hr.le
    set α := r' / (Ia / Ja)
    have hα : 0 < α := div_pos hr (div_pos hIa hJa)
    have hαi : 0 < α⁻¹ := inv_pos.2 hα
    have hden : 0 < Ka + α⁻¹ * Kc := by positivity
    have hfst : (intMaxPair Ka Kc Ia Ja r' K).1 =
        min (min (K / (Ka + α⁻¹ * Kc)) α) 1 := rfl
    rcases le_or_gt 1 (min (K / (Ka + α⁻¹ * Kc)) α) with h1 | hlt1
    · have : (intMaxPair Ka Kc Ia Ja r' K).1 = 1 := by rw [hfst, min_eq_right h1]
      linarith
    · rcases le_or_gt α (K / (Ka + α⁻¹ * Kc)) with hαK | hKα
      · have hαlt1 : α < 1 := by rwa [min_eq_right hαK] at hlt1
        have hpstar : (intMaxPair Ka Kc Ia Ja r' K).1 = α := by
          rw [hfst, min_eq_right hαK, min_eq_left hαlt1.le]
        have hqstar : (intMaxPair Ka Kc Ia Ja r' K).2 = 1 := by
          have : (intMaxPair Ka Kc Ia Ja r' K).2 * Ja = Ja := by
            have hsym := hrat.symm; rw [hpstar] at hsym
            simp only [α] at hsym
            have hrq : r' * ((intMaxPair Ka Kc Ia Ja r' K).2 * Ja) = r' * Ja := by
              calc r' * ((intMaxPair Ka Kc Ia Ja r' K).2 * Ja) = (r' / (Ia / Ja)) * Ia := hsym
                _ = r' * Ja := by field_simp [hIa.ne', hJa.ne']
            exact mul_left_cancel₀ hr.ne' hrq
          exact mul_right_cancel₀ hJa.ne' (this.trans (one_mul Ja).symm)
        linarith
      · have hklt1 : K / (Ka + α⁻¹ * Kc) < 1 := by rwa [min_eq_left hKα.le] at hlt1
        have hpstar : (intMaxPair Ka Kc Ia Ja r' K).1 = K / (Ka + α⁻¹ * Kc) := by
          rw [hfst, min_eq_left hKα.le, min_eq_left hklt1.le]
        have hq_eq : (intMaxPair Ka Kc Ia Ja r' K).2 =
            α⁻¹ * (intMaxPair Ka Kc Ia Ja r' K).1 := by
          have hrq : r' * ((intMaxPair Ka Kc Ia Ja r' K).2 * Ja) =
              r' * ((α⁻¹ * (intMaxPair Ka Kc Ia Ja r' K).1) * Ja) := by
            rw [← hrat]; simp only [α]; field_simp [hIa.ne', hJa.ne', hr.ne']
          exact mul_right_cancel₀ hJa.ne' (mul_left_cancel₀ hr.ne' hrq)
        have hbud_eq : (intMaxPair Ka Kc Ia Ja r' K).1 * Ka +
            (intMaxPair Ka Kc Ia Ja r' K).2 * Kc = K := by
          calc (intMaxPair Ka Kc Ia Ja r' K).1 * Ka + (intMaxPair Ka Kc Ia Ja r' K).2 * Kc
                = (intMaxPair Ka Kc Ia Ja r' K).1 * (Ka + α⁻¹ * Kc) := by rw [hq_eq]; ring
            _ = K := by rw [hpstar, div_mul_cancel₀ _ hden.ne']
        nlinarith

private lemma upperSlopePair_mem_Icc {Ka Kc z K : ℝ} (hKa : 0 < Ka) (hKc : 0 < Kc) (hz : 0 < z)
    (hK : 0 ≤ K) :
    (upperSlopePair Ka Kc z K).1 ∈ Set.Icc (0 : ℝ) 1 ∧
      (upperSlopePair Ka Kc z K).2 ∈ Set.Icc (0 : ℝ) 1 := by
  by_cases h : 1 ≤ z ∧ Kc + z⁻¹ * Ka ≤ K
  · simp only [upperSlopePair, ite_eq_left h]
    exact ⟨⟨(inv_pos.2 hz).le, inv_le_one_of_one_le₀ h.1⟩, ⟨zero_le_one, le_rfl⟩⟩
  · simp only [upperSlopePair, ite_eq_right h]
    exact ⟨⟨le_min (div_nonneg (le_max_right _ _) hKa.le) zero_le_one, min_le_right _ _⟩,
      ⟨le_min (div_nonneg hK hKc.le) zero_le_one, min_le_right _ _⟩⟩

private lemma upperSlopePair_pos_snd {Ka Kc z K : ℝ} (hKc : 0 < Kc) (hK : 0 < K) :
    0 < (upperSlopePair Ka Kc z K).2 := by
  by_cases h : 1 ≤ z ∧ Kc + z⁻¹ * Ka ≤ K
  · simp [upperSlopePair, h]
  · simp only [upperSlopePair, ite_eq_right h]; positivity

private lemma upperSlopePair_mono {Ka Kc z K₁ K₂ : ℝ} (hKa : 0 < Ka) (hKc : 0 < Kc) (hz : 0 < z)
    (hK : K₁ ≤ K₂) :
    (upperSlopePair Ka Kc z K₁).1 ≤ (upperSlopePair Ka Kc z K₂).1 ∧
      (upperSlopePair Ka Kc z K₁).2 ≤ (upperSlopePair Ka Kc z K₂).2 := by
  by_cases h1 : 1 ≤ z ∧ Kc + z⁻¹ * Ka ≤ K₁ <;> by_cases h2 : 1 ≤ z ∧ Kc + z⁻¹ * Ka ≤ K₂
  · simp [upperSlopePair, h1, h2]
  · exfalso; exact h2 ⟨h1.1, h1.2.trans hK⟩
  · simp only [upperSlopePair, ite_eq_right h1, ite_eq_left h2]
    have hlt : K₁ < Kc + z⁻¹ * Ka := lt_of_not_ge (fun hk ↦ h1 ⟨h2.1, hk⟩)
    refine ⟨min_le_of_left_le ?_, min_le_right _ _⟩
    rw [div_le_iff₀ hKa]
    have : K₁ - Kc ≤ z⁻¹ * Ka := by linarith
    exact max_le this (mul_nonneg (inv_pos.2 hz).le hKa.le)
  · simp only [upperSlopePair, ite_eq_right h1, ite_eq_right h2]
    exact ⟨by gcongr, by gcongr⟩

private lemma upperSlopePair_at_M {Ka Kc z M : ℝ} (hKa : 0 < Ka) (hKc : 0 < Kc)
    (hsum : Ka + Kc ≤ M) : (upperSlopePair Ka Kc z M).2 = 1 := by
  by_cases h : 1 ≤ z ∧ Kc + z⁻¹ * Ka ≤ M
  · simp [upperSlopePair, h]
  · simp only [upperSlopePair, ite_eq_right h, min_eq_right_iff, one_le_div hKc]
    linarith

private lemma upperSlopePair_budget {Ka Kc z K M : ℝ} (hKa : 0 < Ka) (hKc : 0 < Kc)
    (hsum : Ka + Kc ≤ M) :
    (upperSlopePair Ka Kc z K).1 * Ka + (upperSlopePair Ka Kc z K).2 * Kc =
      min K ((upperSlopePair Ka Kc z M).1 * Ka + (upperSlopePair Ka Kc z M).2 * Kc) := by
  by_cases hz1 : 1 ≤ z
  · have hzi : z⁻¹ ≤ 1 := inv_le_one_of_one_le₀ hz1
    have hM : 1 ≤ z ∧ Kc + z⁻¹ * Ka ≤ M := ⟨hz1, by nlinarith⟩
    have hMval : (upperSlopePair Ka Kc z M).1 * Ka + (upperSlopePair Ka Kc z M).2 * Kc =
        z⁻¹ * Ka + Kc := by
      simp [upperSlopePair, hM]
    rw [hMval]
    by_cases hK : Kc + z⁻¹ * Ka ≤ K
    · rw [upperSlopePair_def, ite_eq_left ⟨hz1, hK⟩, one_mul, min_eq_right (by linarith)]
    · push Not at hK
      have hnot : ¬ (1 ≤ z ∧ Kc + z⁻¹ * Ka ≤ K) := fun hk ↦ hK.not_ge hk.2
      rw [upperSlopePair_def, ite_eq_right hnot, add_comm,
        min_div_one_mul_add_max_sub' hKc hKa, min_eq_left (by nlinarith),
        min_eq_left (by linarith)]
  · push Not at hz1
    have hnotK : ¬ (1 ≤ z ∧ Kc + z⁻¹ * Ka ≤ K) := fun hk ↦ hz1.not_ge hk.1
    have hnotM : ¬ (1 ≤ z ∧ Kc + z⁻¹ * Ka ≤ M) := fun hk ↦ hz1.not_ge hk.1
    have hMval : (upperSlopePair Ka Kc z M).1 * Ka + (upperSlopePair Ka Kc z M).2 * Kc =
        Kc + Ka := by
      rw [upperSlopePair_def, ite_eq_right hnotM, add_comm,
        min_div_one_mul_add_max_sub' hKc hKa, min_eq_right (by linarith)]
    rw [hMval, upperSlopePair_def, ite_eq_right hnotK, add_comm,
      min_div_one_mul_add_max_sub' hKc hKa]

theorem lowerMaxPair_eq_of_gt_slope_le_int {Ka Kc Ia Ja r' K : ℝ} (hr : 1 < r')
    (hslope : Ka ≤ (Ia / Ja) * Kc)
    (hsub : 1 ≤ (Ia / Ja) / (r' - 1) ∨ K ≤ Ka + ((Ia / Ja) / (r' - 1)) * Kc) :
    lowerMaxPair Ka Kc Ia Ja r' K = intMaxPair Ka Kc Ia Ja (r' - 1) K := by
  rw [lowerMaxPair_def, ite_eq_right (not_le.2 hr), ite_eq_left hslope, ite_eq_left hsub]

theorem lowerMaxPair_eq_of_gt_slope_le_bdry {Ka Kc Ia Ja r' K : ℝ} (hr : 1 < r')
    (hslope : Ka ≤ (Ia / Ja) * Kc)
    (hz : (Ia / Ja) / (r' - 1) < 1) (hK : Ka + ((Ia / Ja) / (r' - 1)) * Kc < K) :
    lowerMaxPair Ka Kc Ia Ja r' K = (1, min ((K - Ka) / Kc) 1) := by
  rw [lowerMaxPair_def, ite_eq_right (not_le.2 hr), ite_eq_left hslope,
    ite_eq_right (not_or.2 ⟨not_le.2 hz, not_le.2 hK⟩)]

theorem lowerMaxPair_eq_of_gt_slope_gt_bdry {Ka Kc Ia Ja r' K : ℝ} (hr : 1 < r')
    (hslope : (Ia / Ja) * Kc < Ka)
    (hz : 1 ≤ (Ia / Ja) / (r' - 1)) (hK : Kc + ((Ia / Ja) / (r' - 1))⁻¹ * Ka ≤ K) :
    lowerMaxPair Ka Kc Ia Ja r' K = (((Ia / Ja) / (r' - 1))⁻¹, 1) := by
  rw [lowerMaxPair_def, ite_eq_right (not_le.2 hr), ite_eq_right (not_le.2 hslope),
    upperSlopePair_def, ite_eq_left ⟨hz, hK⟩]

theorem lowerMaxPair_eq_of_gt_slope_gt_lin {Ka Kc Ia Ja r' K : ℝ} (hr : 1 < r')
    (hslope : (Ia / Ja) * Kc < Ka)
    (h : ¬ (1 ≤ (Ia / Ja) / (r' - 1) ∧ Kc + ((Ia / Ja) / (r' - 1))⁻¹ * Ka ≤ K)) :
    lowerMaxPair Ka Kc Ia Ja r' K = (min (max (K - Kc) 0 / Ka) 1, min (K / Kc) 1) := by
  rw [lowerMaxPair_def, ite_eq_right (not_le.2 hr), ite_eq_right (not_le.2 hslope),
    upperSlopePair_def, ite_eq_right h]

private lemma lowerMaxPair_of_gt_one_mem {Ka Kc Ia Ja r' K : ℝ} (hKa : 0 < Ka) (hKc : 0 < Kc)
    (hIa : 0 < Ia) (hJa : 0 < Ja) (hr : 1 < r') (hK : 0 ≤ K) :
    lowerMaxPair Ka Kc Ia Ja r' K ∈ reducedBudget Ka Kc K := by
  have hz : 0 < (Ia / Ja) / (r' - 1) := div_pos (div_pos hIa hJa) (sub_pos.2 hr)
  rw [lowerMaxPair_def, ite_eq_right (not_le.2 hr)]
  by_cases hslope : Ka ≤ (Ia / Ja) * Kc
  · rw [ite_eq_left hslope]
    by_cases hsub : 1 ≤ (Ia / Ja) / (r' - 1) ∨ K ≤ Ka + ((Ia / Ja) / (r' - 1)) * Kc
    · rw [ite_eq_left hsub]; exact intMaxPair_mem hKa hKc hIa hJa (sub_pos.2 hr) hK
    · rw [ite_eq_right hsub]; push Not at hsub
      refine ⟨zero_le_one, le_rfl,
        le_min (div_nonneg (by nlinarith) hKc.le) zero_le_one, min_le_right _ _, ?_⟩
      rw [one_mul, min_mul_of_nonneg _ _ hKc.le, div_mul_cancel₀ _ hKc.ne', one_mul]
      linarith [min_le_left (K - Ka) Kc]
  · rw [ite_eq_right hslope]
    obtain ⟨hp, hq⟩ := upperSlopePair_mem_Icc hKa hKc hz hK
    refine ⟨hp.1, hp.2, hq.1, hq.2, ?_⟩
    by_cases h : 1 ≤ (Ia / Ja) / (r' - 1) ∧
        Kc + ((Ia / Ja) / (r' - 1))⁻¹ * Ka ≤ K
    · simp only [upperSlopePair, ite_eq_left h, one_mul]; linarith [h.2]
    · simp only [upperSlopePair, ite_eq_right h]
      rw [add_comm, min_div_one_mul_add_max_sub' hKc hKa]
      exact min_le_left _ _

/-- Feasibility of `lowerMaxPair` in `reducedBudget Ka Kc K`. -/
theorem lowerMaxPair_mem_reducedBudget {Ka Kc Ia Ja r' K : ℝ} (hKa : 0 < Ka) (hKc : 0 < Kc)
    (hIa : 0 < Ia) (hJa : 0 < Ja) (hK : 0 ≤ K) :
    lowerMaxPair Ka Kc Ia Ja r' K ∈ reducedBudget Ka Kc K := by
  by_cases hr1 : r' ≤ 1
  · rw [lowerMaxPair_def, ite_eq_left hr1]
    exact (nullMax_attained hKa.le hKc hJa.le hK).1
  · exact lowerMaxPair_of_gt_one_mem hKa hKc hIa hJa (lt_of_not_ge hr1) hK

/-- Strict positivity of the second coordinate of `lowerMaxPair` for `1 < r'` and `0 < K`. -/
theorem lowerMaxPair_pos_snd {Ka Kc Ia Ja r' K : ℝ} (hKa : 0 < Ka) (hKc : 0 < Kc)
    (hIa : 0 < Ia) (hJa : 0 < Ja) (hr : 1 < r') (hK : 0 < K) :
    0 < (lowerMaxPair Ka Kc Ia Ja r' K).2 := by
  have hr' : 0 < r' - 1 := sub_pos.2 hr
  have hz : 0 < (Ia / Ja) / (r' - 1) := div_pos (div_pos hIa hJa) hr'
  rw [lowerMaxPair_def, ite_eq_right (not_le.2 hr)]
  by_cases hslope : Ka ≤ (Ia / Ja) * Kc
  · rw [ite_eq_left hslope]
    by_cases hsub : 1 ≤ (Ia / Ja) / (r' - 1) ∨ K ≤ Ka + ((Ia / Ja) / (r' - 1)) * Kc
    · rw [ite_eq_left hsub]; simp only [intMaxPair_def]; positivity
    · rw [ite_eq_right hsub]; push Not at hsub
      exact lt_min (div_pos (by nlinarith) hKc) zero_lt_one
  · rw [ite_eq_right hslope]; exact upperSlopePair_pos_snd hKc hK

/-- Monotonicity of both coordinates of `lowerMaxPair` in the budget `K` for `1 < r'`. -/
theorem lowerMaxPair_mono {Ka Kc Ia Ja r' K₁ K₂ : ℝ} (hKa : 0 < Ka) (hKc : 0 < Kc)
    (hIa : 0 < Ia) (hJa : 0 < Ja) (hr : 1 < r') (hK : K₁ ≤ K₂) :
    (lowerMaxPair Ka Kc Ia Ja r' K₁).1 ≤ (lowerMaxPair Ka Kc Ia Ja r' K₂).1 ∧
      (lowerMaxPair Ka Kc Ia Ja r' K₁).2 ≤ (lowerMaxPair Ka Kc Ia Ja r' K₂).2 := by
  have hr' : 0 < r' - 1 := sub_pos.2 hr
  have hz : 0 < (Ia / Ja) / (r' - 1) := div_pos (div_pos hIa hJa) hr'
  rw [lowerMaxPair_def, lowerMaxPair_def, ite_eq_right (not_le.2 hr), ite_eq_right (not_le.2 hr)]
  by_cases hslope : Ka ≤ (Ia / Ja) * Kc
  · rw [ite_eq_left hslope, ite_eq_left hslope]
    by_cases h1 : 1 ≤ (Ia / Ja) / (r' - 1) ∨ K₁ ≤ Ka + ((Ia / Ja) / (r' - 1)) * Kc <;>
      by_cases h2 : 1 ≤ (Ia / Ja) / (r' - 1) ∨ K₂ ≤ Ka + ((Ia / Ja) / (r' - 1)) * Kc
    · rw [ite_eq_left h1, ite_eq_left h2]
      simp only [intMaxPair_def]
      have hα : 0 < (r' - 1) / (Ia / Ja) := div_pos hr' (div_pos hIa hJa)
      have hd1 : 0 < Ka + ((r' - 1) / (Ia / Ja))⁻¹ * Kc := by positivity
      have hd2 : 0 < Kc + ((r' - 1) / (Ia / Ja)) * Ka := by positivity
      exact ⟨by gcongr, by gcongr⟩
    · push Not at h2
      rw [ite_eq_left h1, ite_eq_right (not_or.2 ⟨not_le.2 h2.1, not_le.2 h2.2⟩)]
      rcases h1 with hz1 | h1K
      · exact (h2.1.not_ge hz1).elim
      · refine ⟨min_le_right _ _, ?_⟩
        simp only [intMaxPair_def]
        have hα : (r' - 1) / (Ia / Ja) = ((Ia / Ja) / (r' - 1))⁻¹ := by rw [inv_div]
        rw [hα, inv_inv]
        have hd : 0 < Kc + ((Ia / Ja) / (r' - 1))⁻¹ * Ka := by positivity
        have hs1 : K₁ / (Kc + ((Ia / Ja) / (r' - 1))⁻¹ * Ka) ≤ (Ia / Ja) / (r' - 1) := by
          rw [div_le_iff₀ hd]
          calc K₁ ≤ Ka + ((Ia / Ja) / (r' - 1)) * Kc := h1K
            _ = ((Ia / Ja) / (r' - 1)) * (Kc + ((Ia / Ja) / (r' - 1))⁻¹ * Ka) := by
                field_simp [hz.ne']; ring
        have hs2 : (Ia / Ja) / (r' - 1) < (K₂ - Ka) / Kc := by
          rw [lt_div_iff₀ hKc]; linarith [h2.2]
        exact min_le_min (min_le_of_left_le (hs1.trans hs2.le)) le_rfl
    · push Not at h1
      exfalso; rcases h2 with hz2 | h2K
      · exact h1.1.not_ge hz2
      · linarith [h1.2]
    · push Not at h1 h2
      rw [ite_eq_right (not_or.2 ⟨not_le.2 h1.1, not_le.2 h1.2⟩),
        ite_eq_right (not_or.2 ⟨not_le.2 h2.1, not_le.2 h2.2⟩)]
      exact ⟨le_rfl, by dsimp; gcongr⟩
  · rw [ite_eq_right hslope, ite_eq_right hslope]
    exact upperSlopePair_mono hKa hKc hz hK

/-- At full budget `M` with `Ka + Kc ≤ M`, at least one coordinate of `lowerMaxPair` equals `1`. -/
theorem lowerMaxPair_at_M {Ka Kc Ia Ja r' M : ℝ} (hKa : 0 < Ka) (hKc : 0 < Kc)
    (hIa : 0 < Ia) (hJa : 0 < Ja) (hr : 1 < r') (hsum : Ka + Kc ≤ M) :
    (lowerMaxPair Ka Kc Ia Ja r' M).1 = 1 ∨ (lowerMaxPair Ka Kc Ia Ja r' M).2 = 1 := by
  have hr' : 0 < r' - 1 := sub_pos.2 hr
  rw [lowerMaxPair_def, ite_eq_right (not_le.2 hr)]
  by_cases hslope : Ka ≤ (Ia / Ja) * Kc
  · rw [ite_eq_left hslope]
    by_cases hz1 : 1 ≤ (Ia / Ja) / (r' - 1)
    · rw [ite_eq_left (Or.inl hz1)]
      right
      simp only [intMaxPair_def]
      have hα : (r' - 1) / (Ia / Ja) = ((Ia / Ja) / (r' - 1))⁻¹ := by rw [inv_div]
      rw [hα, inv_inv]
      have hzi : ((Ia / Ja) / (r' - 1))⁻¹ ≤ 1 := inv_le_one_of_one_le₀ hz1
      have hd : 0 < Kc + ((Ia / Ja) / (r' - 1))⁻¹ * Ka := by positivity
      rw [min_assoc, min_eq_right hz1, min_eq_right_iff, one_le_div hd]
      nlinarith
    · push Not at hz1
      have hM : ¬ (1 ≤ (Ia / Ja) / (r' - 1) ∨ M ≤ Ka + ((Ia / Ja) / (r' - 1)) * Kc) :=
        not_or.2 ⟨not_le.2 hz1, not_le.2 (by nlinarith)⟩
      rw [ite_eq_right hM]
      exact Or.inl rfl
  · rw [ite_eq_right hslope]
    exact Or.inr (upperSlopePair_at_M hKa hKc hsum)

/-- Budget identity for `lowerMaxPair`: `p.1 * Ka + p.2 * Kc = min K (pM.1 * Ka + pM.2 * Kc)`. -/
theorem lowerMaxPair_budget {Ka Kc Ia Ja r' K M : ℝ} (hKa : 0 < Ka) (hKc : 0 < Kc)
    (hIa : 0 < Ia) (hJa : 0 < Ja) (hr : 1 < r') (hsum : Ka + Kc ≤ M) :
    (lowerMaxPair Ka Kc Ia Ja r' K).1 * Ka + (lowerMaxPair Ka Kc Ia Ja r' K).2 * Kc =
      min K ((lowerMaxPair Ka Kc Ia Ja r' M).1 * Ka +
        (lowerMaxPair Ka Kc Ia Ja r' M).2 * Kc) := by
  have hr' : 0 < r' - 1 := sub_pos.2 hr
  have hz : 0 < (Ia / Ja) / (r' - 1) := div_pos (div_pos hIa hJa) hr'
  rw [lowerMaxPair_def, lowerMaxPair_def, ite_eq_right (not_le.2 hr), ite_eq_right (not_le.2 hr)]
  by_cases hslope : Ka ≤ (Ia / Ja) * Kc
  · rw [ite_eq_left hslope, ite_eq_left hslope]
    have hα : (r' - 1) / (Ia / Ja) = ((Ia / Ja) / (r' - 1))⁻¹ := by rw [inv_div]
    by_cases hz1 : 1 ≤ (Ia / Ja) / (r' - 1)
    · rw [ite_eq_left (Or.inl hz1), ite_eq_left (Or.inl hz1)]
      have hzi : ((Ia / Ja) / (r' - 1))⁻¹ ≤ 1 := inv_le_one_of_one_le₀ hz1
      have hd : 0 < Kc + ((Ia / Ja) / (r' - 1))⁻¹ * Ka := by positivity
      have hcalc : ∀ t, (intMaxPair Ka Kc Ia Ja (r' - 1) t).1 * Ka +
          (intMaxPair Ka Kc Ia Ja (r' - 1) t).2 * Kc =
          min t (Kc + ((Ia / Ja) / (r' - 1))⁻¹ * Ka) := fun t ↦ by
        have hrat := intMaxPair_ratio_eq (Ka := Ka) (Kc := Kc) hIa hJa hr' (K := t)
        have hp_eq : (intMaxPair Ka Kc Ia Ja (r' - 1) t).1 =
            ((Ia / Ja) / (r' - 1))⁻¹ * (intMaxPair Ka Kc Ia Ja (r' - 1) t).2 := by
          have h1 : (intMaxPair Ka Kc Ia Ja (r' - 1) t).1 * Ia =
              (((Ia / Ja) / (r' - 1))⁻¹ * (intMaxPair Ka Kc Ia Ja (r' - 1) t).2) * Ia := by
            rw [hrat]; field_simp [hIa.ne', hJa.ne', hr'.ne']
          exact mul_right_cancel₀ hIa.ne' h1
        have hq_eq : (intMaxPair Ka Kc Ia Ja (r' - 1) t).2 =
            min (t / (Kc + ((Ia / Ja) / (r' - 1))⁻¹ * Ka)) 1 := by
          simp only [intMaxPair_def, hα, inv_inv, min_assoc, min_eq_right hz1]
        rw [hp_eq, hq_eq]
        calc ((Ia / Ja) / (r' - 1))⁻¹ *
              min (t / (Kc + ((Ia / Ja) / (r' - 1))⁻¹ * Ka)) 1 * Ka +
              min (t / (Kc + ((Ia / Ja) / (r' - 1))⁻¹ * Ka)) 1 * Kc
            = min (t / (Kc + ((Ia / Ja) / (r' - 1))⁻¹ * Ka)) 1 *
                (Kc + ((Ia / Ja) / (r' - 1))⁻¹ * Ka) := by ring
          _ = min t (Kc + ((Ia / Ja) / (r' - 1))⁻¹ * Ka) := by
              rw [min_mul_of_nonneg _ _ hd.le, div_mul_cancel₀ _ hd.ne', one_mul]
      have hM_min : min M (Kc + ((Ia / Ja) / (r' - 1))⁻¹ * Ka) =
          Kc + ((Ia / Ja) / (r' - 1))⁻¹ * Ka := min_eq_right (by nlinarith)
      rw [hcalc K, hcalc M, hM_min]
    · push Not at hz1
      have hM : ¬ (1 ≤ (Ia / Ja) / (r' - 1) ∨ M ≤ Ka + ((Ia / Ja) / (r' - 1)) * Kc) :=
        not_or.2 ⟨not_le.2 hz1, not_le.2 (by nlinarith)⟩
      have hMval : (if 1 ≤ (Ia / Ja) / (r' - 1) ∨ M ≤ Ka + ((Ia / Ja) / (r' - 1)) * Kc then
            intMaxPair Ka Kc Ia Ja (r' - 1) M else (1, min ((M - Ka) / Kc) 1)).1 * Ka +
          (if 1 ≤ (Ia / Ja) / (r' - 1) ∨ M ≤ Ka + ((Ia / Ja) / (r' - 1)) * Kc then
            intMaxPair Ka Kc Ia Ja (r' - 1) M else (1, min ((M - Ka) / Kc) 1)).2 * Kc =
          Ka + Kc := by
        rw [ite_eq_right hM, one_mul, min_mul_of_nonneg _ _ hKc.le, div_mul_cancel₀ _ hKc.ne',
          one_mul, min_eq_right (by linarith)]
      rw [hMval]
      by_cases hsub : K ≤ Ka + ((Ia / Ja) / (r' - 1)) * Kc
      · rw [ite_eq_left (Or.inr hsub)]
        have hd : 0 < Ka + ((Ia / Ja) / (r' - 1)) * Kc := by positivity
        have hp_eq : (intMaxPair Ka Kc Ia Ja (r' - 1) K).1 =
            K / (Ka + ((Ia / Ja) / (r' - 1)) * Kc) := by
          simp only [intMaxPair_def, hα, inv_inv]
          have h1 : 1 ≤ ((Ia / Ja) / (r' - 1))⁻¹ := (one_le_inv₀ hz).2 hz1.le
          rw [min_assoc, min_eq_right h1, min_eq_left ((div_le_one hd).2 hsub)]
        have hq_eq : (intMaxPair Ka Kc Ia Ja (r' - 1) K).2 =
            ((Ia / Ja) / (r' - 1)) * (intMaxPair Ka Kc Ia Ja (r' - 1) K).1 := by
          have hrat := intMaxPair_ratio_eq (Ka := Ka) (Kc := Kc) hIa hJa hr' (K := K)
          have h1 : (intMaxPair Ka Kc Ia Ja (r' - 1) K).2 * ((r' - 1) * Ja) =
              (((Ia / Ja) / (r' - 1)) * (intMaxPair Ka Kc Ia Ja (r' - 1) K).1) *
                ((r' - 1) * Ja) := by
            have : (r' - 1) * ((intMaxPair Ka Kc Ia Ja (r' - 1) K).2 * Ja) =
                (intMaxPair Ka Kc Ia Ja (r' - 1) K).2 * ((r' - 1) * Ja) := by ring
            rw [← this, ← hrat]; field_simp [hJa.ne', hr'.ne']
          exact mul_right_cancel₀ (mul_pos hr' hJa).ne' h1
        rw [hq_eq, hp_eq, min_eq_left (by nlinarith)]
        field_simp [hd.ne']
      · push Not at hsub
        rw [ite_eq_right (not_or.2 ⟨not_le.2 hz1, not_le.2 hsub⟩), one_mul,
          min_mul_of_nonneg _ _ hKc.le, div_mul_cancel₀ _ hKc.ne', one_mul]
        rcases le_or_gt (K - Ka) Kc with hle | hgt
        · rw [min_eq_left hle, min_eq_left (by linarith)]; ring
        · rw [min_eq_right hgt.le, min_eq_right (by linarith)]
  · rw [ite_eq_right hslope, ite_eq_right hslope]
    exact upperSlopePair_budget hKa hKc hsum

/-- Evaluation identity `lowerObj Ia Ja r' (lowerMaxPair ...) = p.1 * Ia + p.2 * Ja` for
`1 < r'`. -/
theorem lowerObj_lowerMaxPair_eq_sum {Ka Kc Ia Ja r' K : ℝ} (hKa : 0 < Ka) (hKc : 0 < Kc)
    (hIa : 0 < Ia) (hJa : 0 < Ja) (hr : 1 < r') (hK : 0 ≤ K) :
    lowerObj Ia Ja r' (lowerMaxPair Ka Kc Ia Ja r' K) =
      (lowerMaxPair Ka Kc Ia Ja r' K).1 * Ia + (lowerMaxPair Ka Kc Ia Ja r' K).2 * Ja := by
  have hr' : 0 < r' - 1 := sub_pos.2 hr
  have hz : 0 < (Ia / Ja) / (r' - 1) := div_pos (div_pos hIa hJa) hr'
  rw [lowerObj_def, lowerMaxPair_def, ite_eq_right (not_le.2 hr)]
  by_cases hslope : Ka ≤ (Ia / Ja) * Kc
  · rw [ite_eq_left hslope]
    by_cases hsub : 1 ≤ (Ia / Ja) / (r' - 1) ∨ K ≤ Ka + ((Ia / Ja) / (r' - 1)) * Kc
    · rw [ite_eq_left hsub]
      have hrat := intMaxPair_ratio_eq (Ka := Ka) (Kc := Kc) hIa hJa hr' (K := K)
      exact min_eq_right (by linarith)
    · rw [ite_eq_right hsub]; push Not at hsub
      have hzq : (Ia / Ja) / (r' - 1) ≤ min ((K - Ka) / Kc) 1 :=
        le_min ((le_div_iff₀ hKc).2 (by linarith [hsub.2])) hsub.1.le
      refine min_eq_right ?_
      have : Ia ≤ (r' - 1) * (min ((K - Ka) / Kc) 1 * Ja) := by
        calc Ia = ((Ia / Ja) / (r' - 1)) * ((r' - 1) * Ja) := by
              field_simp [hJa.ne', hr'.ne']
          _ ≤ min ((K - Ka) / Kc) 1 * ((r' - 1) * Ja) :=
              mul_le_mul_of_nonneg_right hzq (mul_pos hr' hJa).le
          _ = (r' - 1) * (min ((K - Ka) / Kc) 1 * Ja) := by ring
      linarith
  · rw [ite_eq_right hslope]
    by_cases h : 1 ≤ (Ia / Ja) / (r' - 1) ∧ Kc + ((Ia / Ja) / (r' - 1))⁻¹ * Ka ≤ K
    · simp only [upperSlopePair, ite_eq_left h, one_mul]
      have heq : ((Ia / Ja) / (r' - 1))⁻¹ * Ia + Ja = r' * Ja := by
        field_simp [hIa.ne', hJa.ne', hr'.ne']; ring
      rw [heq, min_self]
    · simp only [upperSlopePair, ite_eq_right h]
      set pstar := min (max (K - Kc) 0 / Ka) 1
      set qstar := min (K / Kc) 1
      refine min_eq_right ?_
      rcases le_or_gt K Kc with hKKc | hKcK
      · have hp0 : pstar = 0 := by
          simp [pstar, max_eq_right (sub_nonpos.2 hKKc)]
        rw [hp0, zero_mul]
        have hq0 : 0 ≤ qstar := le_min (div_nonneg hK hKc.le) zero_le_one
        nlinarith [mul_nonneg hq0 hJa.le]
      · have hq1 : qstar = 1 := min_eq_right ((one_le_div hKc).2 hKcK.le)
        rw [hq1, one_mul]
        rcases le_or_gt 1 ((Ia / Ja) / (r' - 1)) with hz1 | hz1
        · have hKlt : K < Kc + ((Ia / Ja) / (r' - 1))⁻¹ * Ka :=
            lt_of_not_ge fun hk ↦ h ⟨hz1, hk⟩
          have hp_le : pstar ≤ ((Ia / Ja) / (r' - 1))⁻¹ := by
            refine min_le_of_left_le ?_
            rw [div_le_iff₀ hKa]
            exact max_le (by linarith) (mul_nonneg (inv_pos.2 hz).le hKa.le)
          have hmul : pstar * Ia ≤ (r' - 1) * Ja := by
            calc pstar * Ia ≤ ((Ia / Ja) / (r' - 1))⁻¹ * Ia :=
                  mul_le_mul_of_nonneg_right hp_le hIa.le
              _ = (r' - 1) * Ja := by field_simp [hIa.ne', hJa.ne', hr'.ne']
          linarith
        · have hp1 : pstar ≤ 1 := min_le_right _ _
          have hmul : pstar * Ia ≤ (r' - 1) * Ja := by
            calc pstar * Ia ≤ 1 * Ia := mul_le_mul_of_nonneg_right hp1 hIa.le
              _ = ((Ia / Ja) / (r' - 1)) * ((r' - 1) * Ja) := by
                  field_simp [hJa.ne', hr'.ne']
              _ ≤ 1 * ((r' - 1) * Ja) := mul_le_mul_of_nonneg_right hz1.le (mul_pos hr' hJa).le
              _ = (r' - 1) * Ja := one_mul _
          linarith

private lemma lowerMaxPair_attained_int {Ka Kc Ia Ja r' K : ℝ} (hKa : 0 < Ka) (hKc : 0 < Kc)
    (hIa : 0 < Ia) (hJa : 0 < Ja) (hr : 1 < r') (hK : 0 ≤ K)
    (hslope : Ka ≤ (Ia / Ja) * Kc)
    (hsub : 1 ≤ (Ia / Ja) / (r' - 1) ∨ K ≤ Ka + ((Ia / Ja) / (r' - 1)) * Kc) :
    ∀ p ∈ reducedBudget Ka Kc K,
      lowerObj Ia Ja r' p ≤ lowerObj Ia Ja r' (intMaxPair Ka Kc Ia Ja (r' - 1) K) := by
  set pstar := (intMaxPair Ka Kc Ia Ja (r' - 1) K).1
  set qstar := (intMaxPair Ka Kc Ia Ja (r' - 1) K).2
  set z := (Ia / Ja) / (r' - 1)
  have hr' : 0 < r' - 1 := sub_pos.2 hr
  have hz : 0 < z := div_pos (div_pos hIa hJa) hr'
  have hrat : pstar * Ia = (r' - 1) * (qstar * Ja) :=
    intMaxPair_ratio_eq (Ka := Ka) (Kc := Kc) hIa hJa hr' (K := K)
  have hobj_eq : lowerObj Ia Ja r' (pstar, qstar) = r' * (qstar * Ja) := by
    rw [lowerObj_def]; have hlin : pstar * Ia + qstar * Ja = r' * (qstar * Ja) := by linarith
    rw [hlin, min_self]
  have hobj_eq2 : lowerObj Ia Ja r' (pstar, qstar) = pstar * Ia + qstar * Ja := by
    rw [hobj_eq]; linarith
  have hprod : Ja * Ka ≤ Ia * Kc := by
    have := mul_le_mul_of_nonneg_right hslope hJa.le
    rw [div_mul_eq_mul_div, div_mul_cancel₀ _ hJa.ne'] at this
    linarith
  rintro ⟨p, q⟩ ⟨hp0, hp1, hq0, hq1, hbud⟩
  rw [lowerObj_def]
  by_cases hbranch : (r' - 1) * (q * Ja) ≤ p * Ia
  · have hqle : q ≤ qstar := by
      have hint := (intMax_attained hKa hKc hIa hJa hr' hK).2 (p, q) ⟨hp0, hp1, hq0, hq1, hbud⟩
      rw [intObj_def, intObj_def, min_eq_right hbranch, ← hrat, min_self] at hint
      have hmul : (r' - 1) * Ja * q ≤ (r' - 1) * Ja * qstar := by linarith
      exact le_of_mul_le_mul_left hmul (mul_pos hr' hJa)
    exact (min_le_left _ _).trans (hobj_eq ▸ mul_le_mul_of_nonneg_left
      (mul_le_mul_of_nonneg_right hqle hJa.le) (by linarith))
  · push Not at hbranch
    rcases eq_or_lt_of_le (intMaxPair_mem hKa hKc hIa hJa hr' hK).2.2.2.1 with hq1_eq | hq1_lt
    · exact (min_le_left _ _).trans (hobj_eq ▸ mul_le_mul_of_nonneg_left
        (mul_le_mul_of_nonneg_right (hq1.trans_eq hq1_eq.symm) hJa.le) (by linarith))
    · have hp_eq_ziq : pstar = z⁻¹ * qstar := by
        have h1 : pstar * Ia = (z⁻¹ * qstar) * Ia := by
          rw [hrat]; simp only [z]; field_simp [hIa.ne', hJa.ne', hr'.ne']
        exact mul_right_cancel₀ hIa.ne' h1
      have hqstar_eq : qstar = K / (Kc + z⁻¹ * Ka) := by
        have hα : (r' - 1) / (Ia / Ja) = z⁻¹ := by simp only [z, inv_div]
        have hqdef : qstar = min (min (K / (Kc + z⁻¹ * Ka)) z) 1 := by
          change (intMaxPair Ka Kc Ia Ja (r' - 1) K).2 = _
          simp only [intMaxPair_def, hα, inv_inv]
        change qstar < 1 at hq1_lt
        have hmin_lt : min (K / (Kc + z⁻¹ * Ka)) z < 1 := by
          by_contra hge
          push Not at hge
          rw [hqdef, min_eq_right hge] at hq1_lt
          exact lt_irrefl 1 hq1_lt
        rw [hqdef, min_eq_left hmin_lt.le]
        rcases hsub with hz1 | hKbd
        · have hle_z : K / (Kc + z⁻¹ * Ka) ≤ z := by
            by_contra hgt
            push Not at hgt
            rw [min_eq_right hgt.le] at hmin_lt
            exact (lt_of_lt_of_le hmin_lt hz1).false
          exact min_eq_left hle_z
        · have hle_z : K / (Kc + z⁻¹ * Ka) ≤ z := by
            rw [div_le_iff₀ (by positivity)]
            calc K ≤ Ka + z * Kc := hKbd
              _ = z * (Kc + z⁻¹ * Ka) := by field_simp [hz.ne']; ring
          exact min_eq_left hle_z
      have hbud_eq : pstar * Ka + qstar * Kc = K := by
        calc pstar * Ka + qstar * Kc = qstar * (Kc + z⁻¹ * Ka) := by rw [hp_eq_ziq]; ring
          _ = K := by rw [hqstar_eq, div_mul_cancel₀ _ (by positivity)]
      have hple : p ≤ pstar := by
        by_contra hpgt
        push Not at hpgt
        have hqgt : qstar < q := by
          have hmul : (r' - 1) * Ja * qstar < (r' - 1) * Ja * q := by
            linarith [mul_lt_mul_of_pos_right hpgt hIa]
          exact lt_of_mul_lt_mul_left hmul (mul_pos hr' hJa).le
        nlinarith
      have hmul : (p * Ia + q * Ja) * Kc ≤ (pstar * Ia + qstar * Ja) * Kc := by
        calc (p * Ia + q * Ja) * Kc = p * (Ia * Kc) + (q * Kc) * Ja := by ring
          _ ≤ p * (Ia * Kc) + (K - p * Ka) * Ja := by nlinarith
          _ = K * Ja + p * (Ia * Kc - Ja * Ka) := by ring
          _ ≤ K * Ja + pstar * (Ia * Kc - Ja * Ka) := by nlinarith
          _ = (pstar * Ia + qstar * Ja) * Kc := by rw [← hbud_eq]; ring
      exact (min_le_right _ _).trans (hobj_eq2 ▸ le_of_mul_le_mul_right hmul hKc)

private lemma lowerMaxPair_attained_gt {Ka Kc Ia Ja r' K : ℝ} (hKa : 0 < Ka) (hKc : 0 < Kc)
    (hIa : 0 < Ia) (hJa : 0 < Ja) (hr : 1 < r') (hK : 0 ≤ K) :
    ∀ p ∈ reducedBudget Ka Kc K,
      lowerObj Ia Ja r' p ≤ lowerObj Ia Ja r' (lowerMaxPair Ka Kc Ia Ja r' K) := by
  have hr' : 0 < r' - 1 := sub_pos.2 hr
  have hz : 0 < (Ia / Ja) / (r' - 1) := div_pos (div_pos hIa hJa) hr'
  rw [lowerMaxPair_def, ite_eq_right (not_le.2 hr)]
  by_cases hslope : Ka ≤ (Ia / Ja) * Kc
  · rw [ite_eq_left hslope]
    by_cases hsub : 1 ≤ (Ia / Ja) / (r' - 1) ∨ K ≤ Ka + ((Ia / Ja) / (r' - 1)) * Kc
    · rw [ite_eq_left hsub]; exact lowerMaxPair_attained_int hKa hKc hIa hJa hr hK hslope hsub
    · rw [ite_eq_right hsub]; push Not at hsub
      set qstar := min ((K - Ka) / Kc) 1
      have hzq : (Ia / Ja) / (r' - 1) ≤ qstar :=
        le_min ((le_div_iff₀ hKc).2 (by linarith [hsub.2])) hsub.1.le
      have hobj_eq : lowerObj Ia Ja r' (1, qstar) = Ia + qstar * Ja := by
        rw [lowerObj_def, one_mul, min_eq_right]
        have : Ia ≤ (r' - 1) * (qstar * Ja) := by
          have := mul_le_mul_of_nonneg_right hzq (mul_pos hr' hJa).le
          calc Ia = ((Ia / Ja) / (r' - 1)) * ((r' - 1) * Ja) := by
                field_simp [hJa.ne', hr'.ne']
            _ ≤ qstar * ((r' - 1) * Ja) := this
            _ = (r' - 1) * (qstar * Ja) := by ring
        linarith
      rw [hobj_eq]
      rintro ⟨p, q⟩ ⟨hp0, hp1, hq0, hq1, hbud⟩
      rw [lowerObj_def]
      by_cases hbranch : (r' - 1) * (q * Ja) ≤ p * Ia
      · have hqz : q ≤ (Ia / Ja) / (r' - 1) := by
          have : (r' - 1) * Ja * q ≤ (r' - 1) * Ja * ((Ia / Ja) / (r' - 1)) := by
            calc (r' - 1) * Ja * q ≤ p * Ia := by linarith
              _ ≤ 1 * Ia := mul_le_mul_of_nonneg_right hp1 hIa.le
              _ = (r' - 1) * Ja * ((Ia / Ja) / (r' - 1)) := by field_simp [hJa.ne', hr'.ne']
          exact le_of_mul_le_mul_left this (mul_pos hr' hJa)
        exact (min_le_left _ _).trans (by
          calc r' * (q * Ja) ≤ r' * (((Ia / Ja) / (r' - 1)) * Ja) :=
                mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hqz hJa.le) (by linarith)
            _ = Ia + ((Ia / Ja) / (r' - 1)) * Ja := by field_simp [hJa.ne', hr'.ne']; ring
            _ ≤ Ia + qstar * Ja := add_le_add le_rfl (mul_le_mul_of_nonneg_right hzq hJa.le))
      · rcases le_or_gt 1 ((K - Ka) / Kc) with hK1 | hK1
        · have hq1_eq : qstar = 1 := min_eq_right hK1
          rw [hq1_eq, one_mul]
          exact (min_le_right _ _).trans
            (add_le_add (mul_le_of_le_one_left hIa.le hp1) (mul_le_of_le_one_left hJa.le hq1))
        · have hqs : qstar = (K - Ka) / Kc := min_eq_left hK1.le
          have hprod : Ja * Ka ≤ Ia * Kc := by
            have := mul_le_mul_of_nonneg_right hslope hJa.le
            rw [div_mul_eq_mul_div, div_mul_cancel₀ _ hJa.ne'] at this
            linarith
          have hmul : (p * Ia + q * Ja) * Kc ≤ (Ia + qstar * Ja) * Kc := by
            calc (p * Ia + q * Ja) * Kc = p * (Ia * Kc) + (q * Kc) * Ja := by ring
              _ ≤ p * (Ia * Kc) + (K - p * Ka) * Ja := by nlinarith
              _ = K * Ja + p * (Ia * Kc - Ja * Ka) := by ring
              _ ≤ K * Ja + 1 * (Ia * Kc - Ja * Ka) := by nlinarith
              _ = (Ia + qstar * Ja) * Kc := by rw [hqs]; field_simp [hKc.ne']; ring
          exact (min_le_right _ _).trans (le_of_mul_le_mul_right hmul hKc)
  · rw [ite_eq_right hslope]
    by_cases h : 1 ≤ (Ia / Ja) / (r' - 1) ∧ Kc + ((Ia / Ja) / (r' - 1))⁻¹ * Ka ≤ K
    · simp only [upperSlopePair, ite_eq_left h]
      have hobj_eq : lowerObj Ia Ja r' (((Ia / Ja) / (r' - 1))⁻¹, 1) = r' * Ja := by
        rw [lowerObj_def, one_mul]
        have heq : (((Ia / Ja) / (r' - 1))⁻¹) * Ia + Ja = r' * Ja := by
          field_simp [hIa.ne', hJa.ne', hr'.ne']; ring
        rw [heq, min_self]
      rw [hobj_eq]
      rintro ⟨p, q⟩ ⟨_, _, _, hq1, _⟩
      exact (min_le_left _ _).trans (mul_le_mul_of_nonneg_left
        (mul_le_of_le_one_left hJa.le hq1) (by linarith))
    · simp only [upperSlopePair, ite_eq_right h]
      have hlin := (linMax_attained hKa hKc hIa hJa hK).2
      have hpair : linMaxPair Ka Kc Ia Ja K =
          (min (max (K - Kc) 0 / Ka) 1, min (K / Kc) 1) := by
        simp [linMaxPair_def, hslope]
      rw [hpair] at hlin
      have hlow_sum : lowerObj Ia Ja r' (min (max (K - Kc) 0 / Ka) 1, min (K / Kc) 1) =
          min (max (K - Kc) 0 / Ka) 1 * Ia + min (K / Kc) 1 * Ja := by
        have heq := lowerObj_lowerMaxPair_eq_sum hKa hKc hIa hJa hr hK
        rwa [lowerMaxPair_eq_of_gt_slope_gt_lin hr (lt_of_not_ge hslope) h] at heq
      rw [hlow_sum]
      intro p hp
      exact (min_le_right _ _).trans (hlin p hp)

/-- Unconditional global max-min attainment for `lowerObj` on `reducedBudget Ka Kc K` for any
`r' > 0`. -/
theorem lowerMaxPair_attained {Ka Kc Ia Ja r' K : ℝ} (hKa : 0 < Ka) (hKc : 0 < Kc)
    (hIa : 0 < Ia) (hJa : 0 < Ja) (hr : 0 < r') (hK : 0 ≤ K) :
    lowerMaxPair Ka Kc Ia Ja r' K ∈ reducedBudget Ka Kc K ∧
      ∀ p ∈ reducedBudget Ka Kc K,
        lowerObj Ia Ja r' p ≤ lowerObj Ia Ja r' (lowerMaxPair Ka Kc Ia Ja r' K) := by
  refine ⟨lowerMaxPair_mem_reducedBudget hKa hKc hIa hJa hK, ?_⟩
  by_cases hr1 : r' ≤ 1
  · rw [lowerMaxPair_def, ite_eq_left hr1]
    have hnull := (nullMax_attained hKa.le hKc hJa.le hK).2
    have hobj_eq : lowerObj Ia Ja r' (0, min (K / Kc) 1) = r' * (min (K / Kc) 1 * Ja) := by
      rw [lowerObj_def, zero_mul, zero_add]
      exact min_eq_left (mul_le_of_le_one_left
        (mul_nonneg (le_min (div_nonneg hK hKc.le) zero_le_one) hJa.le) hr1)
    rw [hobj_eq]
    intro p hp
    exact (min_le_left _ _).trans (mul_le_mul_of_nonneg_left (hnull p hp) hr.le)
  · exact lowerMaxPair_attained_gt hKa hKc hIa hJa (lt_of_not_ge hr1) hK

/-- Paper's formulas `(35)`–`(36)` attain
`lowerObj` when `1 < r'` and `Ka ≤ (Ia / Ja) * Kc ∨ (1 ≤ z ∧ Kc + z⁻¹ * Ka ≤ K)`. -/
theorem lowerMax_attained_paper {Ka Kc Ia Ja r' K : ℝ} (hKa : 0 < Ka) (hKc : 0 < Kc)
    (hIa : 0 < Ia) (hJa : 0 < Ja) (hr : 1 < r') (hK : 0 ≤ K)
    (hcond : Ka ≤ (Ia / Ja) * Kc ∨
      (1 ≤ (Ia / Ja) / (r' - 1) ∧ Kc + ((Ia / Ja) / (r' - 1))⁻¹ * Ka ≤ K)) :
    let z := (Ia / Ja) / (r' - 1)
    let pstar := if 1 ≤ z ∨ K ≤ Ka + z * Kc then intMaxPair Ka Kc Ia Ja (r' - 1) K
      else (1, min ((K - Ka) / Kc) 1)
    pstar ∈ reducedBudget Ka Kc K ∧
      ∀ p ∈ reducedBudget Ka Kc K, lowerObj Ia Ja r' p ≤ lowerObj Ia Ja r' pstar := by
  set z := (Ia / Ja) / (r' - 1)
  have hmax := lowerMaxPair_attained hKa hKc hIa hJa (zero_lt_one.trans hr) hK
  by_cases hslope : Ka ≤ (Ia / Ja) * Kc
  · have hpair : lowerMaxPair Ka Kc Ia Ja r' K =
        if 1 ≤ z ∨ K ≤ Ka + z * Kc then intMaxPair Ka Kc Ia Ja (r' - 1) K
        else (1, min ((K - Ka) / Kc) 1) := by
      rw [lowerMaxPair_def, ite_eq_right (not_le.2 hr), ite_eq_left hslope]
    dsimp only; rwa [← hpair]
  · obtain ⟨hz1, hKbd⟩ := hcond.resolve_left hslope
    have hpair := lowerMaxPair_eq_of_gt_slope_gt_bdry hr (lt_of_not_ge hslope) hz1 hKbd
    have hα : (r' - 1) / (Ia / Ja) = z⁻¹ := by simp only [z, inv_div]
    have hint : intMaxPair Ka Kc Ia Ja (r' - 1) K = (z⁻¹, 1) := by
      ext <;> simp only [intMaxPair_def, hα, inv_inv]
      · have hd : 0 < Ka + z * Kc := by positivity
        have h1 : z⁻¹ ≤ K / (Ka + z * Kc) := by
          rw [le_div_iff₀ hd]
          calc z⁻¹ * (Ka + z * Kc) = Kc + z⁻¹ * Ka := by
                field_simp [(zero_lt_one.trans_le hz1).ne']; ring
            _ ≤ K := hKbd
        rw [min_eq_right h1, min_eq_left (inv_le_one_of_one_le₀ hz1)]
      · have hd : 0 < Kc + z⁻¹ * Ka := by positivity
        rw [min_eq_right (le_min ((one_le_div hd).2 hKbd) hz1)]
    have hfull : (if 1 ≤ z ∨ K ≤ Ka + z * Kc then intMaxPair Ka Kc Ia Ja (r' - 1) K
        else (1, min ((K - Ka) / Kc) 1)) = lowerMaxPair Ka Kc Ia Ja r' K := by
      rw [ite_eq_left (Or.inl hz1), hint, hpair]
    simpa [hfull] using hmax

/-- Feasibility of `upperMaxPair` in `reducedBudget Ka Kc K`. -/
theorem upperMaxPair_mem_reducedBudget {Ka Kc Ia Ja r' K : ℝ} (hKa : 0 < Ka) (hKc : 0 < Kc)
    (hIa : 0 < Ia) (hJa : 0 < Ja) (hK : 0 ≤ K) :
    upperMaxPair Ka Kc Ia Ja r' K ∈ reducedBudget Ka Kc K := by
  rw [upperMaxPair_def]
  exact reducedBudget_swap.2 (lowerMaxPair_mem_reducedBudget hKc hKa hJa hIa hK)

/-- Unconditional global max-min attainment for `upperObj` on `reducedBudget Ka Kc K` for any
`r' > 0`. -/
theorem upperMaxPair_attained {Ka Kc Ia Ja r' K : ℝ} (hKa : 0 < Ka) (hKc : 0 < Kc)
    (hIa : 0 < Ia) (hJa : 0 < Ja) (hr : 0 < r') (hK : 0 ≤ K) :
    upperMaxPair Ka Kc Ia Ja r' K ∈ reducedBudget Ka Kc K ∧
      ∀ p ∈ reducedBudget Ka Kc K,
        upperObj Ia Ja r' p ≤ upperObj Ia Ja r' (upperMaxPair Ka Kc Ia Ja r' K) := by
  have hlow := lowerMaxPair_attained hKc hKa hJa hIa (one_div_pos.2 hr) hK
  refine ⟨reducedBudget_swap.2 hlow.1, fun p hp ↦ ?_⟩
  rw [upperObj_eq_mul_lowerObj hr p, upperObj_eq_mul_lowerObj hr (upperMaxPair Ka Kc Ia Ja r' K)]
  refine mul_le_mul_of_nonneg_left ?_ hr.le
  rw [upperMaxPair_def, Prod.swap_swap]
  exact hlow.2 p.swap (reducedBudget_swap.1 hp)

/-- Attainment of `upperObj` for `1 ≤ r'` by `(min (K / Ka) 1, 0)` (`(37)` `\label{LB_11}`). -/
theorem upperMax_attained_of_one_le {Ka Kc Ia Ja r' K : ℝ} (hKa : 0 < Ka) (hKc : 0 ≤ Kc)
    (hIa : 0 ≤ Ia) (hr : 1 ≤ r') (hK : 0 ≤ K) :
    (min (K / Ka) 1, 0) ∈ reducedBudget Ka Kc K ∧
      ∀ p ∈ reducedBudget Ka Kc K,
        upperObj Ia Ja r' p ≤ upperObj Ia Ja r' (min (K / Ka) 1, 0) := by
  have hanom := anomMax_attained hKa hKc hIa hK
  refine ⟨hanom.1, fun p hp ↦ ?_⟩
  have hval : upperObj Ia Ja r' (min (K / Ka) 1, 0) = min (K / Ka) 1 * Ia := by
    rw [upperObj_def, zero_mul, add_zero, min_eq_left]
    exact le_mul_of_one_le_left (mul_nonneg (le_min (div_nonneg hK hKa.le) zero_le_one) hIa) hr
  rw [hval, upperObj_def]
  exact (min_le_left _ _).trans (hanom.2 p hp)

/-- Paper's formulas `(38)`–`(39)` attain
`upperObj` when `0 < r' < 1` and `(Ia / Ja) * Kc ≤ Ka ∨ (1 ≤ w ∧ Ka + w⁻¹ * Kc ≤ K)`. -/
theorem upperMax_attained_paper {Ka Kc Ia Ja r' K : ℝ} (hKa : 0 < Ka) (hKc : 0 < Kc)
    (hIa : 0 < Ia) (hJa : 0 < Ja) (hr0 : 0 < r') (hr1 : r' < 1) (hK : 0 ≤ K)
    (hcond : (Ia / Ja) * Kc ≤ Ka ∨
      (1 ≤ (Ja / Ia) / (1 / r' - 1) ∧ Ka + ((Ja / Ia) / (1 / r' - 1))⁻¹ * Kc ≤ K)) :
    let w := (Ja / Ia) / (1 / r' - 1)
    let pstar := if 1 ≤ w ∨ K ≤ Kc + w * Ka then (intMaxPair Kc Ka Ja Ia (1 / r' - 1) K).swap
      else (min ((K - Kc) / Ka) 1, 1)
    pstar ∈ reducedBudget Ka Kc K ∧
      ∀ p ∈ reducedBudget Ka Kc K, upperObj Ia Ja r' p ≤ upperObj Ia Ja r' pstar := by
  have hcond' : Kc ≤ (Ja / Ia) * Ka ∨
      (1 ≤ (Ja / Ia) / (1 / r' - 1) ∧ Ka + ((Ja / Ia) / (1 / r' - 1))⁻¹ * Kc ≤ K) := by
    rcases hcond with h | h
    · left
      have h2 : Kc * Ia ≤ Ka * Ja := by
        have := mul_le_mul_of_nonneg_right h hJa.le
        field_simp [hJa.ne'] at this
        linarith
      rw [div_mul_eq_mul_div, le_div_iff₀ hIa]
      linarith
    · exact Or.inr h
  have hlow := lowerMax_attained_paper hKc hKa hJa hIa (one_lt_one_div hr0 hr1) hK hcond'
  have hswap : (if 1 ≤ (Ja / Ia) / (1 / r' - 1) ∨ K ≤ Kc + (Ja / Ia) / (1 / r' - 1) * Ka then
      (intMaxPair Kc Ka Ja Ia (1 / r' - 1) K).swap
    else (min ((K - Kc) / Ka) 1, 1)).swap =
      if 1 ≤ (Ja / Ia) / (1 / r' - 1) ∨ K ≤ Kc + (Ja / Ia) / (1 / r' - 1) * Ka then
        intMaxPair Kc Ka Ja Ia (1 / r' - 1) K
      else (1, min ((K - Kc) / Ka) 1) := by
    by_cases hif : 1 ≤ (Ja / Ia) / (1 / r' - 1) ∨ K ≤ Kc + (Ja / Ia) / (1 / r' - 1) * Ka
    · rw [ite_eq_left hif, ite_eq_left hif, Prod.swap_swap]
    · rw [ite_eq_right hif, ite_eq_right hif, Prod.swap_prod_mk]
  refine ⟨reducedBudget_swap.2 ?_, fun p hp ↦ ?_⟩
  · dsimp only at hlow; rw [hswap]; exact hlow.1
  · dsimp only at hlow ⊢
    rw [upperObj_eq_mul_lowerObj hr0 p, upperObj_eq_mul_lowerObj hr0 _, hswap]
    exact mul_le_mul_of_nonneg_left (hlow.2 p.swap (reducedBudget_swap.1 hp)) hr0.le

/-- Strict positivity of the first coordinate of `upperMaxPair` for `0 < r' < 1` and `0 < K`. -/
theorem upperMaxPair_pos_fst {Ka Kc Ia Ja r' K : ℝ} (hKa : 0 < Ka) (hKc : 0 < Kc)
    (hIa : 0 < Ia) (hJa : 0 < Ja) (hr0 : 0 < r') (hr1 : r' < 1) (hK : 0 < K) :
    0 < (upperMaxPair Ka Kc Ia Ja r' K).1 := by
  rw [upperMaxPair_def, Prod.fst_swap]
  exact lowerMaxPair_pos_snd hKc hKa hJa hIa (one_lt_one_div hr0 hr1) hK

/-- Monotonicity of both coordinates of `upperMaxPair` in `K` for `0 < r' < 1`. -/
theorem upperMaxPair_mono {Ka Kc Ia Ja r' K₁ K₂ : ℝ} (hKa : 0 < Ka) (hKc : 0 < Kc)
    (hIa : 0 < Ia) (hJa : 0 < Ja) (hr0 : 0 < r') (hr1 : r' < 1) (hK : K₁ ≤ K₂) :
    (upperMaxPair Ka Kc Ia Ja r' K₁).1 ≤ (upperMaxPair Ka Kc Ia Ja r' K₂).1 ∧
      (upperMaxPair Ka Kc Ia Ja r' K₁).2 ≤ (upperMaxPair Ka Kc Ia Ja r' K₂).2 := by
  rw [upperMaxPair_def, upperMaxPair_def, Prod.fst_swap, Prod.fst_swap,
    Prod.snd_swap, Prod.snd_swap]
  have hm := lowerMaxPair_mono hKc hKa hJa hIa (one_lt_one_div hr0 hr1) hK
  exact ⟨hm.2, hm.1⟩

/-- At full budget `M` with `Ka + Kc ≤ M`, at least one coordinate of `upperMaxPair` equals `1`. -/
theorem upperMaxPair_at_M {Ka Kc Ia Ja r' M : ℝ} (hKa : 0 < Ka) (hKc : 0 < Kc)
    (hIa : 0 < Ia) (hJa : 0 < Ja) (hr0 : 0 < r') (hr1 : r' < 1) (hsum : Ka + Kc ≤ M) :
    (upperMaxPair Ka Kc Ia Ja r' M).1 = 1 ∨ (upperMaxPair Ka Kc Ia Ja r' M).2 = 1 := by
  rw [upperMaxPair_def, Prod.fst_swap, Prod.snd_swap]
  exact (lowerMaxPair_at_M hKc hKa hJa hIa (one_lt_one_div hr0 hr1) (by linarith)).symm

/-- Budget identity for `upperMaxPair`: `p.1 * Ka + p.2 * Kc = min K (pM.1 * Ka + pM.2 * Kc)`. -/
theorem upperMaxPair_budget {Ka Kc Ia Ja r' K M : ℝ} (hKa : 0 < Ka) (hKc : 0 < Kc)
    (hIa : 0 < Ia) (hJa : 0 < Ja) (hr0 : 0 < r') (hr1 : r' < 1) (hsum : Ka + Kc ≤ M) :
    (upperMaxPair Ka Kc Ia Ja r' K).1 * Ka + (upperMaxPair Ka Kc Ia Ja r' K).2 * Kc =
      min K ((upperMaxPair Ka Kc Ia Ja r' M).1 * Ka +
        (upperMaxPair Ka Kc Ia Ja r' M).2 * Kc) := by
  rw [upperMaxPair_def, upperMaxPair_def, Prod.fst_swap, Prod.snd_swap,
    Prod.fst_swap, Prod.snd_swap, add_comm ((lowerMaxPair Kc Ka Ja Ia (1 / r') K).2 * Ka),
    add_comm ((lowerMaxPair Kc Ka Ja Ia (1 / r') M).2 * Ka)]
  exact lowerMaxPair_budget hKc hKa hJa hIa (one_lt_one_div hr0 hr1) (by linarith)

end MaxMinObjectives

section ContinuityInRatio

/-- Optimal max-min value for the interior problem (`ℓ < |A| < u`) as a function of `r'`. -/
noncomputable def intOptVal (Ka Kc Ia Ja r' K : ℝ) : ℝ :=
  intObj Ia Ja r' (intMaxPair Ka Kc Ia Ja r' K)

theorem intOptVal_def (Ka Kc Ia Ja r' K : ℝ) :
    intOptVal Ka Kc Ia Ja r' K = intObj Ia Ja r' (intMaxPair Ka Kc Ia Ja r' K) := rfl

/-- Optimal max-min value for the lower-boundary problem (`|A| = ℓ > 0`) as a function of `r'`. -/
noncomputable def lowerOptVal (Ka Kc Ia Ja r' K : ℝ) : ℝ :=
  lowerObj Ia Ja r' (lowerMaxPair Ka Kc Ia Ja r' K)

theorem lowerOptVal_def (Ka Kc Ia Ja r' K : ℝ) :
    lowerOptVal Ka Kc Ia Ja r' K = lowerObj Ia Ja r' (lowerMaxPair Ka Kc Ia Ja r' K) := rfl

/-- Optimal max-min value for the upper-boundary problem (`|A| = u < M`) as a function of `r'`. -/
noncomputable def upperOptVal (Ka Kc Ia Ja r' K : ℝ) : ℝ :=
  upperObj Ia Ja r' (upperMaxPair Ka Kc Ia Ja r' K)

theorem upperOptVal_def (Ka Kc Ia Ja r' K : ℝ) :
    upperOptVal Ka Kc Ia Ja r' K = upperObj Ia Ja r' (upperMaxPair Ka Kc Ia Ja r' K) := rfl

private lemma abs_min_sub_min_le_right {a b c : ℝ} : |min a b - min a c| ≤ |b - c| := by
  have h1 : min a b ≤ min a c + |b - c| := by
    rcases le_total a c with hac | hca
    · rw [min_eq_left hac]; exact (min_le_left _ _).trans (le_add_of_nonneg_right (abs_nonneg _))
    · rw [min_eq_right hca]; exact (min_le_right _ _).trans (by linarith [le_abs_self (b - c)])
  have h2 : min a c ≤ min a b + |b - c| := by
    rcases le_total a b with hab | hba
    · rw [min_eq_left hab]; exact (min_le_left _ _).trans (le_add_of_nonneg_right (abs_nonneg _))
    · rw [min_eq_right hba]; exact (min_le_right _ _).trans (by linarith [neg_le_abs (b - c)])
  rw [abs_le]; constructor <;> linarith

private lemma abs_min_sub_min_le_left {a b c : ℝ} : |min a c - min b c| ≤ |a - b| := by
  rw [min_comm a c, min_comm b c]; exact abs_min_sub_min_le_right

private lemma abs_lip_of_attained {S : Set (ℝ × ℝ)} {obj : ℝ → (ℝ × ℝ) → ℝ}
    {opt : ℝ → ℝ × ℝ} {C r₁ r₂ : ℝ}
    (h1mem : opt r₁ ∈ S) (h2mem : opt r₂ ∈ S)
    (h1max : ∀ p ∈ S, obj r₁ p ≤ obj r₁ (opt r₁))
    (h2max : ∀ p ∈ S, obj r₂ p ≤ obj r₂ (opt r₂))
    (hdiff : ∀ p ∈ S, |obj r₁ p - obj r₂ p| ≤ C * |r₁ - r₂|) :
    |obj r₁ (opt r₁) - obj r₂ (opt r₂)| ≤ C * |r₁ - r₂| := by
  have d1 := (abs_le.1 (hdiff (opt r₁) h1mem)).2
  have d2 := (abs_le.1 (hdiff (opt r₂) h2mem)).1
  have m1 := h1max (opt r₂) h2mem
  have m2 := h2max (opt r₁) h1mem
  rw [abs_le]
  constructor <;> linarith

/-- Lipschitz continuity of `intOptVal` with respect to `r' > 0` (constant `J_A^*`). -/
theorem abs_intOptVal_sub_le {Ka Kc Ia Ja r₁ r₂ K : ℝ} (hKa : 0 < Ka) (hKc : 0 < Kc)
    (hIa : 0 < Ia) (hJa : 0 < Ja) (hr₁ : 0 < r₁) (hr₂ : 0 < r₂) (hK : 0 ≤ K) :
    |intOptVal Ka Kc Ia Ja r₁ K - intOptVal Ka Kc Ia Ja r₂ K| ≤ Ja * |r₁ - r₂| := by
  have hm₁ := intMax_attained hKa hKc hIa hJa hr₁ hK
  have hm₂ := intMax_attained hKa hKc hIa hJa hr₂ hK
  refine abs_lip_of_attained (obj := fun x p ↦ intObj Ia Ja x p)
    (opt := fun x ↦ intMaxPair Ka Kc Ia Ja x K) hm₁.1 hm₂.1 hm₁.2 hm₂.2 fun p hp ↦ ?_
  rw [intObj_def, intObj_def]
  calc |min (p.1 * Ia) (r₁ * (p.2 * Ja)) - min (p.1 * Ia) (r₂ * (p.2 * Ja))|
        ≤ |r₁ * (p.2 * Ja) - r₂ * (p.2 * Ja)| := abs_min_sub_min_le_right
      _ = (p.2 * Ja) * |r₁ - r₂| := by
          rw [← sub_mul, abs_mul, abs_of_nonneg (mul_nonneg hp.2.2.1 hJa.le), mul_comm]
      _ ≤ Ja * |r₁ - r₂| := by
          refine mul_le_mul_of_nonneg_right ?_ (abs_nonneg _)
          exact mul_le_of_le_one_left hJa.le hp.2.2.2.1

/-- Lipschitz continuity of `lowerOptVal` with respect to `r' > 0` (constant `J_A^*`). -/
theorem abs_lowerOptVal_sub_le {Ka Kc Ia Ja r₁ r₂ K : ℝ} (hKa : 0 < Ka) (hKc : 0 < Kc)
    (hIa : 0 < Ia) (hJa : 0 < Ja) (hr₁ : 0 < r₁) (hr₂ : 0 < r₂) (hK : 0 ≤ K) :
    |lowerOptVal Ka Kc Ia Ja r₁ K - lowerOptVal Ka Kc Ia Ja r₂ K| ≤ Ja * |r₁ - r₂| := by
  have hm₁ := lowerMaxPair_attained hKa hKc hIa hJa hr₁ hK
  have hm₂ := lowerMaxPair_attained hKa hKc hIa hJa hr₂ hK
  refine abs_lip_of_attained (obj := fun x p ↦ lowerObj Ia Ja x p)
    (opt := fun x ↦ lowerMaxPair Ka Kc Ia Ja x K) hm₁.1 hm₂.1 hm₁.2 hm₂.2 fun p hp ↦ ?_
  rw [lowerObj_def, lowerObj_def]
  calc |min (r₁ * (p.2 * Ja)) (p.1 * Ia + p.2 * Ja) -
          min (r₂ * (p.2 * Ja)) (p.1 * Ia + p.2 * Ja)|
        ≤ |r₁ * (p.2 * Ja) - r₂ * (p.2 * Ja)| := abs_min_sub_min_le_left
      _ = (p.2 * Ja) * |r₁ - r₂| := by
          rw [← sub_mul, abs_mul, abs_of_nonneg (mul_nonneg hp.2.2.1 hJa.le), mul_comm]
      _ ≤ Ja * |r₁ - r₂| := by
          refine mul_le_mul_of_nonneg_right ?_ (abs_nonneg _)
          exact mul_le_of_le_one_left hJa.le hp.2.2.2.1

/-- Lipschitz continuity of `upperOptVal` with respect to `r' > 0` (constant `I_A^* + J_A^*`). -/
theorem abs_upperOptVal_sub_le {Ka Kc Ia Ja r₁ r₂ K : ℝ} (hKa : 0 < Ka) (hKc : 0 < Kc)
    (hIa : 0 < Ia) (hJa : 0 < Ja) (hr₁ : 0 < r₁) (hr₂ : 0 < r₂) (hK : 0 ≤ K) :
    |upperOptVal Ka Kc Ia Ja r₁ K - upperOptVal Ka Kc Ia Ja r₂ K| ≤ (Ia + Ja) * |r₁ - r₂| := by
  have hm₁ := upperMaxPair_attained hKa hKc hIa hJa hr₁ hK
  have hm₂ := upperMaxPair_attained hKa hKc hIa hJa hr₂ hK
  refine abs_lip_of_attained (obj := fun x p ↦ upperObj Ia Ja x p)
    (opt := fun x ↦ upperMaxPair Ka Kc Ia Ja x K) hm₁.1 hm₂.1 hm₁.2 hm₂.2 fun p hp ↦ ?_
  rw [upperObj_def, upperObj_def]
  have hnonneg : 0 ≤ p.1 * Ia + p.2 * Ja :=
    add_nonneg (mul_nonneg hp.1 hIa.le) (mul_nonneg hp.2.2.1 hJa.le)
  have hle : p.1 * Ia + p.2 * Ja ≤ Ia + Ja :=
    add_le_add (mul_le_of_le_one_left hIa.le hp.2.1) (mul_le_of_le_one_left hJa.le hp.2.2.2.1)
  calc |min (p.1 * Ia) (r₁ * (p.1 * Ia + p.2 * Ja)) -
          min (p.1 * Ia) (r₂ * (p.1 * Ia + p.2 * Ja))|
        ≤ |r₁ * (p.1 * Ia + p.2 * Ja) - r₂ * (p.1 * Ia + p.2 * Ja)| := abs_min_sub_min_le_right
      _ = (p.1 * Ia + p.2 * Ja) * |r₁ - r₂| := by
          rw [← sub_mul, abs_mul, abs_of_nonneg hnonneg, mul_comm]
      _ ≤ (Ia + Ja) * |r₁ - r₂| := mul_le_mul_of_nonneg_right hle (abs_nonneg _)

private lemma tendsto_of_lip_pos {α : Type*} {f : Filter α} {g : α → ℝ} {val : ℝ → ℝ}
    {r C : ℝ} (hr : 0 < r) (hC : 0 ≤ C) (hg : Filter.Tendsto g f (nhds r))
    (hlip : ∀ r', 0 < r' → |val r' - val r| ≤ C * |r' - r|) :
    Filter.Tendsto (fun x ↦ val (g x)) f (nhds (val r)) := by
  rw [Metric.tendsto_nhds] at hg ⊢
  intro ε hε
  set δ := min r (ε / (C + 1))
  have hδ : 0 < δ := lt_min hr (div_pos hε (by linarith))
  filter_upwards [hg δ hδ] with x hx
  rw [Real.dist_eq] at hx ⊢
  have hgx : 0 < g x := by
    have : |g x - r| < r := hx.trans_le (min_le_left _ _)
    linarith [(abs_lt.1 this).1]
  calc |val (g x) - val r| ≤ C * |g x - r| := hlip (g x) hgx
    _ ≤ (C + 1) * |g x - r| := mul_le_mul_of_nonneg_right (by linarith) (abs_nonneg _)
    _ < (C + 1) * (ε / (C + 1)) :=
        mul_lt_mul_of_pos_left (hx.trans_le (min_le_right _ _)) (by linarith)
    _ = ε := mul_div_cancel₀ _ (by linarith)

/-- Limit of `intOptVal` as `g t → r > 0`. -/
theorem tendsto_intOptVal {α : Type*} {f : Filter α} {g : α → ℝ}
    {Ka Kc Ia Ja r K : ℝ} (hKa : 0 < Ka) (hKc : 0 < Kc) (hIa : 0 < Ia) (hJa : 0 < Ja)
    (hr : 0 < r) (hK : 0 ≤ K) (hg : Filter.Tendsto g f (nhds r)) :
    Filter.Tendsto (fun x ↦ intOptVal Ka Kc Ia Ja (g x) K) f
      (nhds (intOptVal Ka Kc Ia Ja r K)) :=
  tendsto_of_lip_pos hr hJa.le hg fun r' hr' ↦
    abs_intOptVal_sub_le hKa hKc hIa hJa (r₁ := r') (r₂ := r) hr' hr hK

/-- Limit of `lowerOptVal` as `g t → r > 0`. -/
theorem tendsto_lowerOptVal {α : Type*} {f : Filter α} {g : α → ℝ}
    {Ka Kc Ia Ja r K : ℝ} (hKa : 0 < Ka) (hKc : 0 < Kc) (hIa : 0 < Ia) (hJa : 0 < Ja)
    (hr : 0 < r) (hK : 0 ≤ K) (hg : Filter.Tendsto g f (nhds r)) :
    Filter.Tendsto (fun x ↦ lowerOptVal Ka Kc Ia Ja (g x) K) f
      (nhds (lowerOptVal Ka Kc Ia Ja r K)) :=
  tendsto_of_lip_pos hr hJa.le hg fun r' hr' ↦
    abs_lowerOptVal_sub_le hKa hKc hIa hJa (r₁ := r') (r₂ := r) hr' hr hK

/-- Limit of `upperOptVal` as `g t → r > 0`. -/
theorem tendsto_upperOptVal {α : Type*} {f : Filter α} {g : α → ℝ}
    {Ka Kc Ia Ja r K : ℝ} (hKa : 0 < Ka) (hKc : 0 < Kc) (hIa : 0 < Ia) (hJa : 0 < Ja)
    (hr : 0 < r) (hK : 0 ≤ K) (hg : Filter.Tendsto g f (nhds r)) :
    Filter.Tendsto (fun x ↦ upperOptVal Ka Kc Ia Ja (g x) K) f
      (nhds (upperOptVal Ka Kc Ia Ja r K)) :=
  tendsto_of_lip_pos hr (add_pos hIa hJa).le hg fun r' hr' ↦
    abs_upperOptVal_sub_le hKa hKc hIa hJa (r₁ := r') (r₂ := r) hr' hr hK

end ContinuityInRatio

end Papers.arxiv_2111_09989
