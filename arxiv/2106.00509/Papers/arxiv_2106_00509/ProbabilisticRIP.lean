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

public import Papers.arxiv_2106_00509.DeterministicRIP
public import Papers.arxiv_2106_00509.GramConcentration

import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.MeasureTheory.Constructions.BorelSpace.Basic
import Mathlib.MeasureTheory.Measure.Prod

/-!
# High-Probability RIP for Sparse Gaussian Matrices

This module formalizes Borel measurability of Restricted Isometry Property (RIP) events and the
high-probability RIP guarantees for sparse Gaussian matrices (Theorem 5, ``) from
Section 3.2 of Peng Sun, Liantao Wu, and Zhi Wang (*Towards Efficient Compressive Data Collection
in the Internet of Things*, `arXiv:2106.00509v1`), including specializations to both the
unstructured placement construction (`sparsePlacementMatrix`) and the structured Toeplitz-like
placement construction (`toeplitzSparseMatrix`) from Section 3.1:

1. **Measurability and Fubini slice transfer**:
   - `measurableSet_preimage_isScaledRestrictedIsometry`,
     `measurableSet_preimage_isRestrictedIsometry`,
     `measurableSet_preimage_isPsiRestrictedIsometry`, `continuous_sparseGaussianMatrix`, and
     `prob_prod_isRestrictedIsometry_gt`.
2. **High-probability RIP for sparse Gaussian matrices (Theorem 5, ``)**:
   - `prob_sparseGaussianMatrix_isRestrictedIsometry`,
     `prob_sparseGaussianMatrix_isRestrictedIsometry_zero_order`, and
     `exists_constants_prob_sparseGaussianMatrix_isRestrictedIsometry`: for $n > 2$, $K \ge 1$,
     $\delta_K \in (0, 1)$, and column-regular supports $|S(j)| = m_0 = km \ge 1$ with active-entry
     variance $v = 1 / m_0$, whenever $m > c_2 \ln n$ where $c_1 = \frac{k \delta_K^2}{84 K^2}$ and
     $c_2 = \frac{252 K^2}{k \delta_K^2}$,
     $$\Pr\!\left(\mathrm{IsRestrictedIsometry}(\mathbf{\Phi}_{S, G}, K, \delta_K)\right)
       > 1 - \exp(-c_1 m).$$
   - `prob_sparseGaussianMatrix_isScaledRestrictedIsometry_of_var_inv_rows`: under literal entry
     variance $v = 1/m$, $\mathbf{\Phi}_{S, G}$ satisfies $k$-scaled RIP and
     $k^{-1/2} \mathbf{\Phi}_{S, G}$ satisfies unscaled RIP with probability exceeding
     $1 - \exp(-c_1 m)$.
   - `prob_prod_sparseGaussianMatrix_isRestrictedIsometry`: random-support Fubini extension over
     any probability distribution on column-regular support patterns.
   - `prob_sparsePlacementMatrix_isRestrictedIsometry` and
     `prob_toeplitzSparseMatrix_isRestrictedIsometry`: direct RIP guarantees for the Section 3.1
     unstructured and Toeplitz-like sparse matrix constructions.

## Main declarations

- `measurableSet_preimage_isScaledRestrictedIsometry`,
  `measurableSet_preimage_isRestrictedIsometry`,
  `measurableSet_preimage_isPsiRestrictedIsometry`, `continuous_sparseGaussianMatrix`,
  `prob_prod_isRestrictedIsometry_gt`.
- `prob_sparseGaussianMatrix_isRestrictedIsometry`,
  `prob_sparseGaussianMatrix_isRestrictedIsometry_zero_order`,
  `exists_constants_prob_sparseGaussianMatrix_isRestrictedIsometry`,
  `prob_sparseGaussianMatrix_isScaledRestrictedIsometry_of_var_inv_rows`,
  `prob_prod_sparseGaussianMatrix_isRestrictedIsometry`.
- `prob_sparsePlacementMatrix_isRestrictedIsometry`,
  `prob_toeplitzSparseMatrix_isRestrictedIsometry`.

## Source correspondence

- `globecom21.tex` (`arXiv:2106.00509v1`, Sections 3.1 & 3.2):
  - `` (Theorem 5): `prob_sparseGaussianMatrix_isRestrictedIsometry`,
    `exists_constants_prob_sparseGaussianMatrix_isRestrictedIsometry`,
    `prob_sparseGaussianMatrix_isScaledRestrictedIsometry_of_var_inv_rows`,
    `prob_prod_sparseGaussianMatrix_isRestrictedIsometry`.
  - Section 3.1 unstructured & Toeplitz-like constructions (Eqs. 7–8) combined with Theorem 5:
    `prob_sparsePlacementMatrix_isRestrictedIsometry`,
    `prob_toeplitzSparseMatrix_isRestrictedIsometry`.

## Formalization Notes

- In `arXiv:2106.00509v1`, Theorem 5 (``) states active-entry variance $1/m$ without
  rescaling by $k^{-1/2} = \sqrt{m/m_0}$ and states constants $c_1, c_2$ depending only on
  $(\delta_K, K)$ without recording the column sparsity fraction $k = m_0 / m$. Both the
  active-variance $v = 1/m_0$ form and the $k$-scaled / $k^{-1/2}$-rescaled forms under $v = 1/m$
  are proved here, and formal counterexamples to both unadjusted claims are established in
  `Papers/arxiv_2106_00509/Errata.lean` and documented in `README.md#formalization-notes`.
-/

public section

namespace Papers.arxiv_2106_00509

open MeasureTheory ProbabilityTheory Set
open scoped BigOperators ENNReal Matrix NNReal
open PaperLib

/-! ### 1. Measurability of RIP events and product-measure slice transfer -/

section MeasurabilityAndProductTransfer

private lemma isClosed_setOf_isScaledRestrictedIsometry (m n K : ℕ) {C δ : ℝ}
    (hC : 0 < C) (hδ : 0 ≤ δ) :
    IsClosed {Φ : Matrix (Fin m) (Fin n) ℝ | Φ.IsScaledRestrictedIsometry C K δ} := by
  have heq : {Φ : Matrix (Fin m) (Fin n) ℝ | Φ.IsScaledRestrictedIsometry C K δ} =
      ⋂ v : {v : Fin n → ℝ // Matrix.IsSparseVec K v},
        {Φ : Matrix (Fin m) (Fin n) ℝ |
          C * (1 - δ) * Matrix.vecL2NormSq v.1 ≤ Matrix.vecL2NormSq (Φ *ᵥ v.1) ∧
            Matrix.vecL2NormSq (Φ *ᵥ v.1) ≤ C * (1 + δ) * Matrix.vecL2NormSq v.1} := by
    ext Φ
    simp [Matrix.isScaledRestrictedIsometry_iff, hC, hδ]
  rw [heq]
  refine isClosed_iInter fun v ↦ ?_
  have hcont : Continuous fun Φ : Matrix (Fin m) (Fin n) ℝ ↦ Matrix.vecL2NormSq (Φ *ᵥ v.1) := by
    simp_rw [Matrix.vecL2NormSq_def, Matrix.mulVec, dotProduct]
    fun_prop
  exact (isClosed_le continuous_const hcont).inter (isClosed_le hcont continuous_const)

/-- For any continuous matrix-valued map `f : (Fin m → Fin n → ℝ) → Matrix (Fin m') (Fin n') ℝ`,
the preimage of `{Φ | Φ.IsScaledRestrictedIsometry C K δ}` is Borel measurable. -/
theorem measurableSet_preimage_isScaledRestrictedIsometry {m n m' n' : ℕ}
    {f : (Fin m → Fin n → ℝ) → Matrix (Fin m') (Fin n') ℝ} (hf : Continuous f)
    (C : ℝ) (K : ℕ) (δ : ℝ) :
    MeasurableSet {G : Fin m → Fin n → ℝ | (f G).IsScaledRestrictedIsometry C K δ} := by
  by_cases h : 0 < C ∧ 0 ≤ δ
  · exact ((isClosed_setOf_isScaledRestrictedIsometry m' n' K h.1 h.2).preimage hf).measurableSet
  · have hemp : {G : Fin m → Fin n → ℝ | (f G).IsScaledRestrictedIsometry C K δ} = ∅ := by
      ext G
      simp only [Matrix.isScaledRestrictedIsometry_iff, Set.mem_ofPred_eq, Set.mem_empty_iff_false,
        iff_false, not_and]
      intro hC hδ _
      exact h ⟨hC, hδ⟩
    rw [hemp]
    exact MeasurableSet.empty

/-- For any continuous matrix-valued map `f : (Fin m → Fin n → ℝ) → Matrix (Fin m') (Fin n') ℝ`,
the preimage of `{Φ | Φ.IsRestrictedIsometry K δ}` is Borel measurable. -/
theorem measurableSet_preimage_isRestrictedIsometry {m n m' n' : ℕ}
    {f : (Fin m → Fin n → ℝ) → Matrix (Fin m') (Fin n') ℝ} (hf : Continuous f)
    (K : ℕ) (δ : ℝ) :
    MeasurableSet {G : Fin m → Fin n → ℝ | (f G).IsRestrictedIsometry K δ} := by
  simp_rw [Matrix.isRestrictedIsometry_def]
  exact measurableSet_preimage_isScaledRestrictedIsometry hf 1 K δ

/-- For any continuous matrix-valued map `f : (Fin m → Fin n → ℝ) → Matrix (Fin m') (Fin n') ℝ` and
orthogonal transform `Ψ ∈ O(n')`, the preimage of `{Φ | IsPsiRestrictedIsometry Φ Ψ K δ}` is Borel
measurable. -/
theorem measurableSet_preimage_isPsiRestrictedIsometry {m n m' n' : ℕ}
    {f : (Fin m → Fin n → ℝ) → Matrix (Fin m') (Fin n') ℝ} (hf : Continuous f)
    {Ψ : Matrix (Fin n') (Fin n') ℝ} (hΨ : Ψ ∈ Matrix.orthogonalGroup (Fin n') ℝ)
    (K : ℕ) (δ : ℝ) :
    MeasurableSet {G : Fin m → Fin n → ℝ | IsPsiRestrictedIsometry (f G) Ψ K δ} := by
  have heq : {G : Fin m → Fin n → ℝ | IsPsiRestrictedIsometry (f G) Ψ K δ} =
      {G : Fin m → Fin n → ℝ | (f G * Ψ).IsRestrictedIsometry K δ} := by
    ext G
    simp only [Set.mem_ofPred_eq]
    exact isPsiRestrictedIsometry_iff_mul (f G) hΨ K δ
  rw [heq]
  exact measurableSet_preimage_isRestrictedIsometry (hf.matrix_mul continuous_const) K δ

/-- Continuity of `sparseGaussianMatrix S` on `Fin m → Fin n → ℝ`. -/
theorem continuous_sparseGaussianMatrix {m n : ℕ} (S : Fin n → Finset (Fin m)) :
    Continuous (sparseGaussianMatrix S : (Fin m → Fin n → ℝ) → Matrix (Fin m) (Fin n) ℝ) := by
  refine continuous_matrix fun i j ↦ ?_
  simp only [sparseGaussianMatrix_apply]
  split_ifs
  · exact (continuous_apply j).comp (continuous_apply i)
  · exact continuous_const

/-- Fubini lower bound for `IsRestrictedIsometry` over a finite discrete probability space `μ`
crossed with a finite measure `P` when every fiber exceeds `b`. -/
theorem prob_prod_isRestrictedIsometry_gt
    {α : Type*} [Finite α] [MeasurableSpace α] [MeasurableSingletonClass α]
    (μ : Measure α) [IsProbabilityMeasure μ]
    {m n m' : ℕ} (P : Measure (Fin m → Fin n → ℝ)) [IsFiniteMeasure P]
    (Φ : α → (Fin m → Fin n → ℝ) → Matrix (Fin m') (Fin n) ℝ)
    (hcont : ∀ a : α, Continuous (Φ a)) (K : ℕ) (δ : ℝ) {b : ℝ}
    (hslice : ∀ a : α, b < P.real {G | (Φ a G).IsRestrictedIsometry K δ}) :
    (μ.prod P).real {p : α × (Fin m → Fin n → ℝ) | (Φ p.1 p.2).IsRestrictedIsometry K δ} >
      b := by
  let _ := Fintype.ofFinite α
  let E : Set (α × (Fin m → Fin n → ℝ)) := {p | (Φ p.1 p.2).IsRestrictedIsometry K δ}
  have hE_eq : E = ⋃ a : α, ({a} : Set α) ×ˢ {G | (Φ a G).IsRestrictedIsometry K δ} := by
    ext ⟨a, G⟩
    simp [E]
  have hE_meas : MeasurableSet E := by
    rw [hE_eq]
    refine MeasurableSet.iUnion fun a ↦ (measurableSet_singleton a).prod ?_
    exact measurableSet_preimage_isRestrictedIsometry (hcont a) K δ
  have hprod_eq : (μ.prod P).real E =
      ∑ a : α, (μ {a}).toReal * P.real {G | (Φ a G).IsRestrictedIsometry K δ} := by
    rw [measureReal_def, Measure.prod_apply hE_meas]
    have hlin : (∫⁻ a : α, P (Prod.mk a ⁻¹' E) ∂μ) =
        ∑ a : α, μ {a} * P (Prod.mk a ⁻¹' E) := by
      rw [lintegral_fintype]
      exact Finset.sum_congr rfl fun a _ ↦ mul_comm _ _
    rw [hlin, ENNReal.toReal_sum (fun a _ ↦ ENNReal.mul_ne_top (measure_ne_top _ _)
      (measure_ne_top P _))]
    refine Finset.sum_congr rfl fun a _ ↦ ?_
    rw [ENNReal.toReal_mul, measureReal_def]
    rfl
  have hsum_weights : (∑ a : α, (μ {a}).toReal) = 1 := by
    rw [← ENNReal.toReal_sum (fun a _ ↦ measure_ne_top _ _), sum_measure_singleton]
    simp
  have hex_pos : ∃ a₀ : α, 0 < (μ {a₀}).toReal := by
    by_contra hnot
    push Not at hnot
    have hzero : (∑ a : α, (μ {a}).toReal) ≤ 0 := Finset.sum_nonpos fun a _ ↦ hnot a
    linarith
  obtain ⟨a₀, ha₀_pos⟩ := hex_pos
  have hterm_lt : (μ {a₀}).toReal * b <
      (μ {a₀}).toReal * P.real {G | (Φ a₀ G).IsRestrictedIsometry K δ} :=
    mul_lt_mul_of_pos_left (hslice a₀) ha₀_pos
  have hterm_le : ∀ a : α, a ≠ a₀ →
      (μ {a}).toReal * b ≤ (μ {a}).toReal * P.real {G | (Φ a G).IsRestrictedIsometry K δ} :=
    fun a _ ↦ mul_le_mul_of_nonneg_left (hslice a).le ENNReal.toReal_nonneg
  have hstrict : (∑ a : α, (μ {a}).toReal * b) <
      ∑ a : α, (μ {a}).toReal * P.real {G | (Φ a G).IsRestrictedIsometry K δ} :=
    Finset.sum_lt_sum (fun a _ ↦ by
      by_cases ha : a = a₀
      · subst ha; exact hterm_lt.le
      · exact hterm_le a ha) ⟨a₀, Finset.mem_univ a₀, hterm_lt⟩
  have hleft : (∑ a : α, (μ {a}).toReal * b) = b := by
    rw [← Finset.sum_mul, hsum_weights, one_mul]
  change (μ.prod P).real E > b
  linarith

end MeasurabilityAndProductTransfer

/-! ### 2. High-probability RIP for sparse Gaussian matrices -/

section SparseGaussianRIP

private lemma measureReal_gt_of_compl_lt {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {A : Set Ω} (hA : MeasurableSet A) {b : ℝ}
    (hcompl : P.real Aᶜ < b) :
    1 - b < P.real A := by
  have hsum : P.real A + P.real Aᶜ = 1 := by
    rw [measureReal_add_measureReal_compl hA, probReal_univ]
  linarith

private lemma two_mul_add_one_lt_cube {n : ℕ} (hn : 2 < n) :
    (2 : ℝ) * (n : ℝ) * ((n : ℝ) + 1) < (n : ℝ) ^ 3 := by
  have hn3 : 3 ≤ n := hn
  have hn2 : 9 ≤ n * n := Nat.mul_le_mul hn3 hn3
  have hnat : 2 * n * (n + 1) < n ^ 3 := by
    rw [show n ^ 3 = n * (n * n) by ring]
    nlinarith
  exact_mod_cast hnat

private lemma union_bound_rip_core {m n K m₀ : ℕ} (S : Fin n → Finset (Fin m))
    (hn : 2 < n) (hK : 0 < K) (hm₀ : 1 ≤ m₀) {δK c₁ : ℝ} (hδ0 : 0 < δK) (hδ1 : δK < 1)
    (hSj : ∀ j : Fin n, (S j).card = m₀) {v : ℝ≥0} (hv : (v : ℝ) = 1 / (m₀ : ℝ))
    (hc₁_rate : c₁ ≤ (m₀ : ℝ) * δK ^ 2 / (84 * (K : ℝ) ^ 2 * (m : ℝ)))
    (hm_log : 3 * Real.log n < c₁ * (m : ℝ)) :
    (gaussianMatrixMeasure m n v).real
        {G | (sparseGaussianMatrix S G).IsRestrictedIsometry K δK} >
      1 - Real.exp (-(c₁ * (m : ℝ))) := by
  set P := gaussianMatrixMeasure m n v
  set A : Set (Fin m → Fin n → ℝ) := {G | (sparseGaussianMatrix S G).IsRestrictedIsometry K δK}
  have hA_meas : MeasurableSet A :=
    measurableSet_preimage_isRestrictedIsometry (continuous_sparseGaussianMatrix S) K δK
  set δd : ℝ := 2 / 3 * δK
  set δo : ℝ := 1 / 3 * δK
  have hδd_pos : 0 < δd := by positivity
  have hδd_le : δd ≤ 1 := by dsimp [δd]; linarith
  have hδo_pos : 0 < δo := by positivity
  have hsum : δd + δo = δK := by ring
  let D : Fin n → Set (Fin m → Fin n → ℝ) :=
    fun j ↦ {G | δd ≤ |((sparseGaussianMatrix S G)ᵀ * sparseGaussianMatrix S G) j j - 1|}
  let O : Fin n × Fin n → Set (Fin m → Fin n → ℝ) :=
    fun p ↦ {G | p.1 ≠ p.2 ∧
      δo / (K : ℝ) ≤ |((sparseGaussianMatrix S G)ᵀ * sparseGaussianMatrix S G) p.1 p.2|}
  have hsub : Aᶜ ⊆ (⋃ j : Fin n, D j) ∪ (⋃ p : Fin n × Fin n, O p) := by
    intro G hG
    simp only [A, Set.mem_compl_iff, Set.mem_ofPred_eq] at hG
    by_contra hnot
    simp only [Set.mem_union, Set.mem_iUnion, not_or, not_exists] at hnot
    apply hG
    refine isRestrictedIsometry_of_gram_diag_offDiag_lt (sparseGaussianMatrix S G) hK
      hδd_pos hδo_pos hsum hδ1 (fun j ↦ ?_) (fun i j hij ↦ ?_)
    · have hj := hnot.1 j
      simp only [D, Set.mem_ofPred_eq, not_le] at hj
      exact hj
    · have hij' := hnot.2 (i, j)
      simp only [O, Set.mem_ofPred_eq, not_and, not_le] at hij'
      exact hij' hij
  set r : ℝ := (m₀ : ℝ) * δK ^ 2 / (42 * (K : ℝ) ^ 2)
  have hK1 : (1 : ℝ) ≤ (K : ℝ) := by exact_mod_cast hK
  have hK_pos : (0 : ℝ) < (K : ℝ) := by positivity
  have hm₀_pos : (0 : ℝ) < (m₀ : ℝ) := Nat.cast_pos.mpr hm₀
  have hD_le : ∀ j : Fin n, P.real (D j) ≤ 2 * Real.exp (-r) := fun j ↦ by
    have hdiag := measureReal_sparseGaussian_gram_diag_sub_one_ge_le S hm₀ hv j (hSj j)
      hδd_pos.le hδd_le
    refine hdiag.trans (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) zero_le_two)
    have h42 : (36 : ℝ) ≤ 42 * (K : ℝ) ^ 2 := by nlinarith
    have hexp_le : r ≤ (m₀ : ℝ) * δd ^ 2 / 16 := by
      rw [show (m₀ : ℝ) * δd ^ 2 / 16 = (m₀ : ℝ) * δK ^ 2 / 36 by dsimp [δd]; ring]
      exact div_le_div_of_nonneg_left (by positivity) (by positivity) h42
    linarith
  have hO_le : ∀ p : Fin n × Fin n, P.real (O p) ≤ 2 * Real.exp (-r) := fun ⟨i, j⟩ ↦ by
    by_cases hij : i = j
    · subst hij
      have hemp : O (i, i) = ∅ := by
        ext G
        simp [O]
      rw [hemp, measureReal_empty]
      positivity
    · have hset : O (i, j) =
          {G | δo / (K : ℝ) ≤ |((sparseGaussianMatrix S G)ᵀ * sparseGaussianMatrix S G) i j|} := by
        ext G
        simp [O, hij]
      rw [hset]
      have ht0 : 0 ≤ δo / (K : ℝ) := by positivity
      have hoff := measureReal_sparseGaussian_gram_offDiag_ge_le S hm₀ hv hij (hSj i).le ht0
      refine hoff.trans (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) zero_le_two)
      have ht_le : δo / (K : ℝ) ≤ 1 / 3 := by
        rw [div_le_iff₀ hK_pos]
        dsimp [δo]
        nlinarith
      have hden1 : 0 < 4 + 2 * (δo / (K : ℝ)) := by positivity
      have hden2 : 4 + 2 * (δo / (K : ℝ)) ≤ 14 / 3 := by linarith
      have hexp_le : r ≤ (m₀ : ℝ) * (δo / (K : ℝ)) ^ 2 / (4 + 2 * (δo / (K : ℝ))) := by
        rw [show (m₀ : ℝ) * (δo / (K : ℝ)) ^ 2 / (4 + 2 * (δo / (K : ℝ))) =
            ((m₀ : ℝ) * δK ^ 2) / (9 * (K : ℝ) ^ 2 * (4 + 2 * (δo / (K : ℝ)))) by
          dsimp [δo]; field_simp [hK_pos.ne']; ring]
        rw [show r = ((m₀ : ℝ) * δK ^ 2) / (42 * (K : ℝ) ^ 2) from rfl]
        refine div_le_div_of_nonneg_left (by positivity) (by positivity) ?_
        have h9K : 0 ≤ 9 * (K : ℝ) ^ 2 := by positivity
        nlinarith
      linarith
  have hcompl_lt : P.real Aᶜ < Real.exp (-(c₁ * (m : ℝ))) := by
    have hunion_D : P.real (⋃ j : Fin n, D j) ≤ (n : ℝ) * (2 * Real.exp (-r)) := by
      refine (measureReal_iUnion_fintype_le D).trans ?_
      calc ∑ j : Fin n, P.real (D j)
        _ ≤ ∑ _j : Fin n, 2 * Real.exp (-r) := Finset.sum_le_sum fun j _ ↦ hD_le j
        _ = (n : ℝ) * (2 * Real.exp (-r)) := by simp [Finset.sum_const, nsmul_eq_mul]
    have hunion_O : P.real (⋃ p : Fin n × Fin n, O p) ≤
        ((n : ℝ) ^ 2) * (2 * Real.exp (-r)) := by
      refine (measureReal_iUnion_fintype_le O).trans ?_
      calc ∑ p : Fin n × Fin n, P.real (O p)
        _ ≤ ∑ _p : Fin n × Fin n, 2 * Real.exp (-r) := Finset.sum_le_sum fun p _ ↦ hO_le p
        _ = ((n : ℝ) ^ 2) * (2 * Real.exp (-r)) := by
            simp [Finset.sum_const, nsmul_eq_mul, sq]
    have hpoly : P.real Aᶜ ≤ 2 * (n : ℝ) * ((n : ℝ) + 1) * Real.exp (-r) := by
      calc P.real Aᶜ
        _ ≤ P.real ((⋃ j : Fin n, D j) ∪ (⋃ p : Fin n × Fin n, O p)) := measureReal_mono hsub
        _ ≤ P.real (⋃ j : Fin n, D j) + P.real (⋃ p : Fin n × Fin n, O p) :=
            measureReal_union_le _ _
        _ ≤ (n : ℝ) * (2 * Real.exp (-r)) + ((n : ℝ) ^ 2) * (2 * Real.exp (-r)) :=
            add_le_add hunion_D hunion_O
        _ = 2 * (n : ℝ) * ((n : ℝ) + 1) * Real.exp (-r) := by ring
    have hlt_cube : 2 * (n : ℝ) * ((n : ℝ) + 1) * Real.exp (-r) <
        (n : ℝ) ^ 3 * Real.exp (-r) :=
      mul_lt_mul_of_pos_right (two_mul_add_one_lt_cube hn) (Real.exp_pos (-r))
    have hn_pos : (0 : ℝ) < (n : ℝ) := by positivity
    have hcube_exp : (n : ℝ) ^ 3 = Real.exp (3 * Real.log n) := by
      calc (n : ℝ) ^ 3
        _ = (Real.exp (Real.log n)) ^ 3 := by rw [Real.exp_log hn_pos]
        _ = Real.exp (3 * Real.log n) := by rw [← Real.exp_nat_mul]; simp
    have hm_pos : (0 : ℝ) < (m : ℝ) := by
      have hm₀m : m₀ ≤ m := by
        have hsubS : S ⟨0, by omega⟩ ⊆ Finset.univ := Finset.subset_univ _
        simpa [hSj ⟨0, by omega⟩] using Finset.card_le_card hsubS
      exact Nat.cast_pos.mpr (lt_of_lt_of_le hm₀ hm₀m)
    have h2c1 : 2 * (c₁ * (m : ℝ)) ≤ r := by
      calc 2 * (c₁ * (m : ℝ))
        _ ≤ 2 * (((m₀ : ℝ) * δK ^ 2 / (84 * (K : ℝ) ^ 2 * (m : ℝ))) * (m : ℝ)) := by gcongr
        _ = r := by dsimp [r]; field_simp [hm_pos.ne']; ring
    have hexp_le : (n : ℝ) ^ 3 * Real.exp (-r) ≤ Real.exp (-(c₁ * (m : ℝ))) := by
      rw [hcube_exp, ← Real.exp_add]
      exact Real.exp_le_exp.mpr (by linarith)
    exact (hpoly.trans_lt hlt_cube).trans_le hexp_le
  exact measureReal_gt_of_compl_lt hA_meas hcompl_lt

/-- High-probability RIP for column-regular sparse Gaussian matrices: for $n > 2$, $K \ge 1$,
$1 \le m_0 \le m$, $\delta_K \in (0, 1)$, and column supports
$S : \mathrm{Fin}\,n \to \mathrm{Finset}(\mathrm{Fin}\,m)$ with $|S(j)| = m_0 = km$ and
active-entry variance $v = 1 / m_0$, whenever $m > c_2 \ln n$ where
$c_1 = \frac{k \delta_K^2}{84 K^2}$ and $c_2 = \frac{252 K^2}{k \delta_K^2}$,
$$\Pr\!\left(\mathrm{IsRestrictedIsometry}(\mathbf{\Phi}_{S, G}, K, \delta_K)\right)
  > 1 - \exp(-c_1 m).$$ -/
theorem prob_sparseGaussianMatrix_isRestrictedIsometry {m n K m₀ : ℕ}
    (S : Fin n → Finset (Fin m)) (hn : 2 < n) (hK : 0 < K) (hm₀ : 1 ≤ m₀) (hm₀m : m₀ ≤ m)
    {δK : ℝ} (hδ0 : 0 < δK) (hδ1 : δK < 1) (hSj : ∀ j : Fin n, (S j).card = m₀)
    {v : ℝ≥0} (hv : (v : ℝ) = 1 / (m₀ : ℝ))
    (hm : (m : ℝ) > (252 * (K : ℝ) ^ 2 / (((m₀ : ℝ) / (m : ℝ)) * δK ^ 2)) * Real.log n) :
    (gaussianMatrixMeasure m n v).real
        {G | (sparseGaussianMatrix S G).IsRestrictedIsometry K δK} >
      1 - Real.exp (-((((m₀ : ℝ) / (m : ℝ)) * δK ^ 2 / (84 * (K : ℝ) ^ 2)) * (m : ℝ))) := by
  have hm_pos : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr (lt_of_lt_of_le hm₀ hm₀m)
  have hm₀_pos : (0 : ℝ) < (m₀ : ℝ) := Nat.cast_pos.mpr hm₀
  have hK_pos : (0 : ℝ) < (K : ℝ) := Nat.cast_pos.mpr hK
  set k : ℝ := (m₀ : ℝ) / (m : ℝ)
  have hk_pos : 0 < k := by positivity
  set c₁ : ℝ := k * δK ^ 2 / (84 * (K : ℝ) ^ 2)
  set c₂ : ℝ := 252 * (K : ℝ) ^ 2 / (k * δK ^ 2)
  have hc₁_pos : 0 < c₁ := by positivity
  have hc₁c₂ : c₁ * c₂ = 3 := by
    dsimp [c₁, c₂]
    field_simp [hk_pos.ne', hδ0.ne', hK_pos.ne']
    norm_num
  have hm_log : 3 * Real.log n < c₁ * (m : ℝ) := by
    calc 3 * Real.log n
      _ = c₁ * (c₂ * Real.log n) := by rw [← mul_assoc, hc₁c₂]
      _ < c₁ * (m : ℝ) := mul_lt_mul_of_pos_left hm hc₁_pos
  have hc₁_rate : c₁ ≤ (m₀ : ℝ) * δK ^ 2 / (84 * (K : ℝ) ^ 2 * (m : ℝ)) := by
    dsimp [c₁, k]
    rw [show ((m₀ : ℝ) / (m : ℝ)) * δK ^ 2 / (84 * (K : ℝ) ^ 2) =
        (m₀ : ℝ) * δK ^ 2 / (84 * (K : ℝ) ^ 2 * (m : ℝ)) by ring]
  exact union_bound_rip_core S hn hK hm₀ hδ0 hδ1 hSj hv hc₁_rate hm_log

/-- Boundary case `K = 0`: for any `δK ≥ 0`, every sparse Gaussian matrix satisfies
`IsRestrictedIsometry 0 δK` identically, so its probability equals `1 > 1 - exp (-c₁ * m) > 0`
for every `c₁ > 0` and `m ≥ 1`. -/
theorem prob_sparseGaussianMatrix_isRestrictedIsometry_zero_order {m n : ℕ}
    (S : Fin n → Finset (Fin m)) (v : ℝ≥0) {δK c₁ : ℝ} (hδ0 : 0 ≤ δK) (hc₁ : 0 < c₁)
    (hm : 1 ≤ m) :
    0 < 1 - Real.exp (-(c₁ * (m : ℝ))) ∧
      (gaussianMatrixMeasure m n v).real
          {G | (sparseGaussianMatrix S G).IsRestrictedIsometry 0 δK} >
        1 - Real.exp (-(c₁ * (m : ℝ))) := by
  have huniv : {G : Fin m → Fin n → ℝ | (sparseGaussianMatrix S G).IsRestrictedIsometry 0 δK} =
      Set.univ := by
    ext G
    simp only [Set.mem_ofPred_eq, Set.mem_univ, iff_true]
    exact isRestrictedIsometry_zero_of_nonneg (sparseGaussianMatrix S G) hδ0
  rw [huniv, probReal_univ]
  have hm_pos : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr hm
  have hneg : -(c₁ * (m : ℝ)) < 0 := neg_neg_of_pos (mul_pos hc₁ hm_pos)
  have hexp_lt : Real.exp (-(c₁ * (m : ℝ))) < 1 := Real.exp_lt_one_iff.mpr hneg
  have hexp_pos : 0 < Real.exp (-(c₁ * (m : ℝ))) := Real.exp_pos _
  exact ⟨by linarith, by linarith⟩

/-- Existential-constants form of high-probability RIP for sparse Gaussian matrices: for every
column sparsity fraction $k \in (0, 1]$, sparsity order $K \ge 1$, and distortion
$\delta_K \in (0, 1)$, there exist constants $c_1 > 0$ and $c_2 > 0$ depending only on
$(k, K, \delta_K)$ (independent of $m$ and $n$) such that whenever $n > 2$, $m_0 = km \ge 1$,
$|S(j)| = m_0$, active-entry variance $v = 1 / m_0$, and $m > c_2 \ln n$, $\mathbf{\Phi}_{S, G}$
satisfies RIP($K, \delta_K$) with probability exceeding $1 - \exp(-c_1 m)$. -/
theorem exists_constants_prob_sparseGaussianMatrix_isRestrictedIsometry
    {k : ℝ} (hk0 : 0 < k) (hk1 : k ≤ 1) {K : ℕ} (hK : 0 < K)
    {δK : ℝ} (hδ0 : 0 < δK) (hδ1 : δK < 1) :
    ∃ c₁ > 0, ∃ c₂ > 0,
      ∀ {m n m₀ : ℕ} (S : Fin n → Finset (Fin m)) {v : ℝ≥0},
        2 < n → 1 ≤ m₀ → (m₀ : ℝ) = k * (m : ℝ) →
        (∀ j : Fin n, (S j).card = m₀) → (v : ℝ) = 1 / (m₀ : ℝ) →
        (m : ℝ) > c₂ * Real.log n →
        (gaussianMatrixMeasure m n v).real
            {G | (sparseGaussianMatrix S G).IsRestrictedIsometry K δK} >
          1 - Real.exp (-(c₁ * (m : ℝ))) := by
  have hK_pos : (0 : ℝ) < (K : ℝ) := Nat.cast_pos.mpr hK
  refine ⟨k * δK ^ 2 / (84 * (K : ℝ) ^ 2), by positivity,
    252 * (K : ℝ) ^ 2 / (k * δK ^ 2), by positivity, ?_⟩
  intro m n m₀ S v hn hm₀ hm₀k hSj hv hm
  have hm₀_pos : (0 : ℝ) < (m₀ : ℝ) := Nat.cast_pos.mpr hm₀
  have hm_pos : (0 : ℝ) < (m : ℝ) := by nlinarith
  have hk_eq : (m₀ : ℝ) / (m : ℝ) = k := (div_eq_iff hm_pos.ne').mpr hm₀k
  have hm₀m : m₀ ≤ m := by
    have hle : (m₀ : ℝ) ≤ (m : ℝ) := by nlinarith
    exact_mod_cast hle
  have hmain := prob_sparseGaussianMatrix_isRestrictedIsometry S hn hK hm₀ hm₀m hδ0 hδ1 hSj hv
    (by rwa [hk_eq])
  rwa [hk_eq] at hmain

/-- Scaled and rescaled RIP under entry variance $v = 1 / m$: when the nonzero entries of
$\mathbf{\Phi}_{S, G} \in \mathbb{R}^{m \times n}$ ($n > 2$) have variance $v = 1 / m$ and each
column has $m_0 = km \ge 1$ active entries, for $m > c_2 \ln n$, with probability exceeding
$1 - \exp(-c_1 m)$:
1. $\mathbf{\Phi}_{S, G}$ satisfies $k$-scaled RIP (`IsScaledRestrictedIsometry k K δK`), and
2. the normalized matrix $k^{-1/2} \mathbf{\Phi}_{S, G}$ satisfies unscaled RIP($K, \delta_K$). -/
theorem prob_sparseGaussianMatrix_isScaledRestrictedIsometry_of_var_inv_rows {m n K m₀ : ℕ}
    (S : Fin n → Finset (Fin m)) (hn : 2 < n) (hK : 0 < K) (hm₀ : 1 ≤ m₀) (hm₀m : m₀ ≤ m)
    {δK : ℝ} (hδ0 : 0 < δK) (hδ1 : δK < 1) (hSj : ∀ j : Fin n, (S j).card = m₀)
    {v : ℝ≥0} (hv : (v : ℝ) = 1 / (m : ℝ))
    (hm : (m : ℝ) > (252 * (K : ℝ) ^ 2 / (((m₀ : ℝ) / (m : ℝ)) * δK ^ 2)) * Real.log n) :
    let k : ℝ := (m₀ : ℝ) / (m : ℝ)
    let c₁ : ℝ := k * δK ^ 2 / (84 * (K : ℝ) ^ 2)
    (gaussianMatrixMeasure m n v).real
        {G | (sparseGaussianMatrix S G).IsScaledRestrictedIsometry k K δK} >
      1 - Real.exp (-(c₁ * (m : ℝ))) ∧
    (gaussianMatrixMeasure m n v).real
        {G | ((Real.sqrt k)⁻¹ • sparseGaussianMatrix S G).IsRestrictedIsometry K δK} >
      1 - Real.exp (-(c₁ * (m : ℝ))) := by
  dsimp only
  have hm_pos : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr (lt_of_lt_of_le hm₀ hm₀m)
  have hm₀_pos : (0 : ℝ) < (m₀ : ℝ) := Nat.cast_pos.mpr hm₀
  set k : ℝ := (m₀ : ℝ) / (m : ℝ)
  have hk_pos : 0 < k := by positivity
  set c₁ : ℝ := k * δK ^ 2 / (84 * (K : ℝ) ^ 2)
  let v₀ : ℝ≥0 := ⟨1 / (m₀ : ℝ), by positivity⟩
  have hv₀ : (v₀ : ℝ) = 1 / (m₀ : ℝ) := rfl
  have hbase := prob_sparseGaussianMatrix_isRestrictedIsometry S hn hK hm₀ hm₀m hδ0 hδ1 hSj hv₀ hm
  let T : (Fin m → Fin n → ℝ) → (Fin m → Fin n → ℝ) :=
    fun G i j ↦ Real.sqrt k * G i j
  have hT_meas : Measurable T := by
    rw [measurable_pi_iff]
    intro i
    rw [measurable_pi_iff]
    intro j
    exact measurable_const.mul ((measurable_pi_apply j).comp (measurable_pi_apply i))
  have hmap : (gaussianMatrixMeasure m n v₀).map T = gaussianMatrixMeasure m n v := by
    rw [gaussianMatrixMeasure_map_const_mul]
    congr 1
    apply NNReal.coe_injective
    push_cast
    rw [Real.sq_sqrt hk_pos.le, hv₀, hv]
    dsimp [k]
    field_simp [hm_pos.ne', hm₀_pos.ne']
  have hS_smul : ∀ G : Fin m → Fin n → ℝ,
      sparseGaussianMatrix S (T G) = Real.sqrt k • sparseGaussianMatrix S G := by
    intro G
    ext i j
    simp only [T, sparseGaussianMatrix_apply, Matrix.smul_apply, smul_eq_mul]
    split_ifs <;> ring
  have hsub1 : {G | (sparseGaussianMatrix S G).IsRestrictedIsometry K δK} ⊆
      T ⁻¹' {G | (sparseGaussianMatrix S G).IsScaledRestrictedIsometry k K δK} := by
    intro G hG
    simp only [Set.mem_ofPred_eq] at hG
    simp only [Set.mem_preimage, Set.mem_ofPred_eq]
    have hsm := hG.isScaledRestrictedIsometry_smul (Real.sqrt_ne_zero'.mpr hk_pos)
    rw [hS_smul G]
    rwa [Real.sq_sqrt hk_pos.le] at hsm
  have hscaled_meas :
      MeasurableSet {G : Fin m → Fin n → ℝ |
        (sparseGaussianMatrix S G).IsScaledRestrictedIsometry k K δK} :=
    measurableSet_preimage_isScaledRestrictedIsometry (continuous_sparseGaussianMatrix S) k K δK
  have hprob1 : (gaussianMatrixMeasure m n v).real
      {G | (sparseGaussianMatrix S G).IsScaledRestrictedIsometry k K δK} >
      1 - Real.exp (-(c₁ * (m : ℝ))) := by
    rw [← hmap, map_measureReal_apply hT_meas hscaled_meas]
    exact hbase.trans_le (measureReal_mono hsub1)
  have hsub2 : {G |
      (sparseGaussianMatrix S G).IsScaledRestrictedIsometry k K δK} ⊆
      {G |
        ((Real.sqrt k)⁻¹ • sparseGaussianMatrix S G).IsRestrictedIsometry K δK} :=
    fun _ hG ↦ hG.isRestrictedIsometry_inv_sqrt
  exact ⟨hprob1, hprob1.trans_le (measureReal_mono hsub2)⟩

/-- Random-support Fubini version of high-probability RIP: for any probability measure `μS` on a
finite family `S : α → Fin n → Finset (Fin m)` of $m_0$-column-regular supports, on the product
space `μS.prod (gaussianMatrixMeasure m n v)` with active-entry variance $v = 1 / m_0$,
$\mathbf{\Phi}_{S(a), G}$ satisfies RIP($K, \delta_K$) with probability exceeding $1 - \exp(-c_1 m)$
whenever $m > c_2 \ln n$. -/
theorem prob_prod_sparseGaussianMatrix_isRestrictedIsometry
    {α : Type*} [Finite α] [MeasurableSpace α] [MeasurableSingletonClass α]
    (μS : Measure α) [IsProbabilityMeasure μS]
    {m n K m₀ : ℕ} (S : α → Fin n → Finset (Fin m))
    (hn : 2 < n) (hK : 0 < K) (hm₀ : 1 ≤ m₀) (hm₀m : m₀ ≤ m)
    {δK : ℝ} (hδ0 : 0 < δK) (hδ1 : δK < 1)
    (hSj : ∀ a : α, ∀ j : Fin n, (S a j).card = m₀)
    {v : ℝ≥0} (hv : (v : ℝ) = 1 / (m₀ : ℝ))
    (hm : (m : ℝ) > (252 * (K : ℝ) ^ 2 / (((m₀ : ℝ) / (m : ℝ)) * δK ^ 2)) * Real.log n) :
    (μS.prod (gaussianMatrixMeasure m n v)).real
        {p | (sparseGaussianMatrix (S p.1) p.2).IsRestrictedIsometry K δK} >
      1 - Real.exp (-((((m₀ : ℝ) / (m : ℝ)) * δK ^ 2 / (84 * (K : ℝ) ^ 2)) * (m : ℝ))) :=
  prob_prod_isRestrictedIsometry_gt μS (gaussianMatrixMeasure m n v)
    (fun a G ↦ sparseGaussianMatrix (S a) G) (fun a ↦ continuous_sparseGaussianMatrix (S a))
    K δK fun a ↦ prob_sparseGaussianMatrix_isRestrictedIsometry
      (S a) hn hK hm₀ hm₀m hδ0 hδ1 (hSj a) hv hm

/-- High-probability RIP for the unstructured placement construction `sparsePlacementMatrix π`:
if $\pi : \mathrm{Fin}\,L \hookrightarrow \mathrm{Fin}\,m \times \mathrm{Fin}\,n$ places $m_0$
active entries in every column ($1 \le m_0 \le m$, $n > 2$, $K \ge 1$, $\delta_K \in (0, 1)$) with
active-entry variance $v = 1 / m_0$, then `sparsePlacementMatrix π (fun l ↦ G (π l).1 (π l).2)`
satisfies RIP($K, \delta_K$) with probability exceeding $1 - \exp(-c_1 m)$ whenever $m > c_2 \ln n$.
-/
theorem prob_sparsePlacementMatrix_isRestrictedIsometry {L m n K m₀ : ℕ}
    (π : Fin L ↪ Fin m × Fin n) (hn : 2 < n) (hK : 0 < K) (hm₀ : 1 ≤ m₀) (hm₀m : m₀ ≤ m)
    {δK : ℝ} (hδ0 : 0 < δK) (hδ1 : δK < 1)
    (hcol : ∀ j : Fin n, (sparsePlacementColumnSupport π j).card = m₀)
    {v : ℝ≥0} (hv : (v : ℝ) = 1 / (m₀ : ℝ))
    (hm : (m : ℝ) > (252 * (K : ℝ) ^ 2 / (((m₀ : ℝ) / (m : ℝ)) * δK ^ 2)) * Real.log n) :
    (gaussianMatrixMeasure m n v).real
        {G | (sparsePlacementMatrix π (fun l ↦ G (π l).1 (π l).2)).IsRestrictedIsometry K δK} >
      1 - Real.exp (-((((m₀ : ℝ) / (m : ℝ)) * δK ^ 2 / (84 * (K : ℝ) ^ 2)) * (m : ℝ))) := by
  simp_rw [sparsePlacementMatrix_eq_sparseGaussianMatrix]
  exact prob_sparseGaussianMatrix_isRestrictedIsometry (sparsePlacementColumnSupport π)
    hn hK hm₀ hm₀m hδ0 hδ1 hcol hv hm

/-- High-probability RIP for the square $n \times n$ structured Toeplitz-like sparse Gaussian
construction `toeplitzSparseMatrix`: for $n > 2$, $K \ge 1$, $\delta_K \in (0, 1)$, and $r$
distinct cyclic starting columns $c : \mathrm{Fin}\,r \hookrightarrow \mathrm{Fin}\,n$ ($1 \le r$)
with active-entry variance $v = 1 / r$, whenever
$n > \frac{252 K^2}{(r / n) \delta_K^2} \ln n$, the structured sparse Gaussian matrix satisfies
RIP($K, \delta_K$) with probability exceeding
$1 - \exp\!\left(-\frac{(r / n) \delta_K^2}{84 K^2} n\right)$. -/
theorem prob_toeplitzSparseMatrix_isRestrictedIsometry {n K r : ℕ}
    (hn : 2 < n) (hK : 0 < K) (hr : 1 ≤ r)
    (c : Fin r ↪ Fin n) {δK : ℝ} (hδ0 : 0 < δK) (hδ1 : δK < 1)
    {v : ℝ≥0} (hv : (v : ℝ) = 1 / (r : ℝ))
    (hcond : (n : ℝ) > (252 * (K : ℝ) ^ 2 / (((r : ℝ) / (n : ℝ)) * δK ^ 2)) * Real.log n) :
    let _ : NeZero n := ⟨by omega⟩
    (gaussianMatrixMeasure n n v).real
        {G | (toeplitzSparseMatrix c (le_refl n) (fun p ↦
            G (toeplitzSparsePlacement c (le_refl n) p).1
              (toeplitzSparsePlacement c (le_refl n) p).2)).IsRestrictedIsometry K δK} >
      1 - Real.exp (-((((r : ℝ) / (n : ℝ)) * δK ^ 2 / (84 * (K : ℝ) ^ 2)) * (n : ℝ))) := by
  let _ : NeZero n := ⟨by omega⟩
  dsimp only
  have hrn : r ≤ n := by
    simpa [Fintype.card_fin] using Fintype.card_le_of_injective c c.injective
  simp_rw [toeplitzSparseMatrix_eq_sparseGaussianMatrix]
  exact prob_sparseGaussianMatrix_isRestrictedIsometry (toeplitzColumnSupport c (le_refl n))
    hn hK hr hrn hδ0 hδ1 (card_toeplitzColumnSupport_eq c) hv hcond

end SparseGaussianRIP

end Papers.arxiv_2106_00509
