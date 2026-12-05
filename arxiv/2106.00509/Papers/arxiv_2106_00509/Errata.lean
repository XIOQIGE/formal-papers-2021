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

public import Papers.arxiv_2106_00509.ConcentrationCounterexamples
public import Papers.arxiv_2106_00509.SubmatrixRIP

/-!
# RIP Normalization & Constant-Dependence Counterexamples for `arXiv:2106.00509v1`

Together with `ConcentrationCounterexamples.lean` (re-exported here), this module provides
measure-theoretic counterexamples on canonical sparse Gaussian matrix spaces justifying the
variance-normalization and sparsity-dependence adjustments for Theorem 5 (``) and
Corollary 6 (``) in Section 3.2 of Peng Sun, Liantao Wu, and Zhi Wang, *Towards
Efficient Compressive Data Collection in the Internet of Things* (`arXiv:2106.00509v1`):

1. **Theorem 5 (``) variance normalization and sparsity-dependent constants**:
   - `theorem5_unscaled_variance_counterexample` shows that under literal entry variance $v = 1/m$
     at fixed sparsity $k = 1/4$, no positive constants $c_1, c_2 > 0$ satisfy the unscaled RIP
     bound for all $m > c_2 \ln n$.
   - `theorem5_sparsity_independent_constants_counterexample` shows that even under active-entry
     variance $v = 1/m_0$, no positive constants $c_1, c_2 > 0$ independent of $k = m_0 / m$ can
     hold uniformly down to $m_0 = 1$.
2. **Corollary 6 (``) variance normalization and received-sparsity constants**:
   - `corollary6_unscaled_variance_counterexample` shows that under literal entry variance
     $v = 1/n$ at $n = 4$, $\mu = 1/2$, and received column sparsity $k' = 1/2$, no positive
     constants $c_3, c_4 > 0$ satisfy the unscaled row-submatrix RIP bound for all $m > c_4 \ln n$.
   - `corollary6_sparsity_independent_constants_counterexample` shows that even under active-entry
     variance $v = 1/m'_0$, no positive constants $c_3, c_4 > 0$ independent of $k' = m'_0 / m'$
     can hold uniformly down to $m'_0 = 1$.

## Main declarations

- `theorem5_unscaled_variance_counterexample`,
  `theorem5_sparsity_independent_constants_counterexample`.
- `corollary6_unscaled_variance_counterexample`,
  `corollary6_sparsity_independent_constants_counterexample`.

## Source correspondence

- `globecom21.tex` (`arXiv:2106.00509v1`, Section 3.2):
  - `` (Theorem 5): `theorem5_unscaled_variance_counterexample`,
    `theorem5_sparsity_independent_constants_counterexample`.
  - `` (Corollary 6): `corollary6_unscaled_variance_counterexample`,
    `corollary6_sparsity_independent_constants_counterexample`.

## Formalization Notes

Accompanies the repaired probabilistic RIP theorems in `ProbabilisticRIP.lean` and
`SubmatrixRIP.lean`; see `README.md#formalization-notes`.
-/

public section

namespace Papers.arxiv_2106_00509

open MeasureTheory ProbabilityTheory Set
open scoped BigOperators ENNReal Matrix NNReal
open PaperLib

private lemma three_lt_exp_two' : (3 : ℝ) < Real.exp 2 := by
  linarith [Real.add_one_lt_exp (two_ne_zero : (2 : ℝ) ≠ 0)]

/-! ### 1. Discrepancy 3: high-probability RIP variance normalization and sparsity dependence -/

section Theorem5Counterexamples

/-- Under literal active-entry variance $v = 1 / m$ without $k^{-1/2}$ rescaling, at fixed sparsity
$k = 1/4 \in (0, 1)$, $n = 3 > 2$, $K = 1$, and $\delta_K = 1/2 \in (0, 1)$, for every pair of
positive constants $c_1, c_2 > 0$, there exist dimensions $m = 4 m_0$ with $m > c_2 \ln n$ and
$m_0$-regular supports $S$ such that
$$\Pr\!\left(\mathrm{IsRestrictedIsometry}(\mathbf{\Phi}_{S, G}, 1, 1/2)\right)
  < 1 - \exp(-c_1 m).$$ -/
theorem theorem5_unscaled_variance_counterexample :
    let n : ℕ := 3
    let K : ℕ := 1
    let δK : ℝ := 1 / 2
    let k : ℝ := 1 / 4
    2 < n ∧ 0 < K ∧ 0 < δK ∧ δK < 1 ∧ 0 < k ∧ k < 1 ∧
    ∀ {c₁ c₂ : ℝ}, 0 < c₁ → 0 < c₂ →
      ∃ (m m₀ : ℕ) (S : Fin n → Finset (Fin m)) (v : ℝ≥0),
        1 ≤ m₀ ∧ m₀ < m ∧ (m₀ : ℝ) = k * (m : ℝ) ∧
        (∀ j : Fin n, (S j).card = m₀) ∧ (v : ℝ) = 1 / (m : ℝ) ∧
        (m : ℝ) > c₂ * Real.log n ∧
        (gaussianMatrixMeasure m n v).real
            {G | (sparseGaussianMatrix S G).IsRestrictedIsometry K δK} <
          1 - Real.exp (-(c₁ * (m : ℝ))) := by
  dsimp only
  refine ⟨by omega, by omega, by norm_num, by norm_num, by norm_num, by norm_num, ?_⟩
  intro c₁ c₂ hc₁ hc₂
  let m₀ : ℕ := max 64 (Nat.ceil (max (c₂ * Real.log (3 : ℕ)) (1 / c₁)) + 1)
  let m : ℕ := 4 * m₀
  have hm₀_64 : 64 ≤ m₀ := le_max_left _ _
  have hm₀_ceil : Nat.ceil (max (c₂ * Real.log (3 : ℕ)) (1 / c₁)) + 1 ≤ m₀ := le_max_right _ _
  have hm₀_1 : 1 ≤ m₀ := by omega
  have hm₀_lt : m₀ < m := by dsimp [m]; omega
  let S : Fin 3 → Finset (Fin m) := fun _ ↦ Finset.univ.filter fun i : Fin m ↦ i.1 < m₀
  have hSj : ∀ j : Fin 3, (S j).card = m₀ := fun _ ↦ by
    have heq : (Finset.univ.filter fun i : Fin m ↦ i.1 < m₀) =
        (Finset.univ : Finset (Fin m₀)).map
          ⟨fun i ↦ ⟨i.1, lt_trans i.2 hm₀_lt⟩, fun a b h ↦ Fin.ext (Fin.mk.inj h)⟩ := by
      ext i
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_map]
      exact ⟨fun hi ↦ ⟨⟨i.1, hi⟩, Fin.ext rfl⟩, fun ⟨a, ha⟩ ↦ ha ▸ a.2⟩
    dsimp [S]
    rw [heq, Finset.card_map, Finset.card_fin]
  let v : ℝ≥0 := ⟨1 / (m : ℝ), by positivity⟩
  have hv : (v : ℝ) = 1 / (m : ℝ) := rfl
  have hm₀_gt_max : max (c₂ * Real.log (3 : ℕ)) (1 / c₁) < (m₀ : ℝ) := by
    have h1 : max (c₂ * Real.log (3 : ℕ)) (1 / c₁) ≤
        (Nat.ceil (max (c₂ * Real.log (3 : ℕ)) (1 / c₁)) : ℝ) := Nat.le_ceil _
    have h2 : (Nat.ceil (max (c₂ * Real.log (3 : ℕ)) (1 / c₁)) : ℝ) + 1 ≤ (m₀ : ℝ) := by
      exact_mod_cast hm₀_ceil
    linarith
  have hm_gt_log : (m : ℝ) > c₂ * Real.log (3 : ℕ) := by
    have h1 : c₂ * Real.log (3 : ℕ) < (m₀ : ℝ) := (le_max_left _ _).trans_lt hm₀_gt_max
    have hm_eq : (m : ℝ) = 4 * (m₀ : ℝ) := by dsimp [m]; push_cast; ring
    have hm₀_pos : (0 : ℝ) < (m₀ : ℝ) := Nat.cast_pos.mpr hm₀_1
    linarith
  refine ⟨m, m₀, S, v, hm₀_1, hm₀_lt, by dsimp [m]; push_cast; ring, hSj, hv, hm_gt_log, ?_⟩
  let P := gaussianMatrixMeasure m 3 v
  let X : Fin m → (Fin m → Fin 3 → ℝ) → ℝ := fun i G ↦ 2 * G i 0
  have hindCoord : iIndepFun (fun (i : Fin m) (G : Fin m → Fin 3 → ℝ) ↦ G i 0) P :=
    (iIndepFun_coord_gaussianMatrixMeasure m 3 v).precomp
      (fun _ _ h ↦ (Prod.ext_iff.mp h).1 : Function.Injective fun i : Fin m ↦ (i, (0 : Fin 3)))
  have hindX : iIndepFun X P := hindCoord.comp (fun _ r ↦ 2 * r) (fun _ ↦ by fun_prop)
  let v₀ : ℝ≥0 := NNReal.mk ((2 : ℝ) ^ 2) (sq_nonneg _) * v
  have hv₀ : (v₀ : ℝ) = 1 / (m₀ : ℝ) := by
    push_cast [v₀]
    rw [hv]
    have hm_eq : (m : ℝ) = 4 * (m₀ : ℝ) := by dsimp [m]; push_cast; ring
    have hm₀_pos : (0 : ℝ) < (m₀ : ℝ) := Nat.cast_pos.mpr hm₀_1
    rw [hm_eq]
    field_simp [hm₀_pos.ne']
    ring
  have hX_law : ∀ i : Fin m, HasLaw (X i) (gaussianReal 0 v₀) P := fun i ↦ by
    simpa [X, v₀] using gaussianReal_const_mul (hasLaw_coord_gaussianMatrixMeasure m 3 v i 0) 2
  have hsub : {G : Fin m → Fin 3 → ℝ | (sparseGaussianMatrix S G).IsRestrictedIsometry 1 (1 / 2)} ⊆
      {G : Fin m → Fin 3 → ℝ | (1 : ℝ) ≤ |∑ i ∈ S 0, (X i G) ^ 2 - 1|} := by
    intro G hG
    simp only [Set.mem_ofPred_eq] at hG ⊢
    let e₀ : Fin 3 → ℝ := Pi.single 0 1
    have he₀_sp : Matrix.IsSparseVec 1 e₀ := by
      refine ⟨{0}, by simp, fun j hj ↦ ?_⟩
      rw [Finset.mem_singleton] at hj
      exact Pi.single_eq_of_ne hj 1
    have hlow := hG.lower_bound he₀_sp
    have he₀_norm : Matrix.vecL2NormSq e₀ = 1 := by
      rw [Matrix.vecL2NormSq_def, Fin.sum_univ_three]
      simp [e₀]
    have hmul_norm : Matrix.vecL2NormSq (sparseGaussianMatrix S G *ᵥ e₀) =
        ∑ i ∈ S 0, (G i 0) ^ 2 := by
      have hdot : Matrix.vecL2NormSq (sparseGaussianMatrix S G *ᵥ e₀) =
          (sparseGaussianMatrix S G *ᵥ e₀) ⬝ᵥ (sparseGaussianMatrix S G *ᵥ e₀) := by
        rw [Matrix.vecL2NormSq_def, dotProduct]
        exact Finset.sum_congr rfl fun i _ ↦ sq _
      rw [hdot, Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose,
        Matrix.mulVec_mulVec]
      simp [e₀, sparseGaussianMatrix_gram_diag]
    rw [he₀_norm, hmul_norm] at hlow
    have hsumX : (∑ i ∈ S 0, (X i G) ^ 2) = 4 * ∑ i ∈ S 0, (G i 0) ^ 2 := by
      dsimp [X]
      simp_rw [mul_pow, show (2 : ℝ) ^ 2 = 4 by norm_num, ← Finset.mul_sum]
    rw [hsumX, abs_of_nonneg (by linarith)]
    linarith
  have htail := measureReal_abs_sum_sq_sub_one_ge_le hindX hm₀_1 hv₀ hX_law (hSj 0)
    (δd := (1 : ℝ)) (by norm_num) (by norm_num)
  have hexp4 : (4 : ℝ) < Real.exp 4 := by
    have h2 : (3 : ℝ) ^ 2 < (Real.exp 2) ^ 2 :=
      pow_lt_pow_left₀ three_lt_exp_two' (by norm_num) (by norm_num)
    rw [← Real.exp_nat_mul] at h2
    norm_num at h2 ⊢
    linarith
  have htail_lt : 2 * Real.exp (-((m₀ : ℝ) * 1 ^ 2 / 16)) < 1 / 2 := by
    have hm₀_real : (64 : ℝ) ≤ (m₀ : ℝ) := by exact_mod_cast hm₀_64
    have hle : Real.exp (-((m₀ : ℝ) * 1 ^ 2 / 16)) ≤ Real.exp (-4) :=
      Real.exp_le_exp.mpr (by linarith)
    have hlt : Real.exp (-4 : ℝ) < 1 / 4 := by
      have hm := mul_lt_mul_of_pos_right hexp4 (Real.exp_pos (-4))
      rw [← Real.exp_add] at hm
      norm_num at hm
      linarith
    linarith
  have hrhs_gt : (1 / 2 : ℝ) < 1 - Real.exp (-(c₁ * (m : ℝ))) := by
    have h1 : 1 / c₁ < (m₀ : ℝ) := (le_max_right _ _).trans_lt hm₀_gt_max
    have hc₁m₀ : 1 < c₁ * (m₀ : ℝ) := by linarith [(div_lt_iff₀ hc₁).mp h1]
    have hm_eq : (m : ℝ) = 4 * (m₀ : ℝ) := by dsimp [m]; push_cast; ring
    have hc₁m : 4 < c₁ * (m : ℝ) := by rw [hm_eq]; linarith
    have hexp_le : Real.exp (-(c₁ * (m : ℝ))) < Real.exp (-4) :=
      Real.exp_lt_exp.mpr (by linarith)
    have hlt4 : Real.exp (-4 : ℝ) < 1 / 4 := by
      have hm := mul_lt_mul_of_pos_right hexp4 (Real.exp_pos (-4))
      rw [← Real.exp_add] at hm
      norm_num at hm
      linarith
    linarith
  exact ((measureReal_mono hsub).trans htail).trans_lt (htail_lt.trans hrhs_gt)

/-- Even when active entries have unit-column-norm variance $v = 1 / m_0$, positive constants
$c_1, c_2 > 0$ in the sparse Gaussian RIP bound cannot be chosen independent of the column sparsity
fraction $k = m_0 / m$: at $n = 3 > 2$, $K = 1$, $\delta_K = 1/2$, and $m_0 = 1$ ($v = 1$), for
every $c_1, c_2 > 0$ there exists $m > c_2 \ln n$ such that
$$\Pr\!\left(\mathrm{IsRestrictedIsometry}(\mathbf{\Phi}_{S, G}, 1, 1/2)\right)
  < 1 - \exp(-c_1 m).$$ -/
theorem theorem5_sparsity_independent_constants_counterexample :
    let n : ℕ := 3
    let K : ℕ := 1
    let δK : ℝ := 1 / 2
    let m₀ : ℕ := 1
    let v : ℝ≥0 := 1
    2 < n ∧ 0 < K ∧ 0 < δK ∧ δK < 1 ∧ (v : ℝ) = 1 / (m₀ : ℝ) ∧
    ∀ {c₁ c₂ : ℝ}, 0 < c₁ → 0 < c₂ →
      ∃ (m : ℕ) (S : Fin n → Finset (Fin m)),
        m₀ < m ∧ (∀ j : Fin n, (S j).card = m₀) ∧ (m : ℝ) > c₂ * Real.log n ∧
        (gaussianMatrixMeasure m n v).real
            {G | (sparseGaussianMatrix S G).IsRestrictedIsometry K δK} <
          1 - Real.exp (-(c₁ * (m : ℝ))) := by
  dsimp only
  refine ⟨by omega, by omega, by norm_num, by norm_num, by norm_num, ?_⟩
  intro c₁ c₂ hc₁ hc₂
  let m : ℕ := max 2 (Nat.ceil (max (c₂ * Real.log (3 : ℕ)) (30 / c₁)) + 1)
  have hm_2 : 2 ≤ m := le_max_left _ _
  have hm_ceil : Nat.ceil (max (c₂ * Real.log (3 : ℕ)) (30 / c₁)) + 1 ≤ m := le_max_right _ _
  let _ : NeZero m := ⟨by omega⟩
  let S : Fin 3 → Finset (Fin m) := fun _ ↦ {0}
  have hm_gt_max : max (c₂ * Real.log (3 : ℕ)) (30 / c₁) < (m : ℝ) := by
    have h1 : max (c₂ * Real.log (3 : ℕ)) (30 / c₁) ≤
        (Nat.ceil (max (c₂ * Real.log (3 : ℕ)) (30 / c₁)) : ℝ) := Nat.le_ceil _
    have h2 : (Nat.ceil (max (c₂ * Real.log (3 : ℕ)) (30 / c₁)) : ℝ) + 1 ≤ (m : ℝ) := by
      exact_mod_cast hm_ceil
    linarith
  refine ⟨m, S, by omega, fun _ ↦ by simp [S], (le_max_left _ _).trans_lt hm_gt_max, ?_⟩
  set P := gaussianMatrixMeasure m 3 1
  let A : Set (Fin m → Fin 3 → ℝ) :=
    {G | (sparseGaussianMatrix S G).IsRestrictedIsometry 1 (1 / 2)}
  have hA_meas : MeasurableSet A :=
    measurableSet_preimage_isRestrictedIsometry (continuous_sparseGaussianMatrix S) 1 (1 / 2)
  have hsub : ((fun G : Fin m → Fin 3 → ℝ ↦ G 0 0) ⁻¹' Set.Icc (6 : ℝ) 7) ⊆ Aᶜ := by
    intro G hG hrip
    simp only [Set.mem_preimage, Set.mem_Icc] at hG
    let e₀ : Fin 3 → ℝ := Pi.single 0 1
    have he₀_sp : Matrix.IsSparseVec 1 e₀ := by
      refine ⟨{0}, by simp, fun j hj ↦ ?_⟩
      rw [Finset.mem_singleton] at hj
      exact Pi.single_eq_of_ne hj 1
    have hup := hrip.upper_bound he₀_sp
    have he₀_norm : Matrix.vecL2NormSq e₀ = 1 := by
      rw [Matrix.vecL2NormSq_def, Fin.sum_univ_three]; simp [e₀]
    have hmul_norm : Matrix.vecL2NormSq (sparseGaussianMatrix S G *ᵥ e₀) = (G 0 0) ^ 2 := by
      have hdot : Matrix.vecL2NormSq (sparseGaussianMatrix S G *ᵥ e₀) =
          (sparseGaussianMatrix S G *ᵥ e₀) ⬝ᵥ (sparseGaussianMatrix S G *ᵥ e₀) := by
        rw [Matrix.vecL2NormSq_def, dotProduct]
        exact Finset.sum_congr rfl fun i _ ↦ sq _
      rw [hdot, Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose,
        Matrix.mulVec_mulVec]
      simp [e₀, S, sparseGaussianMatrix_gram_diag]
    rw [he₀_norm, hmul_norm] at hup
    nlinarith [hG.1]
  have hlaw0 := hasLaw_coord_gaussianMatrixMeasure m 3 1 0 0
  have hmeas_eq : P.real ((fun G : Fin m → Fin 3 → ℝ ↦ G 0 0) ⁻¹' Set.Icc (6 : ℝ) 7) =
      (gaussianReal (0 : ℝ) (1 : ℝ≥0)).real (Set.Icc 6 7) := by
    rw [measureReal_def, measureReal_def,
      ← Measure.map_apply_of_aemeasurable hlaw0.aemeasurable measurableSet_Icc, hlaw0.map_eq]
  have hlow := gaussianReal_Icc_gt_third_exp (a := 6) (b := 7) (by norm_num) (by norm_num)
  have h30_lt : 30 / c₁ < (m : ℝ) := (le_max_right _ _).trans_lt hm_gt_max
  have hc₁m : 30 < c₁ * (m : ℝ) := by linarith [(div_lt_iff₀ hc₁).mp h30_lt]
  have hexp_lt : Real.exp (-(c₁ * (m : ℝ))) < (1 / 3 : ℝ) * Real.exp (-(7 ^ 2 / 2 : ℝ)) := by
    have hlt30 : Real.exp (-(c₁ * (m : ℝ))) < Real.exp (-30) :=
      Real.exp_lt_exp.mpr (by linarith)
    have hexp55 : (3 : ℝ) < Real.exp (11 / 2) := by
      linarith [Real.add_one_lt_exp (by norm_num : (11 / 2 : ℝ) ≠ 0)]
    have hmul := mul_lt_mul_of_pos_right hexp55 (Real.exp_pos (-30))
    rw [← Real.exp_add] at hmul
    have heq : (11 / 2 : ℝ) + (-30) = -(7 ^ 2 / 2 : ℝ) := by norm_num
    rw [heq] at hmul
    linarith
  have hcompl_gt : Real.exp (-(c₁ * (m : ℝ))) < P.real Aᶜ :=
    (hexp_lt.trans hlow).trans_le (hmeas_eq ▸ measureReal_mono hsub)
  have hsum : P.real A + P.real Aᶜ = 1 := by
    rw [measureReal_add_measureReal_compl hA_meas, probReal_univ]
  linarith

end Theorem5Counterexamples

/-! ### 2. Discrepancy 4: row-submatrix RIP variance normalization and sparsity dependence -/

section Corollary6Counterexamples

/-- Under literal entry variance $v = 1 / n$ without $\sqrt{n / m'_0}$ rescaling, at $n = 4 > 2$,
$K = 1$, $\delta_K = 1/2 \in (0, 1)$, reception ratio $\mu = m'/m = 1/2$, and received column
sparsity $k' = m'_0 / m' = 1/2$, for every pair of positive constants $c_3, c_4 > 0$, there exist
dimensions $m = 4 m'_0$, $m' = 2 m'_0$ with $m > c_4 \ln n$, an injective selection map $J$, and
supports $S$ with received column cardinality $m'_0$ such that
$$\Pr\!\left(\mathrm{IsRestrictedIsometry}(\mathbf{\Phi}_r \mathbf{\Phi}_{S, G}, 1, 1/2)\right)
  < 1 - \exp(-c_3 m).$$ -/
theorem corollary6_unscaled_variance_counterexample :
    let n : ℕ := 4
    let K : ℕ := 1
    let δK : ℝ := 1 / 2
    let μ : ℝ := 1 / 2
    let k' : ℝ := 1 / 2
    let v : ℝ≥0 := 1 / 4
    2 < n ∧ 0 < K ∧ 0 < δK ∧ δK < 1 ∧ 0 < μ ∧ μ < 1 ∧ 0 < k' ∧ k' < 1 ∧
    (v : ℝ) = 1 / (n : ℝ) ∧
    ∀ {c₃ c₄ : ℝ}, 0 < c₃ → 0 < c₄ →
      ∃ (m m' m'₀ : ℕ) (J : Fin m' → Fin m) (S : Fin n → Finset (Fin m)),
        1 ≤ m'₀ ∧ m'₀ < m' ∧ m' < m ∧ (m' : ℝ) = μ * (m : ℝ) ∧ (m'₀ : ℝ) = k' * (m' : ℝ) ∧
        Function.Injective J ∧
        (∀ j : Fin n, (Finset.univ.filter fun i' : Fin m' ↦ J i' ∈ S j).card = m'₀) ∧
        (m : ℝ) > c₄ * Real.log n ∧
        (gaussianMatrixMeasure m n v).real
            {G | (lossySelectionMatrix J * sparseGaussianMatrix S G).IsRestrictedIsometry K δK} <
          1 - Real.exp (-(c₃ * (m : ℝ))) := by
  dsimp only
  refine ⟨by omega, by omega, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num,
    by norm_num, by push_cast; norm_num, ?_⟩
  intro c₃ c₄ hc₃ hc₄
  let m'₀ : ℕ := max 256 (Nat.ceil (max (c₄ * Real.log (4 : ℕ)) (1 / c₃)) + 1)
  let m' : ℕ := 2 * m'₀
  let m : ℕ := 4 * m'₀
  have hm'₀_256 : 256 ≤ m'₀ := le_max_left _ _
  have hm'₀_ceil : Nat.ceil (max (c₄ * Real.log (4 : ℕ)) (1 / c₃)) + 1 ≤ m'₀ := le_max_right _ _
  have hm'₀_1 : 1 ≤ m'₀ := by omega
  have hm'₀_lt_m' : m'₀ < m' := by dsimp [m']; omega
  have hm'_lt_m : m' < m := by dsimp [m', m]; omega
  let J : Fin m' → Fin m := fun i' ↦ ⟨i'.1, lt_trans i'.2 hm'_lt_m⟩
  have hJ : Function.Injective J := fun a b h ↦ Fin.ext (Fin.mk.inj h)
  let S : Fin 4 → Finset (Fin m) := fun _ ↦ Finset.univ.filter fun i : Fin m ↦ i.1 < m'₀
  have hS'j : ∀ j : Fin 4, (Finset.univ.filter fun i' : Fin m' ↦ J i' ∈ S j).card = m'₀ :=
    fun _ ↦ by
      have heq : (Finset.univ.filter fun i' : Fin m' ↦ J i' ∈ S 0) =
          (Finset.univ : Finset (Fin m'₀)).map
            ⟨fun k ↦ ⟨k.1, lt_trans k.2 hm'₀_lt_m'⟩, fun a b h ↦ Fin.ext (Fin.mk.inj h)⟩ := by
        ext i'
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, S, J, Finset.mem_map]
        exact ⟨fun hi' ↦ ⟨⟨i'.1, hi'⟩, Fin.ext rfl⟩, fun ⟨k, hk⟩ ↦ hk ▸ k.2⟩
      simpa [S] using (congrArg Finset.card heq).trans (by rw [Finset.card_map, Finset.card_fin])
  have hm'₀_gt_max : max (c₄ * Real.log (4 : ℕ)) (1 / c₃) < (m'₀ : ℝ) := by
    have h1 : max (c₄ * Real.log (4 : ℕ)) (1 / c₃) ≤
        (Nat.ceil (max (c₄ * Real.log (4 : ℕ)) (1 / c₃)) : ℝ) := Nat.le_ceil _
    have h2 : (Nat.ceil (max (c₄ * Real.log (4 : ℕ)) (1 / c₃)) : ℝ) + 1 ≤ (m'₀ : ℝ) := by
      exact_mod_cast hm'₀_ceil
    linarith
  have hm_gt_log : (m : ℝ) > c₄ * Real.log (4 : ℕ) := by
    have h1 : c₄ * Real.log (4 : ℕ) < (m'₀ : ℝ) := (le_max_left _ _).trans_lt hm'₀_gt_max
    have hm_eq : (m : ℝ) = 4 * (m'₀ : ℝ) := by dsimp [m]; push_cast; ring
    have hm'₀_pos : (0 : ℝ) < (m'₀ : ℝ) := Nat.cast_pos.mpr hm'₀_1
    linarith
  refine ⟨m, m', m'₀, J, S, hm'₀_1, hm'₀_lt_m', hm'_lt_m,
    by dsimp [m', m]; push_cast; ring, by dsimp [m']; push_cast; ring, hJ, hS'j, hm_gt_log, ?_⟩
  let v : ℝ≥0 := 1 / 4
  let P := gaussianMatrixMeasure m 4 v
  let a : ℝ := Real.sqrt (4 / (m'₀ : ℝ))
  have hm'₀_pos : (0 : ℝ) < (m'₀ : ℝ) := Nat.cast_pos.mpr hm'₀_1
  have ha_sq : a ^ 2 = 4 / (m'₀ : ℝ) := Real.sq_sqrt (by positivity)
  let X : Fin m → (Fin m → Fin 4 → ℝ) → ℝ := fun i G ↦ a * G i 0
  have hindCoord : iIndepFun (fun (i : Fin m) (G : Fin m → Fin 4 → ℝ) ↦ G i 0) P :=
    (iIndepFun_coord_gaussianMatrixMeasure m 4 v).precomp
      (fun _ _ h ↦ (Prod.ext_iff.mp h).1 : Function.Injective fun i : Fin m ↦ (i, (0 : Fin 4)))
  have hindX : iIndepFun X P := hindCoord.comp (fun _ r ↦ a * r) (fun _ ↦ by fun_prop)
  let v₀ : ℝ≥0 := NNReal.mk (a ^ 2) (sq_nonneg _) * v
  have hv₀ : (v₀ : ℝ) = 1 / (m'₀ : ℝ) := by
    push_cast [v₀, v]
    rw [ha_sq]
    ring
  have hX_law : ∀ i : Fin m, HasLaw (X i) (gaussianReal 0 v₀) P := fun i ↦ by
    simpa [X, v₀] using gaussianReal_const_mul (hasLaw_coord_gaussianMatrixMeasure m 4 v i 0) a
  have hSj0 : (S 0).card = m'₀ := by
    have heq : S 0 = (Finset.univ : Finset (Fin m'₀)).map
        ⟨fun k ↦ ⟨k.1, lt_trans (lt_trans k.2 hm'₀_lt_m') hm'_lt_m⟩,
          fun x y h ↦ Fin.ext (Fin.mk.inj h)⟩ := by
      ext i
      simp only [S, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_map]
      exact ⟨fun hi ↦ ⟨⟨i.1, hi⟩, Fin.ext rfl⟩, fun ⟨k, hk⟩ ↦ hk ▸ k.2⟩
    rw [heq, Finset.card_map, Finset.card_fin]
  have hsub : {G : Fin m → Fin 4 → ℝ |
      (lossySelectionMatrix J * sparseGaussianMatrix S G).IsRestrictedIsometry 1 (1 / 2)} ⊆
      {G : Fin m → Fin 4 → ℝ | (1 / 2 : ℝ) ≤ |∑ i ∈ S 0, (X i G) ^ 2 - 1|} := by
    intro G hG
    simp only [Set.mem_ofPred_eq] at hG ⊢
    let e₀ : Fin 4 → ℝ := Pi.single 0 1
    have he₀_sp : Matrix.IsSparseVec 1 e₀ := by
      refine ⟨{0}, by simp, fun j hj ↦ ?_⟩
      rw [Finset.mem_singleton] at hj
      exact Pi.single_eq_of_ne hj 1
    have hup := hG.upper_bound he₀_sp
    have he₀_norm : Matrix.vecL2NormSq e₀ = 1 := by
      rw [Matrix.vecL2NormSq_def, Fin.sum_univ_four]; simp [e₀]
    let S' : Fin 4 → Finset (Fin m') := fun j ↦ Finset.univ.filter fun i' : Fin m' ↦ J i' ∈ S j
    have hmul_norm : Matrix.vecL2NormSq
        ((lossySelectionMatrix J * sparseGaussianMatrix S G) *ᵥ e₀) =
        ∑ i ∈ S 0, (G i 0) ^ 2 := by
      rw [lossySelectionMatrix_mul_sparseGaussianMatrix J S G]
      change Matrix.vecL2NormSq (sparseGaussianMatrix S' (fun i' j ↦ G (J i') j) *ᵥ e₀) =
        ∑ i ∈ S 0, (G i 0) ^ 2
      rw [Matrix.vecL2NormSq_def]
      have hterm : (fun i' : Fin m' ↦
          ((sparseGaussianMatrix S' (fun i' j ↦ G (J i') j) *ᵥ e₀) i') ^ 2) =
          fun i' : Fin m' ↦ if i' ∈ S' 0 then (G (J i') 0) ^ 2 else 0 := by
        ext i'
        dsimp [e₀]
        rw [Matrix.mulVec_single_one, Matrix.col_apply, sparseGaussianMatrix_apply]
        split_ifs <;> ring
      rw [hterm, Finset.sum_ite_mem, Finset.univ_inter]
      let emb : Fin m' ↪ Fin m := ⟨J, hJ⟩
      have himg : (S' 0).map emb = S 0 := by
        ext i
        simp only [S', S, emb, J, Finset.mem_map, Finset.mem_filter, Finset.mem_univ, true_and,
          Function.Embedding.coeFn_mk]
        refine ⟨fun ⟨i', hi', hEq⟩ ↦ hEq ▸ hi', fun hi ↦ ?_⟩
        exact ⟨⟨i.1, lt_trans hi hm'₀_lt_m'⟩, hi, Fin.ext rfl⟩
      rw [← himg, Finset.sum_map]
      rfl
    rw [he₀_norm, hmul_norm] at hup
    have hsumX : (∑ i ∈ S 0, (X i G) ^ 2) = (4 / (m'₀ : ℝ)) * ∑ i ∈ S 0, (G i 0) ^ 2 := by
      dsimp [X]
      simp_rw [mul_pow, ha_sq, ← Finset.mul_sum]
    have hm'₀_256_r : (256 : ℝ) ≤ (m'₀ : ℝ) := by exact_mod_cast hm'₀_256
    have hsumX_le : (∑ i ∈ S 0, (X i G) ^ 2) ≤ 1 / 2 := by
      rw [hsumX]
      calc (4 / (m'₀ : ℝ)) * ∑ i ∈ S 0, (G i 0) ^ 2
        _ ≤ (4 / (m'₀ : ℝ)) * ((1 + 1 / 2) * 1) :=
            mul_le_mul_of_nonneg_left hup (by positivity)
        _ = 6 / (m'₀ : ℝ) := by ring
        _ ≤ 1 / 2 := by rw [div_le_iff₀ hm'₀_pos]; linarith
    rw [abs_of_nonpos (by linarith)]
    linarith
  have htail := measureReal_abs_sum_sq_sub_one_ge_le hindX hm'₀_1 hv₀ hX_law hSj0
    (δd := (1 / 2 : ℝ)) (by norm_num) (by norm_num)
  have hexp4 : (4 : ℝ) < Real.exp 4 := by
    have h2 : (3 : ℝ) ^ 2 < (Real.exp 2) ^ 2 :=
      pow_lt_pow_left₀ three_lt_exp_two' (by norm_num) (by norm_num)
    rw [← Real.exp_nat_mul] at h2
    norm_num at h2 ⊢
    linarith
  have htail_lt : 2 * Real.exp (-((m'₀ : ℝ) * (1 / 2 : ℝ) ^ 2 / 16)) < 1 / 2 := by
    have hm'₀_r : (256 : ℝ) ≤ (m'₀ : ℝ) := by exact_mod_cast hm'₀_256
    have hle : Real.exp (-((m'₀ : ℝ) * (1 / 2 : ℝ) ^ 2 / 16)) ≤ Real.exp (-4) :=
      Real.exp_le_exp.mpr (by linarith)
    have hlt4 : Real.exp (-4 : ℝ) < 1 / 4 := by
      have hm := mul_lt_mul_of_pos_right hexp4 (Real.exp_pos (-4))
      rw [← Real.exp_add] at hm
      norm_num at hm
      linarith
    linarith
  have hrhs_gt : (1 / 2 : ℝ) < 1 - Real.exp (-(c₃ * (m : ℝ))) := by
    have h1 : 1 / c₃ < (m'₀ : ℝ) := (le_max_right _ _).trans_lt hm'₀_gt_max
    have hc₃m'₀ : 1 < c₃ * (m'₀ : ℝ) := by linarith [(div_lt_iff₀ hc₃).mp h1]
    have hm_eq : (m : ℝ) = 4 * (m'₀ : ℝ) := by dsimp [m]; push_cast; ring
    have hc₃m : 4 < c₃ * (m : ℝ) := by rw [hm_eq]; linarith
    have hexp_lt : Real.exp (-(c₃ * (m : ℝ))) < Real.exp (-4) :=
      Real.exp_lt_exp.mpr (by linarith)
    have hlt4 : Real.exp (-4 : ℝ) < 1 / 4 := by
      have hm := mul_lt_mul_of_pos_right hexp4 (Real.exp_pos (-4))
      rw [← Real.exp_add] at hm
      norm_num at hm
      linarith
    linarith
  exact ((measureReal_mono hsub).trans htail).trans_lt (htail_lt.trans hrhs_gt)

/-- Even when active entries have unit-received-column-norm variance $v = 1 / m'_0$, positive
constants $c_3, c_4 > 0$ in the row-submatrix RIP bound cannot be chosen independent of the
received column sparsity fraction $k' = m'_0 / m'$: at $n = 4 > 2$, $K = 1$, $\delta_K = 1/2$,
$\mu = 1/2$, and $m'_0 = 1$ ($v = 1$), for every $c_3, c_4 > 0$ there exist $m = 2 m' > c_4 \ln n$,
an injective map $J$, and supports $S$ with received column cardinality $m'_0 = 1$ such that
$$\Pr\!\left(\mathrm{IsRestrictedIsometry}(\mathbf{\Phi}_r \mathbf{\Phi}_{S, G}, 1, 1/2)\right)
  < 1 - \exp(-c_3 m).$$ -/
theorem corollary6_sparsity_independent_constants_counterexample :
    let n : ℕ := 4
    let K : ℕ := 1
    let δK : ℝ := 1 / 2
    let μ : ℝ := 1 / 2
    let m'₀ : ℕ := 1
    let v : ℝ≥0 := 1
    2 < n ∧ 0 < K ∧ 0 < δK ∧ δK < 1 ∧ 0 < μ ∧ μ < 1 ∧ (v : ℝ) = 1 / (m'₀ : ℝ) ∧
    ∀ {c₃ c₄ : ℝ}, 0 < c₃ → 0 < c₄ →
      ∃ (m m' : ℕ) (J : Fin m' → Fin m) (S : Fin n → Finset (Fin m)),
        m'₀ < m' ∧ m' < m ∧ (m' : ℝ) = μ * (m : ℝ) ∧ Function.Injective J ∧
        (∀ j : Fin n, (Finset.univ.filter fun i' : Fin m' ↦ J i' ∈ S j).card = m'₀) ∧
        (m : ℝ) > c₄ * Real.log n ∧
        (gaussianMatrixMeasure m n v).real
            {G | (lossySelectionMatrix J * sparseGaussianMatrix S G).IsRestrictedIsometry K δK} <
          1 - Real.exp (-(c₃ * (m : ℝ))) := by
  dsimp only
  refine ⟨by omega, by omega, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, ?_⟩
  intro c₃ c₄ hc₃ hc₄
  let m' : ℕ := max 2 (Nat.ceil (max (c₄ * Real.log (4 : ℕ)) (30 / c₃)) + 1)
  let m : ℕ := 2 * m'
  have hm'_2 : 2 ≤ m' := le_max_left _ _
  have hm'_ceil : Nat.ceil (max (c₄ * Real.log (4 : ℕ)) (30 / c₃)) + 1 ≤ m' := le_max_right _ _
  have hm'_lt_m : m' < m := by dsimp [m]; omega
  let _ : NeZero m' := ⟨by omega⟩
  let _ : NeZero m := ⟨by omega⟩
  let J : Fin m' → Fin m := fun i' ↦ ⟨i'.1, lt_trans i'.2 hm'_lt_m⟩
  have hJ : Function.Injective J := fun a b h ↦ Fin.ext (Fin.mk.inj h)
  let S : Fin 4 → Finset (Fin m) := fun _ ↦ {0}
  have hS'j : ∀ j : Fin 4, (Finset.univ.filter fun i' : Fin m' ↦ J i' ∈ S j).card = 1 :=
    fun _ ↦ by
      have heq : (Finset.univ.filter fun i' : Fin m' ↦ J i' ∈ S 0) = {0} := by
        ext i'
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, S, J, Finset.mem_singleton]
        exact ⟨fun h ↦ Fin.ext (Fin.mk.inj h), fun h ↦ by subst h; rfl⟩
      simpa [S] using congrArg Finset.card heq
  have hm'_gt_max : max (c₄ * Real.log (4 : ℕ)) (30 / c₃) < (m' : ℝ) := by
    have h1 : max (c₄ * Real.log (4 : ℕ)) (30 / c₃) ≤
        (Nat.ceil (max (c₄ * Real.log (4 : ℕ)) (30 / c₃)) : ℝ) := Nat.le_ceil _
    have h2 : (Nat.ceil (max (c₄ * Real.log (4 : ℕ)) (30 / c₃)) : ℝ) + 1 ≤ (m' : ℝ) := by
      exact_mod_cast hm'_ceil
    linarith
  have hm_gt_log : (m : ℝ) > c₄ * Real.log (4 : ℕ) := by
    have h1 : c₄ * Real.log (4 : ℕ) < (m' : ℝ) := (le_max_left _ _).trans_lt hm'_gt_max
    have hm_eq : (m : ℝ) = 2 * (m' : ℝ) := by dsimp [m]; push_cast; ring
    have hm'_pos : (0 : ℝ) < (m' : ℝ) := by positivity
    linarith
  refine ⟨m, m', J, S, by omega, hm'_lt_m, by dsimp [m]; push_cast; ring, hJ, hS'j, hm_gt_log, ?_⟩
  set P := gaussianMatrixMeasure m 4 1
  let A : Set (Fin m → Fin 4 → ℝ) :=
    {G | (lossySelectionMatrix J * sparseGaussianMatrix S G).IsRestrictedIsometry 1 (1 / 2)}
  have hA_meas : MeasurableSet A :=
    measurableSet_preimage_isRestrictedIsometry
      (continuous_const.matrix_mul (continuous_sparseGaussianMatrix S)) 1 (1 / 2)
  have hsub : ((fun G : Fin m → Fin 4 → ℝ ↦ G 0 0) ⁻¹' Set.Icc (6 : ℝ) 7) ⊆ Aᶜ := by
    intro G hG hrip
    simp only [Set.mem_preimage, Set.mem_Icc] at hG
    let e₀ : Fin 4 → ℝ := Pi.single 0 1
    have he₀_sp : Matrix.IsSparseVec 1 e₀ := by
      refine ⟨{0}, by simp, fun j hj ↦ ?_⟩
      rw [Finset.mem_singleton] at hj
      exact Pi.single_eq_of_ne hj 1
    have hup := hrip.upper_bound he₀_sp
    have he₀_norm : Matrix.vecL2NormSq e₀ = 1 := by
      rw [Matrix.vecL2NormSq_def, Fin.sum_univ_four]; simp [e₀]
    have hS'0 : (Finset.univ.filter fun i' : Fin m' ↦ J i' ∈ S 0) = {0} := by
      ext i'
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, S, J, Finset.mem_singleton]
      exact ⟨fun h ↦ Fin.ext (Fin.mk.inj h), fun h ↦ by subst h; rfl⟩
    have hmul_norm : Matrix.vecL2NormSq
        ((lossySelectionMatrix J * sparseGaussianMatrix S G) *ᵥ e₀) = (G 0 0) ^ 2 := by
      rw [lossySelectionMatrix_mul_sparseGaussianMatrix J S G]
      have hdot : ∀ w : Fin m' → ℝ, Matrix.vecL2NormSq w = w ⬝ᵥ w := fun w ↦ by
        rw [Matrix.vecL2NormSq_def, dotProduct]
        exact Finset.sum_congr rfl fun i _ ↦ sq _
      rw [hdot, Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose, Matrix.mulVec_mulVec]
      simp [e₀, sparseGaussianMatrix_gram_diag, hS'0, J]
    rw [he₀_norm, hmul_norm] at hup
    nlinarith [hG.1]
  have hlaw0 := hasLaw_coord_gaussianMatrixMeasure m 4 1 0 0
  have hmeas_eq : P.real ((fun G : Fin m → Fin 4 → ℝ ↦ G 0 0) ⁻¹' Set.Icc (6 : ℝ) 7) =
      (gaussianReal (0 : ℝ) (1 : ℝ≥0)).real (Set.Icc 6 7) := by
    rw [measureReal_def, measureReal_def,
      ← Measure.map_apply_of_aemeasurable hlaw0.aemeasurable measurableSet_Icc, hlaw0.map_eq]
  have hlow := gaussianReal_Icc_gt_third_exp (a := 6) (b := 7) (by norm_num) (by norm_num)
  have h30_lt : 30 / c₃ < (m' : ℝ) := (le_max_right _ _).trans_lt hm'_gt_max
  have hc₃m' : 30 < c₃ * (m' : ℝ) := by linarith [(div_lt_iff₀ hc₃).mp h30_lt]
  have hc₃m : 30 < c₃ * (m : ℝ) := by
    have hm_eq : (m : ℝ) = 2 * (m' : ℝ) := by dsimp [m]; push_cast; ring
    rw [hm_eq]; linarith
  have hexp_lt : Real.exp (-(c₃ * (m : ℝ))) < (1 / 3 : ℝ) * Real.exp (-(7 ^ 2 / 2 : ℝ)) := by
    have hlt30 : Real.exp (-(c₃ * (m : ℝ))) < Real.exp (-30) :=
      Real.exp_lt_exp.mpr (by linarith)
    have hexp55 : (3 : ℝ) < Real.exp (11 / 2) := by
      linarith [Real.add_one_lt_exp (by norm_num : (11 / 2 : ℝ) ≠ 0)]
    have hmul := mul_lt_mul_of_pos_right hexp55 (Real.exp_pos (-30))
    rw [← Real.exp_add] at hmul
    have heq : (11 / 2 : ℝ) + (-30) = -(7 ^ 2 / 2 : ℝ) := by norm_num
    rw [heq] at hmul
    linarith
  have hcompl_gt : Real.exp (-(c₃ * (m : ℝ))) < P.real Aᶜ :=
    (hexp_lt.trans hlow).trans_le (hmeas_eq ▸ measureReal_mono hsub)
  have hsum : P.real A + P.real Aᶜ = 1 := by
    rw [measureReal_add_measureReal_compl hA_meas, probReal_univ]
  linarith

end Corollary6Counterexamples

end Papers.arxiv_2106_00509
