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

public import Papers.arxiv_2106_00509.ProbabilisticRIP

import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.MeasureTheory.Constructions.BorelSpace.Basic
import Mathlib.MeasureTheory.Measure.Prod

/-!
# Lossy Row-Submatrix RIP, End-to-End IoT Signal Recovery, and Hadamard Witness

This module formalizes Corollary 6 (``, RIP for row submatrices selected during lossy
IoT packet transmission) from Section 3.2 of Peng Sun, Liantao Wu, and Zhi Wang (*Towards Efficient
Compressive Data Collection in the Internet of Things*, `arXiv:2106.00509v1`), proves end-to-end
high-probability exact $\ell_1$ recovery under an arbitrary orthogonal transform basis
$\mathbf{\Psi} \in O(N)$, and exhibits a joint intended-domain witness using the normalized
$4 \times 4$ Walsh–Hadamard orthogonal transform:

1. **Row-submatrix RIP under lossy reception (Corollary 6, ``)**:
   - `prob_lossySelectionMatrix_mul_sparseGaussianMatrix_isRestrictedIsometry` and
     `exists_constants_prob_lossySelectionMatrix_mul_sparseGaussianMatrix`: for an injective
     lossy-channel selection map $J : \mathrm{Fin}\,m' \to \mathrm{Fin}\,m$ with reception
     proportion $\mu = m'/m > 0$ and received column sparsity $m'_0 = k' m' \ge 1$ at active-entry
     variance $v = 1 / m'_0$, whenever $m > c_4 \ln n$ where
     $c_3 = \mu \frac{k' \delta_K^2}{84 K^2}$ and $c_4 = \frac{252 K^2}{\mu k' \delta_K^2}$,
     $$\Pr\!\left(\mathrm{IsRestrictedIsometry}(\mathbf{\Phi}_r \mathbf{\Phi}_{S, G}, K,
       \delta_K)\right) > 1 - \exp(-c_3 m).$$
   - `prob_lossySelectionMatrix_mul_sparseGaussianMatrix_of_var_inv`: scaled and rescaled RIP under
     arbitrary active-entry variance $v = 1 / s$ (specializing both to literal variance $v = 1/n$
     and to source-coding cascade variance $v = 1/m_0$).
   - `prob_prod_lossySelectionMatrix_mul_sparseGaussianMatrix`: random-packet-loss Fubini extension.
2. **End-to-end IoT $\mathbf{\Psi}$-RIP recovery and non-diagonal Walsh–Hadamard witness**:
   - `prob_iot_exact_recovery_orthogonal_basis`.
   - `hadamardFourOrthogonal`, `hadamardFourOrthogonal_mem_orthogonalGroup`,
     `hadamardFourOrthogonal_entry_ne_zero`, and `intended_domain_joint_witness`.

## Main declarations

- `prob_lossySelectionMatrix_mul_sparseGaussianMatrix_isRestrictedIsometry`,
  `exists_constants_prob_lossySelectionMatrix_mul_sparseGaussianMatrix`,
  `prob_lossySelectionMatrix_mul_sparseGaussianMatrix_of_var_inv`,
  `prob_prod_lossySelectionMatrix_mul_sparseGaussianMatrix`.
- `prob_iot_exact_recovery_orthogonal_basis`.
- `hadamardFourOrthogonal`, `hadamardFourOrthogonal_def`, `hadamardFourOrthogonal_apply`,
  `hadamardFourOrthogonal_mem_orthogonalGroup`, `hadamardFourOrthogonal_entry_ne_zero`,
  `intended_domain_joint_witness`.

## Source correspondence

- `globecom21.tex` (`arXiv:2106.00509v1`, Sections 2.2 & 3.2):
  - `` (Corollary 6):
    `prob_lossySelectionMatrix_mul_sparseGaussianMatrix_isRestrictedIsometry`,
    `exists_constants_prob_lossySelectionMatrix_mul_sparseGaussianMatrix`,
    `prob_lossySelectionMatrix_mul_sparseGaussianMatrix_of_var_inv`,
    `prob_prod_lossySelectionMatrix_mul_sparseGaussianMatrix`.
  - End-to-end IoT signal recovery under $\mathbf{\Psi}$-RIP (Section 2.2 & Section 3.2):
    `prob_iot_exact_recovery_orthogonal_basis`, `hadamardFourOrthogonal`,
    `intended_domain_joint_witness`.

## Formalization Notes

- In `arXiv:2106.00509v1`, Corollary 6 (``) states entry variance $1/n$ without
  rescaling by $\sqrt{n / m'_0}$ when $m'_0 \ne n$ and states $c_3, c_4$ depending only on
  $(\delta_K, K, \mu)$ without recording the received column sparsity fraction $k' = m'_0 / m'$.
  Both the active-variance $v = 1/m'_0$ form and the $(m'_0 / n)$-scaled /
  $\sqrt{n / m'_0}$-rescaled forms under $v = 1/n$ are proved here, and formal counterexamples to
  both unadjusted claims are established in `Papers/arxiv_2106_00509/Errata.lean` and documented in
  `README.md#formalization-notes`.
-/

public section

namespace Papers.arxiv_2106_00509

open MeasureTheory ProbabilityTheory Set
open scoped BigOperators ENNReal Matrix NNReal

/-! ### 1. High-probability RIP for lossy received row submatrices -/

section SubmatrixRIP

/-- High-probability RIP for lossy received row submatrices of a sparse Gaussian matrix: for an
injective lossy-channel selection map $J : \mathrm{Fin}\,m' \to \mathrm{Fin}\,m$ with reception
proportion $\mu = m'/m > 0$ ($1 \le m' \le m$), $n > 2$, $K \ge 1$, $\delta_K \in (0, 1)$, and
column supports $S : \mathrm{Fin}\,n \to \mathrm{Finset}(\mathrm{Fin}\,m)$ whose received subsets
$S'(j) = \{i' \in \mathrm{Fin}\,m' \mid J(i') \in S(j)\}$ each have cardinality $m'_0 = k' m' \ge 1$
and active-entry variance $v = 1 / m'_0$, whenever $m > c_4 \ln n$ where
$c_3 = \mu \frac{k' \delta_K^2}{84 K^2}$ and $c_4 = \frac{252 K^2}{\mu k' \delta_K^2}$,
$$\Pr\!\left(\mathrm{IsRestrictedIsometry}(\mathbf{\Phi}_r \mathbf{\Phi}_{S, G}, K, \delta_K)\right)
  > 1 - \exp(-c_3 m).$$ -/
theorem prob_lossySelectionMatrix_mul_sparseGaussianMatrix_isRestrictedIsometry
    {m' m n K m'₀ : ℕ} {J : Fin m' → Fin m} (hJ : Function.Injective J)
    (S : Fin n → Finset (Fin m)) (hn : 2 < n) (hK : 0 < K) (hm' : 1 ≤ m') (hm'm : m' ≤ m)
    (hm'₀ : 1 ≤ m'₀) (hm'₀m' : m'₀ ≤ m') {δK : ℝ} (hδ0 : 0 < δK) (hδ1 : δK < 1)
    (hS'j : ∀ j : Fin n, (Finset.univ.filter fun i' : Fin m' ↦ J i' ∈ S j).card = m'₀)
    {v : ℝ≥0} (hv : (v : ℝ) = 1 / (m'₀ : ℝ))
    (hm : (m : ℝ) >
      (252 * (K : ℝ) ^ 2 / (((m' : ℝ) / (m : ℝ)) * (((m'₀ : ℝ) / (m' : ℝ)) * δK ^ 2))) *
        Real.log n) :
    (gaussianMatrixMeasure m n v).real
        {G | (lossySelectionMatrix J * sparseGaussianMatrix S G).IsRestrictedIsometry K δK} >
      1 - Real.exp
        (-((((m' : ℝ) / (m : ℝ)) * (((m'₀ : ℝ) / (m' : ℝ)) * δK ^ 2 / (84 * (K : ℝ) ^ 2))) *
          (m : ℝ))) := by
  have hm_pos : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr (lt_of_lt_of_le hm' hm'm)
  have hm'_pos : (0 : ℝ) < (m' : ℝ) := Nat.cast_pos.mpr hm'
  set μ : ℝ := (m' : ℝ) / (m : ℝ)
  set k' : ℝ := (m'₀ : ℝ) / (m' : ℝ)
  have hμ_pos : 0 < μ := by positivity
  have hm'_log : (m' : ℝ) > (252 * (K : ℝ) ^ 2 / (k' * δK ^ 2)) * Real.log n := by
    calc (252 * (K : ℝ) ^ 2 / (k' * δK ^ 2)) * Real.log n
      _ = μ * ((252 * (K : ℝ) ^ 2 / (μ * (k' * δK ^ 2))) * Real.log n) := by
          field_simp [hμ_pos.ne']
      _ < μ * (m : ℝ) := mul_lt_mul_of_pos_left hm hμ_pos
      _ = (m' : ℝ) := by dsimp [μ]; field_simp [hm_pos.ne']
  let S' : Fin n → Finset (Fin m') := fun j ↦ Finset.univ.filter fun i' : Fin m' ↦ J i' ∈ S j
  have hsub := prob_sparseGaussianMatrix_isRestrictedIsometry S' hn hK hm'₀ hm'₀m' hδ0 hδ1
    hS'j hv hm'_log
  let π : (Fin m → Fin n → ℝ) → (Fin m' → Fin n → ℝ) := fun G i' j ↦ G (J i') j
  have hmp : MeasurePreserving π (gaussianMatrixMeasure m n v) (gaussianMatrixMeasure m' n v) :=
    measurePreserving_submatrix_gaussianMatrixMeasure ⟨J, hJ⟩ v
  have hpre : {G : Fin m → Fin n → ℝ |
      (lossySelectionMatrix J * sparseGaussianMatrix S G).IsRestrictedIsometry K δK} =
      π ⁻¹' {G' : Fin m' → Fin n → ℝ | (sparseGaussianMatrix S' G').IsRestrictedIsometry K δK} := by
    ext G
    simp only [Set.mem_ofPred_eq, Set.mem_preimage]
    rw [lossySelectionMatrix_mul_sparseGaussianMatrix J S G]
  have hmeas' :
      MeasurableSet {G' : Fin m' → Fin n → ℝ |
        (sparseGaussianMatrix S' G').IsRestrictedIsometry K δK} :=
    measurableSet_preimage_isRestrictedIsometry (continuous_sparseGaussianMatrix S') K δK
  have hmeas_eq :
      (gaussianMatrixMeasure m n v).real
        {G | (lossySelectionMatrix J * sparseGaussianMatrix S G).IsRestrictedIsometry K δK} =
      (gaussianMatrixMeasure m' n v).real
        {G' | (sparseGaussianMatrix S' G').IsRestrictedIsometry K δK} := by
    rw [hpre, ← map_measureReal_apply hmp.measurable hmeas', hmp.map_eq]
  have hrate_eq : (μ * (k' * δK ^ 2 / (84 * (K : ℝ) ^ 2))) * (m : ℝ) =
      (k' * δK ^ 2 / (84 * (K : ℝ) ^ 2)) * (m' : ℝ) := by
    dsimp [μ]
    field_simp [hm_pos.ne']
  rw [hmeas_eq, hrate_eq]
  exact hsub

/-- Existential-constants form of row-submatrix RIP: for every received column sparsity fraction
$k' \in (0, 1]$, reception proportion $\mu \in (0, 1]$, sparsity order $K \ge 1$, and distortion
$\delta_K \in (0, 1)$, there exist constants $c_3 > 0$ and $c_4 > 0$ depending only on
$(k', \mu, K, \delta_K)$ (independent of $m, m', n$) such that whenever $n > 2$,
$1 \le m' = \mu m$, $1 \le m'_0 = k' m'$, active-entry variance $v = 1 / m'_0$, and
$m > c_4 \ln n$, $\mathbf{\Phi}_r \mathbf{\Phi}_{S, G}$ satisfies RIP($K, \delta_K$) with
probability exceeding $1 - \exp(-c_3 m)$. -/
theorem exists_constants_prob_lossySelectionMatrix_mul_sparseGaussianMatrix
    {k' μ : ℝ} (hk'0 : 0 < k') (hk'1 : k' ≤ 1) (hμ0 : 0 < μ) (hμ1 : μ ≤ 1)
    {K : ℕ} (hK : 0 < K) {δK : ℝ} (hδ0 : 0 < δK) (hδ1 : δK < 1) :
    ∃ c₃ > 0, ∃ c₄ > 0,
      ∀ {m' m n m'₀ : ℕ} {J : Fin m' → Fin m}, Function.Injective J →
        ∀ (S : Fin n → Finset (Fin m)) {v : ℝ≥0},
          2 < n → 1 ≤ m' → (m' : ℝ) = μ * (m : ℝ) → 1 ≤ m'₀ → (m'₀ : ℝ) = k' * (m' : ℝ) →
          (∀ j : Fin n, (Finset.univ.filter fun i' : Fin m' ↦ J i' ∈ S j).card = m'₀) →
          (v : ℝ) = 1 / (m'₀ : ℝ) →
          (m : ℝ) > c₄ * Real.log n →
          (gaussianMatrixMeasure m n v).real
              {G | (lossySelectionMatrix J * sparseGaussianMatrix S G).IsRestrictedIsometry
                K δK} >
            1 - Real.exp (-(c₃ * (m : ℝ))) := by
  have hK_pos : (0 : ℝ) < (K : ℝ) := Nat.cast_pos.mpr hK
  refine ⟨μ * (k' * δK ^ 2 / (84 * (K : ℝ) ^ 2)), by positivity,
    252 * (K : ℝ) ^ 2 / (μ * (k' * δK ^ 2)), by positivity, ?_⟩
  intro m' m n m'₀ J hJ S v hn hm' hm'μ hm'₀ hm'₀k' hS'j hv hm
  have hm'_pos : (0 : ℝ) < (m' : ℝ) := Nat.cast_pos.mpr hm'
  have hm'₀_pos : (0 : ℝ) < (m'₀ : ℝ) := Nat.cast_pos.mpr hm'₀
  have hm_pos : (0 : ℝ) < (m : ℝ) := by nlinarith
  have hμ_eq : (m' : ℝ) / (m : ℝ) = μ := (div_eq_iff hm_pos.ne').mpr hm'μ
  have hk'_eq : (m'₀ : ℝ) / (m' : ℝ) = k' := (div_eq_iff hm'_pos.ne').mpr hm'₀k'
  have hm'm : m' ≤ m := by
    have hle : (m' : ℝ) ≤ (m : ℝ) := by nlinarith
    exact_mod_cast hle
  have hm'₀m' : m'₀ ≤ m' := by
    have hle : (m'₀ : ℝ) ≤ (m' : ℝ) := by nlinarith
    exact_mod_cast hle
  have hmain := prob_lossySelectionMatrix_mul_sparseGaussianMatrix_isRestrictedIsometry
    hJ S hn hK hm' hm'm hm'₀ hm'₀m' hδ0 hδ1 hS'j hv (by rwa [hμ_eq, hk'_eq])
  rwa [hμ_eq, hk'_eq] at hmain

/-- Scaled and rescaled row-submatrix RIP under arbitrary active-entry variance $v = 1 / s$: when
active entries of $\mathbf{\Phi}_{S, G}$ have variance $v = 1 / s$ ($s \ge 1$) and the received
submatrix $\mathbf{\Phi}_r \mathbf{\Phi}_{S, G}$ has $m'_0 = k' m' \ge 1$ active entries per
column, for $m > c_4 \ln n$, with probability exceeding $1 - \exp(-c_3 m)$:
1. $\mathbf{\Phi}_r \mathbf{\Phi}_{S, G}$ satisfies $(m'_0 / s)$-scaled RIP,
2. $\sqrt{s / m'_0} (\mathbf{\Phi}_r \mathbf{\Phi}_{S, G})$ satisfies unscaled RIP($K, \delta_K$),
   and
3. when $m'_0 = s$ (in particular $v = 1/n$ with $m'_0 = n$, or $v = 1/m'_0$),
   $\mathbf{\Phi}_r \mathbf{\Phi}_{S, G}$ satisfies unscaled RIP($K, \delta_K$) directly. -/
theorem prob_lossySelectionMatrix_mul_sparseGaussianMatrix_of_var_inv {m' m n K m'₀ s : ℕ}
    {J : Fin m' → Fin m} (hJ : Function.Injective J)
    (S : Fin n → Finset (Fin m)) (hn : 2 < n) (hK : 0 < K) (hm' : 1 ≤ m') (hm'm : m' ≤ m)
    (hm'₀ : 1 ≤ m'₀) (hm'₀m' : m'₀ ≤ m') (hs : 1 ≤ s)
    {δK : ℝ} (hδ0 : 0 < δK) (hδ1 : δK < 1)
    (hS'j : ∀ j : Fin n, (Finset.univ.filter fun i' : Fin m' ↦ J i' ∈ S j).card = m'₀)
    {v : ℝ≥0} (hv : (v : ℝ) = 1 / (s : ℝ))
    (hm : (m : ℝ) >
      (252 * (K : ℝ) ^ 2 / (((m' : ℝ) / (m : ℝ)) * (((m'₀ : ℝ) / (m' : ℝ)) * δK ^ 2))) *
        Real.log n) :
    let c₃ : ℝ := ((m' : ℝ) / (m : ℝ)) * (((m'₀ : ℝ) / (m' : ℝ)) * δK ^ 2 / (84 * (K : ℝ) ^ 2))
    let C : ℝ := (m'₀ : ℝ) / (s : ℝ)
    (gaussianMatrixMeasure m n v).real
        {G |
          (lossySelectionMatrix J * sparseGaussianMatrix S G).IsScaledRestrictedIsometry C K δK} >
      1 - Real.exp (-(c₃ * (m : ℝ))) ∧
    (gaussianMatrixMeasure m n v).real
        {G | ((Real.sqrt C)⁻¹ •
          (lossySelectionMatrix J * sparseGaussianMatrix S G)).IsRestrictedIsometry K δK} >
      1 - Real.exp (-(c₃ * (m : ℝ))) ∧
    (m'₀ = s →
      (gaussianMatrixMeasure m n v).real
          {G | (lossySelectionMatrix J * sparseGaussianMatrix S G).IsRestrictedIsometry K δK} >
        1 - Real.exp (-(c₃ * (m : ℝ)))) := by
  dsimp only
  have hm'₀_pos : (0 : ℝ) < (m'₀ : ℝ) := Nat.cast_pos.mpr hm'₀
  have hs_pos : (0 : ℝ) < (s : ℝ) := Nat.cast_pos.mpr hs
  set C : ℝ := (m'₀ : ℝ) / (s : ℝ)
  have hC_pos : 0 < C := by positivity
  let v₀ : ℝ≥0 := ⟨1 / (m'₀ : ℝ), by positivity⟩
  have hv₀ : (v₀ : ℝ) = 1 / (m'₀ : ℝ) := rfl
  have hbase := prob_lossySelectionMatrix_mul_sparseGaussianMatrix_isRestrictedIsometry
    hJ S hn hK hm' hm'm hm'₀ hm'₀m' hδ0 hδ1 hS'j hv₀ hm
  let T : (Fin m → Fin n → ℝ) → (Fin m → Fin n → ℝ) :=
    fun G i j ↦ Real.sqrt C * G i j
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
    rw [Real.sq_sqrt hC_pos.le, hv₀, hv]
    dsimp [C]
    field_simp [hs_pos.ne', hm'₀_pos.ne']
  have hmul_smul : ∀ G : Fin m → Fin n → ℝ,
      lossySelectionMatrix J * sparseGaussianMatrix S (T G) =
        Real.sqrt C • (lossySelectionMatrix J * sparseGaussianMatrix S G) := by
    intro G
    rw [lossySelectionMatrix_mul_sparseGaussianMatrix J S (T G),
      lossySelectionMatrix_mul_sparseGaussianMatrix J S G]
    ext i' j
    simp only [T, sparseGaussianMatrix_apply, Matrix.smul_apply, smul_eq_mul]
    split_ifs <;> ring
  have hsub1 : {G | (lossySelectionMatrix J * sparseGaussianMatrix S G).IsRestrictedIsometry K δK} ⊆
      T ⁻¹' {G |
        (lossySelectionMatrix J * sparseGaussianMatrix S G).IsScaledRestrictedIsometry C K δK} := by
    intro G hG
    simp only [Set.mem_ofPred_eq] at hG
    simp only [Set.mem_preimage, Set.mem_ofPred_eq]
    have hsm := hG.isScaledRestrictedIsometry_smul (Real.sqrt_ne_zero'.mpr hC_pos)
    rw [hmul_smul G]
    rwa [Real.sq_sqrt hC_pos.le] at hsm
  have hcont : Continuous
      (fun G : Fin m → Fin n → ℝ ↦ lossySelectionMatrix J * sparseGaussianMatrix S G) :=
    continuous_const.matrix_mul (continuous_sparseGaussianMatrix S)
  have hscaled_meas : MeasurableSet
      {G : Fin m → Fin n → ℝ |
        (lossySelectionMatrix J * sparseGaussianMatrix S G).IsScaledRestrictedIsometry C K δK} :=
    measurableSet_preimage_isScaledRestrictedIsometry hcont C K δK
  have hprob1 : (gaussianMatrixMeasure m n v).real
      {G |
        (lossySelectionMatrix J * sparseGaussianMatrix S G).IsScaledRestrictedIsometry C K δK} >
      1 - Real.exp
        (-((((m' : ℝ) / (m : ℝ)) * (((m'₀ : ℝ) / (m' : ℝ)) * δK ^ 2 / (84 * (K : ℝ) ^ 2))) *
          (m : ℝ))) := by
    rw [← hmap, map_measureReal_apply hT_meas hscaled_meas]
    exact hbase.trans_le (measureReal_mono hsub1)
  have hprob2 : (gaussianMatrixMeasure m n v).real
      {G | ((Real.sqrt C)⁻¹ •
        (lossySelectionMatrix J * sparseGaussianMatrix S G)).IsRestrictedIsometry K δK} >
      1 - Real.exp
        (-((((m' : ℝ) / (m : ℝ)) * (((m'₀ : ℝ) / (m' : ℝ)) * δK ^ 2 / (84 * (K : ℝ) ^ 2))) *
          (m : ℝ))) :=
    hprob1.trans_le (measureReal_mono fun _ hG ↦ hG.isRestrictedIsometry_inv_sqrt)
  refine ⟨hprob1, hprob2, fun heq ↦ ?_⟩
  subst heq
  exact prob_lossySelectionMatrix_mul_sparseGaussianMatrix_isRestrictedIsometry
    hJ S hn hK hm' hm'm hm'₀ hm'₀m' hδ0 hδ1 hS'j hv hm

/-- Random-packet-loss Fubini version of row-submatrix RIP: for any probability measure `μJ` on a
finite family of injective reception maps `J : β → Fin m' → Fin m` whose received column supports
all have cardinality `m'₀`, on the product space `μJ.prod (gaussianMatrixMeasure m n v)` with
active-entry variance $v = 1 / m'_0$, $\mathbf{\Phi}_{r, J(b)} \mathbf{\Phi}_{S, G}$ satisfies
RIP($K, \delta_K$) with probability exceeding $1 - \exp(-c_3 m)$. -/
theorem prob_prod_lossySelectionMatrix_mul_sparseGaussianMatrix
    {β : Type*} [Finite β] [MeasurableSpace β] [MeasurableSingletonClass β]
    (μJ : Measure β) [IsProbabilityMeasure μJ]
    {m' m n K m'₀ : ℕ} (J : β → Fin m' → Fin m) (hJ : ∀ b : β, Function.Injective (J b))
    (S : Fin n → Finset (Fin m)) (hn : 2 < n) (hK : 0 < K) (hm' : 1 ≤ m') (hm'm : m' ≤ m)
    (hm'₀ : 1 ≤ m'₀) (hm'₀m' : m'₀ ≤ m') {δK : ℝ} (hδ0 : 0 < δK) (hδ1 : δK < 1)
    (hS'j : ∀ b : β, ∀ j : Fin n,
      (Finset.univ.filter fun i' : Fin m' ↦ J b i' ∈ S j).card = m'₀)
    {v : ℝ≥0} (hv : (v : ℝ) = 1 / (m'₀ : ℝ))
    (hm : (m : ℝ) >
      (252 * (K : ℝ) ^ 2 / (((m' : ℝ) / (m : ℝ)) * (((m'₀ : ℝ) / (m' : ℝ)) * δK ^ 2))) *
        Real.log n) :
    (μJ.prod (gaussianMatrixMeasure m n v)).real
        {p | (lossySelectionMatrix (J p.1) * sparseGaussianMatrix S p.2).IsRestrictedIsometry
          K δK} >
      1 - Real.exp
        (-((((m' : ℝ) / (m : ℝ)) * (((m'₀ : ℝ) / (m' : ℝ)) * δK ^ 2 / (84 * (K : ℝ) ^ 2))) *
          (m : ℝ))) :=
  prob_prod_isRestrictedIsometry_gt μJ (gaussianMatrixMeasure m n v)
    (fun b G ↦ lossySelectionMatrix (J b) * sparseGaussianMatrix S G)
    (fun _ ↦ continuous_const.matrix_mul (continuous_sparseGaussianMatrix S)) K δK
    fun b ↦ prob_lossySelectionMatrix_mul_sparseGaussianMatrix_isRestrictedIsometry
      (hJ b) S hn hK hm' hm'm hm'₀ hm'₀m' hδ0 hδ1 (hS'j b) hv hm

end SubmatrixRIP

/-! ### 2. End-to-end IoT signal recovery and non-diagonal Walsh–Hadamard witness -/

section EndToEndIoTRecovery

/-- End-to-end probabilistic IoT signal recovery under an arbitrary orthogonal basis
$\mathbf{\Psi} \in O(N)$: if $\mathbf{\Phi}_r = \mathrm{lossySelectionMatrix}\,J$ models
receiving $M$ out of $M_s$ transmitted samples without duplication ($\mu = M / M_s > 0$) and
$\mathbf{\Phi}_s(G) = \mathbf{\Phi}_{S, G} \mathbf{\Psi}^\top$ has received column sparsity
$M_0 = k' M \ge 1$ and active-entry variance $v = 1 / M_0$, then whenever $M_s > c_4 \ln N$, with
probability exceeding $1 - \exp(-c_3 M_s)$ over $G$, $\mathbf{\Phi}_r \mathbf{\Phi}_s(G)$ satisfies
$\mathbf{\Psi}$-RIP of order $2K$ with constant $\delta_{2K} < \sqrt{2} - 1$, and every $K$-sparse
transform vector $\mathbf{s}$ (with signal $\mathbf{x} = \mathbf{\Psi}\mathbf{s}$) is uniquely
recovered with zero relative recovery error from
$\mathbf{y} = \mathbf{\Phi}_r(\mathbf{\Phi}_s(G)(\mathbf{\Psi}\mathbf{s}))$ via basis pursuit. -/
theorem prob_iot_exact_recovery_orthogonal_basis
    {M M_s N K M₀ : ℕ} {J : Fin M → Fin M_s} (hJ : Function.Injective J)
    (S : Fin N → Finset (Fin M_s)) {Ψ : Matrix (Fin N) (Fin N) ℝ}
    (hΨ : Ψ ∈ Matrix.orthogonalGroup (Fin N) ℝ)
    (hN : 2 < N) (hK : 0 < K) (hM : 1 ≤ M) (hMMs : M ≤ M_s)
    (hM₀ : 1 ≤ M₀) (hM₀M : M₀ ≤ M) {δ2K : ℝ} (hδ0 : 0 < δ2K) (hδ2K : δ2K < Real.sqrt 2 - 1)
    (hS'j : ∀ j : Fin N, (Finset.univ.filter fun i' : Fin M ↦ J i' ∈ S j).card = M₀)
    {v : ℝ≥0} (hv : (v : ℝ) = 1 / (M₀ : ℝ))
    (hMs : (M_s : ℝ) >
      (252 * ((2 * K : ℕ) : ℝ) ^ 2 /
        (((M : ℝ) / (M_s : ℝ)) * (((M₀ : ℝ) / (M : ℝ)) * δ2K ^ 2))) * Real.log N) :
    (gaussianMatrixMeasure M_s N v).real
        {G | IsPsiRestrictedIsometry (lossySelectionMatrix J * (sparseGaussianMatrix S G * Ψᵀ)) Ψ
            (2 * K) δ2K ∧
          ∀ {s sHat : Fin N → ℝ}, Matrix.IsSparseVec K s →
            IsL1MinSolution ((lossySelectionMatrix J * (sparseGaussianMatrix S G * Ψᵀ)) * Ψ)
              (receivedMeasurement (lossySelectionMatrix J) (sparseGaussianMatrix S G * Ψᵀ) Ψ s)
              sHat →
            sHat = s ∧ relativeRecoveryError (Ψ *ᵥ s) (Ψ *ᵥ sHat) = 0} >
      1 - Real.exp
        (-((((M : ℝ) / (M_s : ℝ)) *
          (((M₀ : ℝ) / (M : ℝ)) * δ2K ^ 2 / (84 * ((2 * K : ℕ) : ℝ) ^ 2))) * (M_s : ℝ))) := by
  have h2K : 0 < 2 * K := by omega
  have hlt1 : δ2K < 1 := by
    have hsq2 : Real.sqrt 2 < 2 := (Real.sqrt_lt' (by norm_num)).2 (by norm_num)
    linarith
  have hcor := prob_lossySelectionMatrix_mul_sparseGaussianMatrix_isRestrictedIsometry
    hJ S hN h2K hM hMMs hM₀ hM₀M hδ0 hlt1 hS'j hv hMs
  have hTMul : Ψᵀ * Ψ = 1 := (Matrix.mem_orthogonalGroup_iff' (Fin N) ℝ).mp hΨ
  have hsub : {G : Fin M_s → Fin N → ℝ |
      (lossySelectionMatrix J * sparseGaussianMatrix S G).IsRestrictedIsometry (2 * K) δ2K} ⊆
      {G : Fin M_s → Fin N → ℝ |
        IsPsiRestrictedIsometry (lossySelectionMatrix J * (sparseGaussianMatrix S G * Ψᵀ)) Ψ
            (2 * K) δ2K ∧
          ∀ {s sHat : Fin N → ℝ}, Matrix.IsSparseVec K s →
            IsL1MinSolution ((lossySelectionMatrix J * (sparseGaussianMatrix S G * Ψᵀ)) * Ψ)
              (receivedMeasurement (lossySelectionMatrix J) (sparseGaussianMatrix S G * Ψᵀ) Ψ s)
              sHat →
            sHat = s ∧ relativeRecoveryError (Ψ *ᵥ s) (Ψ *ᵥ sHat) = 0} := by
    intro G hG
    simp only [Set.mem_ofPred_eq] at hG ⊢
    have heq : (lossySelectionMatrix J * (sparseGaussianMatrix S G * Ψᵀ)) * Ψ =
        lossySelectionMatrix J * sparseGaussianMatrix S G := by
      rw [Matrix.mul_assoc, Matrix.mul_assoc, hTMul, Matrix.mul_one]
    have hPsiRIP : IsPsiRestrictedIsometry
        (lossySelectionMatrix J * (sparseGaussianMatrix S G * Ψᵀ)) Ψ (2 * K) δ2K := by
      rw [isPsiRestrictedIsometry_iff_mul _ hΨ (2 * K) δ2K, heq]
      exact hG
    refine ⟨hPsiRIP, fun hs hsHat ↦ ?_⟩
    exact psiRestrictedIsometry_l1Min_exact_recovery
      (lossySelectionMatrix J) (sparseGaussianMatrix S G * Ψᵀ) hΨ hPsiRIP hK hδ2K hs hsHat
  exact hcor.trans_le (measureReal_mono hsub)

/-- Normalized $4 \times 4$ Walsh–Hadamard orthogonal transform matrix $\frac{1}{2} H_4 \in O(4)$,
whose entries are all $\pm \frac{1}{2}$ so that basis vectors in the transform domain have dense
support across all $4$ coordinates in the canonical domain. -/
noncomputable def hadamardFourOrthogonal : Matrix (Fin 4) (Fin 4) ℝ :=
  Matrix.of
    ![![(1 / 2 : ℝ), 1 / 2, 1 / 2, 1 / 2],
      ![1 / 2, -(1 / 2), 1 / 2, -(1 / 2)],
      ![1 / 2, 1 / 2, -(1 / 2), -(1 / 2)],
      ![1 / 2, -(1 / 2), -(1 / 2), 1 / 2]]

/-- Definitional unfolding of `hadamardFourOrthogonal`. -/
lemma hadamardFourOrthogonal_def :
    hadamardFourOrthogonal = Matrix.of
      ![![(1 / 2 : ℝ), 1 / 2, 1 / 2, 1 / 2],
        ![1 / 2, -(1 / 2), 1 / 2, -(1 / 2)],
        ![1 / 2, 1 / 2, -(1 / 2), -(1 / 2)],
        ![1 / 2, -(1 / 2), -(1 / 2), 1 / 2]] := by rfl

@[simp, grind =]
lemma hadamardFourOrthogonal_apply (i j : Fin 4) :
    hadamardFourOrthogonal i j =
      (![![(1 / 2 : ℝ), 1 / 2, 1 / 2, 1 / 2],
        ![1 / 2, -(1 / 2), 1 / 2, -(1 / 2)],
        ![1 / 2, 1 / 2, -(1 / 2), -(1 / 2)],
        ![1 / 2, -(1 / 2), -(1 / 2), 1 / 2]] : Fin 4 → Fin 4 → ℝ) i j := by rfl

/-- `hadamardFourOrthogonal` belongs to `Matrix.orthogonalGroup (Fin 4) ℝ`. -/
theorem hadamardFourOrthogonal_mem_orthogonalGroup :
    hadamardFourOrthogonal ∈ Matrix.orthogonalGroup (Fin 4) ℝ := by
  rw [Matrix.mem_orthogonalGroup_iff]
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [Matrix.mul_apply, Fin.sum_univ_four] <;> norm_num

/-- Every entry of `hadamardFourOrthogonal` is nonzero, confirming that `hadamardFourOrthogonal`
is non-diagonal and maximally incoherent with the canonical basis. -/
theorem hadamardFourOrthogonal_entry_ne_zero (i j : Fin 4) :
    hadamardFourOrthogonal i j ≠ 0 := by
  fin_cases i <;> fin_cases j <;> simp

/-- Joint intended-domain witness across all system and probabilistic RIP components: on a
concrete non-degenerate compressive IoT system (`N = 4 > 2` sensors, sparsity order `K = 1`,
`M = 37000` received out of `M_s = 74000` transmitted samples, `M₀ = 18500` active entries per
received column, distortion `δ2K = 1 / 3 < √2 - 1`, and non-diagonal orthogonal transform
`Ψ = hadamardFourOrthogonal ∈ O(4)`), every hypothesis is jointly satisfied, there exists a
canonical-domain-dense signal `x₀ = Ψ *ᵥ s₀` (`l0Norm x₀ = 4`, `Matrix.IsSparseVec 1 s₀`), the
row-submatrix RIP probability strictly exceeds `0`, and there exists a concrete source-coding
matrix `Φ_s` satisfying `Ψ`-RIP of order `2` and uniquely recovering every `1`-sparse transform
signal via basis pursuit. -/
theorem intended_domain_joint_witness :
    ∃ (N K M M_s M₀ : ℕ) (δ2K : ℝ) (J : Fin M → Fin M_s)
      (S : Fin N → Finset (Fin M_s)) (Ψ : Matrix (Fin N) (Fin N) ℝ) (v : ℝ≥0)
      (s₀ : Fin N → ℝ),
      N = 4 ∧ K = 1 ∧ M = 37000 ∧ M_s = 74000 ∧ M₀ = 18500 ∧ δ2K = 1 / 3 ∧
      Ψ ∈ Matrix.orthogonalGroup (Fin N) ℝ ∧ (∀ i j : Fin N, Ψ i j ≠ 0) ∧
      Matrix.IsSparseVec K s₀ ∧ l0Norm (Ψ *ᵥ s₀) = N ∧
      2 < N ∧ 0 < K ∧ 1 ≤ M ∧ M ≤ M_s ∧ 1 ≤ M₀ ∧ M₀ ≤ M ∧
      0 < δ2K ∧ δ2K < Real.sqrt 2 - 1 ∧ Function.Injective J ∧
      (∀ j : Fin N, (Finset.univ.filter fun i' : Fin M ↦ J i' ∈ S j).card = M₀) ∧
      (v : ℝ) = 1 / (M₀ : ℝ) ∧
      (gaussianMatrixMeasure M_s N v).real
          {G | (lossySelectionMatrix J * sparseGaussianMatrix S G).IsRestrictedIsometry
            (2 * K) δ2K} > 0 ∧
      ∃ Φ_s : Matrix (Fin M_s) (Fin N) ℝ,
        IsPsiRestrictedIsometry (lossySelectionMatrix J * Φ_s) Ψ (2 * K) δ2K ∧
        ∀ {s sHat : Fin N → ℝ}, Matrix.IsSparseVec K s →
          IsL1MinSolution ((lossySelectionMatrix J * Φ_s) * Ψ)
            (receivedMeasurement (lossySelectionMatrix J) Φ_s Ψ s) sHat →
          sHat = s ∧ relativeRecoveryError (Ψ *ᵥ s) (Ψ *ᵥ sHat) = 0 := by
  let J : Fin 37000 → Fin 74000 := fun i ↦ ⟨2 * i.1, by omega⟩
  let S : Fin 4 → Finset (Fin 74000) := fun _ ↦ Finset.univ.filter fun p : Fin 74000 ↦ p.1 < 37000
  let v : ℝ≥0 := ⟨1 / ((18500 : ℕ) : ℝ), by positivity⟩
  let s₀ : Fin 4 → ℝ := ![(2 : ℝ), 0, 0, 0]
  have hv : (v : ℝ) = 1 / ((18500 : ℕ) : ℝ) := rfl
  have hN : 2 < 4 := by omega
  have hK : 0 < 1 := by omega
  have hM : 1 ≤ 37000 := by omega
  have hMMs : 37000 ≤ 74000 := by omega
  have hM₀ : 1 ≤ 18500 := by omega
  have hM₀M : 18500 ≤ 37000 := by omega
  have hδ0 : (0 : ℝ) < 1 / 3 := by norm_num
  have hδ2K : (1 / 3 : ℝ) < Real.sqrt 2 - 1 := by
    have hsq : (4 / 3 : ℝ) < Real.sqrt 2 := (Real.lt_sqrt (by norm_num)).2 (by norm_num)
    linarith
  have hJ : Function.Injective J := fun i₁ i₂ h ↦ Fin.ext (by have := Fin.mk.inj h; omega)
  have hS'j : ∀ j : Fin 4, (Finset.univ.filter fun i' : Fin 37000 ↦ J i' ∈ S j).card = 18500 := by
    intro j
    have heq : (Finset.univ.filter fun i' : Fin 37000 ↦ J i' ∈ S j) =
        Finset.univ.filter fun i' : Fin 37000 ↦ i'.1 < 18500 := by
      ext i'
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, S, J]
      omega
    rw [heq]
    have hfilter : (Finset.univ.filter fun i' : Fin 37000 ↦ i'.1 < 18500) =
        (Finset.univ : Finset (Fin 18500)).map
          ⟨fun k : Fin 18500 ↦ ⟨k.1, lt_of_lt_of_le k.2 hM₀M⟩,
            fun k₁ k₂ h ↦ Fin.ext (Fin.mk.inj h)⟩ := by
      ext i'
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_map]
      exact ⟨fun hi' ↦ ⟨⟨i'.1, hi'⟩, Fin.ext rfl⟩, fun ⟨k, hk⟩ ↦ hk ▸ k.2⟩
    rw [hfilter, Finset.card_map, Finset.card_fin]
  have hMs : ((74000 : ℕ) : ℝ) >
      (252 * ((2 * 1 : ℕ) : ℝ) ^ 2 /
        ((((37000 : ℕ) : ℝ) / ((74000 : ℕ) : ℝ)) *
          ((((18500 : ℕ) : ℝ) / ((37000 : ℕ) : ℝ)) * (1 / 3 : ℝ) ^ 2))) * Real.log (4 : ℕ) := by
    have hcoeff : (252 * ((2 * 1 : ℕ) : ℝ) ^ 2 /
        ((((37000 : ℕ) : ℝ) / ((74000 : ℕ) : ℝ)) *
          ((((18500 : ℕ) : ℝ) / ((37000 : ℕ) : ℝ)) * (1 / 3 : ℝ) ^ 2))) = 36288 := by norm_num
    have hlog4 : Real.log ((4 : ℕ) : ℝ) < 2 := by
      have h4 : ((4 : ℕ) : ℝ) < Real.exp 2 := by
        have hexp1 : (2 : ℝ) < Real.exp 1 := by linarith [Real.add_one_lt_exp one_ne_zero]
        calc ((4 : ℕ) : ℝ)
          _ = 2 * 2 := by norm_num
          _ < Real.exp 1 * Real.exp 1 := mul_lt_mul hexp1 hexp1.le zero_lt_two (by positivity)
          _ = Real.exp 2 := by rw [← Real.exp_add]; norm_num
      rw [Real.log_lt_iff_lt_exp (by norm_num)]
      exact h4
    rw [hcoeff]
    have hm_val : ((74000 : ℕ) : ℝ) = 74000 := by norm_num
    nlinarith
  have hs₀_sp : Matrix.IsSparseVec 1 s₀ := by
    refine ⟨{0}, by simp, fun j hj ↦ ?_⟩
    rw [Finset.mem_singleton] at hj
    fin_cases j
    · exact absurd rfl hj
    · simp [s₀]
    · simp [s₀]
    · simp [s₀]
  have hx₀_dense : l0Norm (hadamardFourOrthogonal *ᵥ s₀) = 4 := by
    rw [l0Norm_def]
    have hsupp : Matrix.sparseSupport (hadamardFourOrthogonal *ᵥ s₀) = Finset.univ := by
      ext i
      simp only [Matrix.mem_sparseSupport_iff, Finset.mem_univ, iff_true]
      fin_cases i <;>
        simp [s₀, Matrix.mulVec, dotProduct, Fin.sum_univ_four]
    rw [hsupp, Finset.card_fin]
  have hΨ := hadamardFourOrthogonal_mem_orthogonalGroup
  have hrec := prob_iot_exact_recovery_orthogonal_basis hJ S hΨ hN hK hM hMMs hM₀ hM₀M hδ0 hδ2K
    hS'j hv hMs
  set p := 1 - Real.exp
    (-(((((37000 : ℕ) : ℝ) / ((74000 : ℕ) : ℝ)) *
      ((((18500 : ℕ) : ℝ) / ((37000 : ℕ) : ℝ)) * (1 / 3 : ℝ) ^ 2 /
        (84 * ((2 * 1 : ℕ) : ℝ) ^ 2))) * ((74000 : ℕ) : ℝ)))
  have hp_pos : 0 < p := by
    have hrate : 0 < ((((37000 : ℕ) : ℝ) / ((74000 : ℕ) : ℝ)) *
        ((((18500 : ℕ) : ℝ) / ((37000 : ℕ) : ℝ)) * (1 / 3 : ℝ) ^ 2 /
          (84 * ((2 * 1 : ℕ) : ℝ) ^ 2))) * ((74000 : ℕ) : ℝ) := by norm_num
    have hexp1 : Real.exp (-(((((37000 : ℕ) : ℝ) / ((74000 : ℕ) : ℝ)) *
        ((((18500 : ℕ) : ℝ) / ((37000 : ℕ) : ℝ)) * (1 / 3 : ℝ) ^ 2 /
          (84 * ((2 * 1 : ℕ) : ℝ) ^ 2))) * ((74000 : ℕ) : ℝ))) < 1 :=
      Real.exp_lt_one_iff.mpr (by linarith)
    dsimp [p]
    linarith
  have hrip_prob : (gaussianMatrixMeasure 74000 4 v).real
      {G | (lossySelectionMatrix J * sparseGaussianMatrix S G).IsRestrictedIsometry (2 * 1)
        (1 / 3)} > 0 :=
    hp_pos.trans (prob_lossySelectionMatrix_mul_sparseGaussianMatrix_isRestrictedIsometry
      hJ S hN (by omega) hM hMMs hM₀ hM₀M hδ0 (by norm_num) hS'j hv hMs)
  have hpos_meas : (gaussianMatrixMeasure 74000 4 v)
      {G | IsPsiRestrictedIsometry
          (lossySelectionMatrix J * (sparseGaussianMatrix S G * hadamardFourOrthogonalᵀ))
          hadamardFourOrthogonal (2 * 1) (1 / 3) ∧
        ∀ {s sHat : Fin 4 → ℝ}, Matrix.IsSparseVec 1 s →
          IsL1MinSolution
            ((lossySelectionMatrix J * (sparseGaussianMatrix S G * hadamardFourOrthogonalᵀ)) *
              hadamardFourOrthogonal)
            (receivedMeasurement (lossySelectionMatrix J)
              (sparseGaussianMatrix S G * hadamardFourOrthogonalᵀ) hadamardFourOrthogonal s)
            sHat →
          sHat = s ∧
            relativeRecoveryError (hadamardFourOrthogonal *ᵥ s)
              (hadamardFourOrthogonal *ᵥ sHat) = 0} ≠ 0 := by
    intro hzero
    have hreal0 : (gaussianMatrixMeasure 74000 4 v).real
        {G | IsPsiRestrictedIsometry
            (lossySelectionMatrix J * (sparseGaussianMatrix S G * hadamardFourOrthogonalᵀ))
            hadamardFourOrthogonal (2 * 1) (1 / 3) ∧
          ∀ {s sHat : Fin 4 → ℝ}, Matrix.IsSparseVec 1 s →
            IsL1MinSolution
              ((lossySelectionMatrix J * (sparseGaussianMatrix S G * hadamardFourOrthogonalᵀ)) *
                hadamardFourOrthogonal)
              (receivedMeasurement (lossySelectionMatrix J)
                (sparseGaussianMatrix S G * hadamardFourOrthogonalᵀ) hadamardFourOrthogonal s)
              sHat →
            sHat = s ∧
              relativeRecoveryError (hadamardFourOrthogonal *ᵥ s)
                (hadamardFourOrthogonal *ᵥ sHat) = 0} = 0 := by
      rw [Measure.real, hzero, ENNReal.toReal_zero]
    have hrec_pos := hp_pos.trans hrec
    linarith
  obtain ⟨G, hG⟩ := nonempty_of_measure_ne_zero hpos_meas
  simp only [Set.mem_ofPred_eq] at hG
  exact ⟨4, 1, 37000, 74000, 18500, 1 / 3, J, S, hadamardFourOrthogonal, v, s₀,
    rfl, rfl, rfl, rfl, rfl, rfl, hΨ, hadamardFourOrthogonal_entry_ne_zero, hs₀_sp, hx₀_dense,
    hN, hK, hM, hMMs, hM₀, hM₀M, hδ0, hδ2K, hJ, hS'j, hv, hrip_prob,
    ⟨sparseGaussianMatrix S G * hadamardFourOrthogonalᵀ, hG.1, hG.2⟩⟩

end EndToEndIoTRecovery

end Papers.arxiv_2106_00509
