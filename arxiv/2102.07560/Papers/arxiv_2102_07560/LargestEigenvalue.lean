module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: M. Rajesh Kannan, Navish Kumar,
   Shivaramakrishna Pragada, "Bounds for the extremal eigenvalues of gain Laplacian matrices",
   arXiv:2102.07560, https://arxiv.org/abs/2102.07560, DOI:
   https://doi.org/10.1016/j.laa.2021.05.009. Original paper copyright (c) 2021 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import PaperLib.Analysis.Matrix.HermitianExtremal
public import Papers.arxiv_2102_07560.PrelimGraph

/-!
# Upper and Asymptotic Bounds for the Largest Gain Laplacian Eigenvalue

Formalizes Section 5 (`\label{sec:largest-eig-bounds}`, `lines 676–841`) of M. Rajesh Kannan,
Navish Kumar, and Shivaramakrishna Pragada, *Bounds for the extremal eigenvalues of gain Laplacian
matrices* (`Extremal-eig-lap-03-05.tex`, `arXiv:2102.07560`).

## Main declarations

All declarations live in `namespace Papers.«arxiv-2102.07560»`.

- **Lemma 5.1, Theorem 5.2, and Corollary 5.3 (power diagonal bounds and inverse limit)**:
  `rpow_sup'_re_pow_lapMatrix_diag_le_maxLapEigenvalue`,
  `tendsto_rpow_sup'_re_pow_lapMatrix_diag`,
  `posDef_lapMatrix_of_minLapEigenvalue_pos`,
  `posDef_lapMatrix_of_connected_not_isBalanced`,
  `tendsto_neg_rpow_sup'_re_inv_pow_lapMatrix_diag_of_pos`,
  `tendsto_neg_rpow_sup'_re_inv_pow_lapMatrix_diag`.
- **Lemma 5.4 and Theorem 5.5 (signless comparison and similarity-Gershgorin bounds)**:
  `maxLapEigenvalue_le_maxLapEigenvalue_negOne`,
  `maxLapEigenvalue_eq_maxLapEigenvalue_negOne_iff`,
  `maxLapEigenvalue_le_sup'_degree_add_similarity`,
  `isSwitchingEquiv_negOne_of_eq_sup'_degree_add_similarity`.
- **Generalized $2$-degrees and Remark 5.1 (`\label{rem-inv-mat}`)**:
  `genTwoDegM`, `genTwoDegM_zero`, `genTwoDegM_succ`,
  `genTwoDegM_nonneg`, `degree_add_genTwoDegM_pos`,
  `genTwoDegN`, `genTwoDegN_zero`, `genTwoDegN_succ`,
  `genTwoDegN_nonneg`, `genTwoDegN_pos`,
  `degree_add_genTwoDegN_sub_pos`,
  `genTwoDegL`, `genTwoDegL_zero`, `genTwoDegL_one`, `genTwoDegL_add_two`,
  `maxLapEigenvalue_le_sup'_degree_add_avgTwoDegree_verts`,
  `maxLapEigenvalue_le_sup'_degree_add_genTwoDegM`,
  `maxLapEigenvalue_le_sup'_degree_add_genTwoDegN`,
  `maxLapEigenvalue_le_sup'_degree_add_genTwoDegL_of_pos`,
  `maxLapEigenvalue_le_sup'_degree_add_genTwoDegL_two`,
  `maxLapEigenvalue_le_sup'_degree_add_abs_genTwoDegL`.
- **Theorem 5.6 (`\label{trace-bound}`) and `(K_n, 1)` attainment**:
  `traceVarianceBound_lapMatrix_le_maxLapEigenvalue`,
  `tendsto_traceVarianceBound_lapMatrix`,
  `traceVarianceBound_lapMatrix_eq_maxLapEigenvalue_iff`,
  `completeGraph_one_lapMatrix_sq`,
  `completeGraph_one_lapMatrix_pow`,
  `completeGraph_one_trace_lapMatrix_pow`,
  `completeGraph_one_traceVarianceBound`,
  `completeGraph_one_maxLapEigenvalue`,
  `completeGraph_one_traceVarianceBound_eq_maxLapEigenvalue`.

## Source correspondence

Corresponds to `Extremal-eig-lap-03-05.tex`, Section 5
(`\label{sec:largest-eig-bounds}`, `lines 676–841`):
- Lemma 5.1 (`\label{lemma:diagonal-L-k}`, `lines 682–688`):
  `rpow_sup'_re_pow_lapMatrix_diag_le_maxLapEigenvalue`.
- Theorem 5.2 (`\label{thm:diag-elem}`, `lines 694–728`):
  `tendsto_rpow_sup'_re_pow_lapMatrix_diag`.
- Corollary 5.3 (`lines 730–735`, unbalanced inverse diagonal limit):
  `posDef_lapMatrix_of_minLapEigenvalue_pos`,
  `posDef_lapMatrix_of_connected_not_isBalanced`,
  `tendsto_neg_rpow_sup'_re_inv_pow_lapMatrix_diag_of_pos`,
  `tendsto_neg_rpow_sup'_re_inv_pow_lapMatrix_diag`.
- Lemma 5.4 (`\label{lemma:phi-psi}`, `lines 738–740`):
  `maxLapEigenvalue_le_maxLapEigenvalue_negOne`,
  `maxLapEigenvalue_eq_maxLapEigenvalue_negOne_iff`.
- Theorem 5.5 (`\label{theorem:avg-2-degree}`, `lines 742–762`):
  `maxLapEigenvalue_le_sup'_degree_add_similarity`,
  `isSwitchingEquiv_negOne_of_eq_sup'_degree_add_similarity`.
- Generalized $2$-degrees and Remark 5.1 (`\label{rem-inv-mat}`, `lines 763–790`):
  `genTwoDegM`, `genTwoDegN`, `genTwoDegL`,
  `maxLapEigenvalue_le_sup'_degree_add_avgTwoDegree_verts`,
  `maxLapEigenvalue_le_sup'_degree_add_genTwoDegM`,
  `maxLapEigenvalue_le_sup'_degree_add_genTwoDegN`,
  `maxLapEigenvalue_le_sup'_degree_add_genTwoDegL_of_pos`,
  `maxLapEigenvalue_le_sup'_degree_add_genTwoDegL_two`,
  `maxLapEigenvalue_le_sup'_degree_add_abs_genTwoDegL`.
- Theorem 5.6 (`\label{trace-bound}`, `lines 803–840`):
  `traceVarianceBound_lapMatrix_le_maxLapEigenvalue`,
  `tendsto_traceVarianceBound_lapMatrix`,
  `traceVarianceBound_lapMatrix_eq_maxLapEigenvalue_iff`,
  `completeGraph_one_traceVarianceBound_eq_maxLapEigenvalue`.

## Formalization notes

- In Remark 5.1(4) (`\label{rem-inv-mat}`, `lines 785–788`), the diagonal weights
  `c_i = d_i + l_i^{k-1} - l_i^{k-2}` need not stay positive or nonzero for `k ≥ 3` (for example,
  on `P_3` at `k = 3` the leaf weights vanish, and on `K_{1,3}` at `k = 3` the leaf weights are
  `-1`, giving `max_i (d_i + l_i^3) = 12 / 5 < 4 = λ_4(K_{1,3}, -)`). Repaired forms require
  positivity of `d_v + l_v^{k-1} - l_v^{k-2}`
  (`maxLapEigenvalue_le_sup'_degree_add_genTwoDegL_of_pos`, automatic at `k = 2` in
  `maxLapEigenvalue_le_sup'_degree_add_genTwoDegL_two`), or take absolute values `|c_j| / |c_i|`
  under nonvanishing (`maxLapEigenvalue_le_sup'_degree_add_abs_genTwoDegL`).
- In Theorem 5.6 (`\label{trace-bound}`, `line 839`), equality is stated as holding iff
  `λ_i(Φ) = λ_n(Φ)` for `i = 1, 2, ..., n - 1` (requiring all `n` eigenvalues to coincide),
  whereas equality in the underlying sum-of-squares step holds iff the `n - 1` largest eigenvalues
  coincide (`2 ≤ i ≤ n` in 1-based indexing, i.e. `1 ≤ i.1` in `Fin (Fintype.card V)`). In
  particular, `(K_n, 1)` (`n ≥ 2`) attains exact equality while having
  `λ_1 = 0 ≠ n = λ_2 = ... = λ_n`.
-/

public section

open scoped ComplexOrder Matrix

namespace Papers.arxiv_2102_07560

open SimpleGraph SimpleGraph.UnitGain

/-! ### 1. Matrix Power Diagonal Bounds, Limit Convergence, and Unbalanced Inverse Limit -/

section PowerDiagBounds

variable {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]

/-- For a nonempty complex unit gain graph `(G, φ)` and `1 ≤ k`, the `k`-th root of the maximum
diagonal entry of `(φ.lapMatrix ^ k)` is at most `φ.maxLapEigenvalue`. -/
theorem rpow_sup'_re_pow_lapMatrix_diag_le_maxLapEigenvalue [Nonempty V] (φ : G.UnitGain)
    {k : ℕ} (hk : 1 ≤ k) :
    (Finset.univ.sup' Finset.univ_nonempty fun i ↦ ((φ.lapMatrix ^ k) i i).re) ^ ((1 : ℝ) / k) ≤
      φ.maxLapEigenvalue := by
  rw [maxLapEigenvalue_def]
  simpa only [RCLike.re_to_complex] using
    φ.posSemidef_lapMatrix.rpow_sup'_re_pow_diag_le_eigenvaluesInc_last hk

/-- Asymptotic convergence of the `k`-th root of the maximum diagonal entry of `φ.lapMatrix ^ k`
to `φ.maxLapEigenvalue` for a nonempty complex unit gain graph. -/
theorem tendsto_rpow_sup'_re_pow_lapMatrix_diag [Nonempty V] (φ : G.UnitGain) :
    Filter.Tendsto
      (fun k : ℕ ↦
        (Finset.univ.sup' Finset.univ_nonempty fun i ↦ ((φ.lapMatrix ^ k) i i).re) ^ ((1 : ℝ) / k))
      Filter.atTop (nhds φ.maxLapEigenvalue) := by
  rw [maxLapEigenvalue_def]
  simpa only [RCLike.re_to_complex] using φ.posSemidef_lapMatrix.tendsto_rpow_sup'_re_pow_diag

/-- Whenever `0 < φ.minLapEigenvalue`, the gain Laplacian matrix `φ.lapMatrix` is positive
definite. -/
theorem posDef_lapMatrix_of_minLapEigenvalue_pos (φ : G.UnitGain)
    (hmin_pos : 0 < φ.minLapEigenvalue) : φ.lapMatrix.PosDef := by
  refine φ.posSemidef_lapMatrix.posDef_iff_mulVec_injective.mpr fun x y hxy ↦ ?_
  rw [← sub_eq_zero]
  have h0 : φ.lapMatrix *ᵥ (x - y) = 0 := by rw [Matrix.mulVec_sub, hxy, sub_self]
  have hray := φ.minLapEigenvalue_mul_le_rayleigh (x - y)
  have hre : (∑ u : V, ∑ v : V, if h : G.Adj u v then
      ‖(x - y) u - (φ.ofAdj h : ℂ) * (x - y) v‖ ^ 2 else 0) / 2 = 0 := by
    rw [← φ.re_dotProduct_star_lapMatrix_mulVec (x - y), h0, dotProduct_zero, Complex.zero_re]
  rw [hre] at hray
  have hsum_nn : 0 ≤ ∑ v : V, ‖(x - y) v‖ ^ 2 := Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
  have hsum_le0 : ∑ v : V, ‖(x - y) v‖ ^ 2 ≤ 0 := by nlinarith
  have hsum_eq : ∑ v : V, ‖(x - y) v‖ ^ 2 = 0 := le_antisymm hsum_le0 hsum_nn
  ext v
  have hv :=
    (Finset.sum_eq_zero_iff_of_nonneg fun _ _ ↦ sq_nonneg _).mp hsum_eq v (Finset.mem_univ v)
  simpa using hv

/-- For a connected unbalanced complex unit gain graph `(G, φ)`, `φ.lapMatrix` is positive
definite. -/
theorem posDef_lapMatrix_of_connected_not_isBalanced (φ : G.UnitGain) (hG : G.Connected)
    (hbal : ¬ φ.IsBalanced) : φ.lapMatrix.PosDef :=
  posDef_lapMatrix_of_minLapEigenvalue_pos φ
    (lt_of_le_of_ne φ.minLapEigenvalue_nonneg fun h0 ↦
      hbal ((UnitGain.Connected.minLapEigenvalue_eq_zero_iff hG φ).mp h0.symm))

/-- For any nonempty unit gain graph `(G, φ)` with `0 < φ.minLapEigenvalue`, the `(-1 / k)`-th
power of the maximum diagonal entry of `φ.lapMatrix⁻¹ ^ k` converges to `φ.minLapEigenvalue`. -/
theorem tendsto_neg_rpow_sup'_re_inv_pow_lapMatrix_diag_of_pos [Nonempty V] {φ : G.UnitGain}
    (hpos : 0 < φ.minLapEigenvalue) :
    Filter.Tendsto
      (fun k : ℕ ↦
        (Finset.univ.sup' Finset.univ_nonempty
          fun i ↦ ((φ.lapMatrix⁻¹ ^ k) i i).re) ^ (-(1 : ℝ) / k))
      Filter.atTop (nhds φ.minLapEigenvalue) := by
  rw [minLapEigenvalue_def]
  simpa only [RCLike.re_to_complex] using
    (posDef_lapMatrix_of_minLapEigenvalue_pos φ hpos).tendsto_neg_rpow_sup'_re_inv_pow_diag

/-- For a connected unbalanced complex unit gain graph `(G, φ)`, the `(-1 / k)`-th power of the
maximum diagonal entry of `φ.lapMatrix⁻¹ ^ k` converges to `φ.minLapEigenvalue`. -/
theorem tendsto_neg_rpow_sup'_re_inv_pow_lapMatrix_diag (hG : G.Connected)
    {φ : G.UnitGain} (hbal : ¬ φ.IsBalanced) :
    Filter.Tendsto
      (fun k : ℕ ↦
        (Finset.univ.sup' (@Finset.univ_nonempty V _ hG.nonempty)
          fun i ↦ ((φ.lapMatrix⁻¹ ^ k) i i).re) ^ (-(1 : ℝ) / k))
      Filter.atTop (nhds φ.minLapEigenvalue) := by
  have : Nonempty V := hG.nonempty
  exact tendsto_neg_rpow_sup'_re_inv_pow_lapMatrix_diag_of_pos
    (lt_of_le_of_ne φ.minLapEigenvalue_nonneg fun h0 ↦
      hbal ((UnitGain.Connected.minLapEigenvalue_eq_zero_iff hG φ).mp h0.symm))

end PowerDiagBounds

/-! ### 2. Signless Laplacian Comparison and Similarity-Gershgorin Bounds -/

section SignlessAndSimilarity

variable {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]

/-- Signless Laplacian upper bound on the largest gain Laplacian eigenvalue:
`φ.maxLapEigenvalue ≤ (-1 : G.UnitGain).maxLapEigenvalue`. -/
theorem maxLapEigenvalue_le_maxLapEigenvalue_negOne (φ : G.UnitGain) :
    φ.maxLapEigenvalue ≤ (-1 : G.UnitGain).maxLapEigenvalue := by
  rw [maxLapEigenvalue_neg_one]
  exact φ.maxLapEigenvalue_le_signlessLapSpectralRadius

/-- On a connected finite simple graph,
`φ.maxLapEigenvalue = (-1 : G.UnitGain).maxLapEigenvalue` if and only if `φ` is switching
equivalent to `-1`. -/
theorem maxLapEigenvalue_eq_maxLapEigenvalue_negOne_iff (hG : G.Connected)
    (φ : G.UnitGain) :
    φ.maxLapEigenvalue = (-1 : G.UnitGain).maxLapEigenvalue ↔ φ.IsSwitchingEquiv (-1) := by
  rw [maxLapEigenvalue_neg_one]
  exact UnitGain.Connected.maxLapEigenvalue_eq_signlessLapSpectralRadius_iff hG φ

private lemma sum_similarity_lapMatrix_eq_neighborFinset (φ : G.UnitGain) (c : V → ℂ) (i : V) :
    ∑ j ∈ Finset.univ.erase i, (‖c j‖ / ‖c i‖) * ‖φ.lapMatrix i j‖ =
      ∑ j ∈ G.neighborFinset i, ‖c j‖ / ‖c i‖ := by
  have hcongr :
      ∑ j ∈ Finset.univ.erase i, (‖c j‖ / ‖c i‖) * ‖φ.lapMatrix i j‖ =
        ∑ j ∈ Finset.univ.erase i, if G.Adj i j then ‖c j‖ / ‖c i‖ else 0 := by
    refine Finset.sum_congr rfl fun j hj ↦ ?_
    have hij : i ≠ j := (Finset.mem_erase.mp hj).1.symm
    rw [φ.lapMatrix_apply_ne hij]
    split_ifs with h
    · rw [norm_neg, Circle.norm_coe, mul_one]
    · rw [norm_zero, mul_zero]
  rw [hcongr, ← Finset.sum_filter]
  refine Finset.sum_congr ?_ fun _ _ ↦ rfl
  ext j
  simp only [Finset.mem_filter, Finset.mem_erase, Finset.mem_univ, and_true, G.mem_neighborFinset]
  exact ⟨fun h ↦ h.2, fun h ↦ ⟨(G.ne_of_adj h).symm, h⟩⟩

/-- Similarity-weighted Gershgorin upper bound on `φ.maxLapEigenvalue`: for any nonvanishing
`c : V → ℂ`, `φ.maxLapEigenvalue ≤ max_i (d_i + ∑ j ∈ N(i), ‖c j‖ / ‖c i‖)`. -/
theorem maxLapEigenvalue_le_sup'_degree_add_similarity [Nonempty V] (φ : G.UnitGain)
    {c : V → ℂ} (hc : ∀ i, c i ≠ 0) :
    φ.maxLapEigenvalue ≤
      Finset.univ.sup' Finset.univ_nonempty
        fun i ↦ (G.degree i : ℝ) + ∑ j ∈ G.neighborFinset i, ‖c j‖ / ‖c i‖ := by
  rw [maxLapEigenvalue_def]
  have hle := φ.isHermitian_lapMatrix.eigenvaluesInc_last_le_sup'_re_diag_add_similarity hc
  refine hle.trans_eq ?_
  refine congrArg (Finset.univ.sup' Finset.univ_nonempty) (funext fun i ↦ ?_)
  rw [RCLike.re_to_complex, φ.lapMatrix_apply_eq i, Complex.natCast_re,
    sum_similarity_lapMatrix_eq_neighborFinset]

/-- On a connected graph, if `φ.maxLapEigenvalue` attains the similarity-Gershgorin upper bound
for some nonvanishing `c : V → ℂ`, then `φ` is switching equivalent to `-1`. -/
theorem isSwitchingEquiv_negOne_of_eq_sup'_degree_add_similarity (hG : G.Connected)
    {φ : G.UnitGain} {c : V → ℂ} (hc : ∀ i, c i ≠ 0)
    (heq : φ.maxLapEigenvalue =
      Finset.univ.sup' (@Finset.univ_nonempty V _ hG.nonempty)
        fun i ↦ (G.degree i : ℝ) + ∑ j ∈ G.neighborFinset i, ‖c j‖ / ‖c i‖) :
    φ.IsSwitchingEquiv (-1) := by
  have : Nonempty V := hG.nonempty
  have hneg : (-1 : G.UnitGain).maxLapEigenvalue ≤
      Finset.univ.sup' Finset.univ_nonempty
        fun i ↦ (G.degree i : ℝ) + ∑ j ∈ G.neighborFinset i, ‖c j‖ / ‖c i‖ :=
    maxLapEigenvalue_le_sup'_degree_add_similarity (-1 : G.UnitGain) hc
  have hmax_eq : φ.maxLapEigenvalue = (-1 : G.UnitGain).maxLapEigenvalue :=
    le_antisymm (maxLapEigenvalue_le_maxLapEigenvalue_negOne φ) (heq.symm ▸ hneg)
  exact (maxLapEigenvalue_eq_maxLapEigenvalue_negOne_iff hG φ).mp hmax_eq

end SignlessAndSimilarity

/-! ### 3. Generalized 2-Degrees -/

section GenTwoDegrees

variable {V : Type*} [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj]

private lemma connected_degree_pos (hG : G.Connected) (hn : 2 ≤ Fintype.card V) (v : V) :
    0 < G.degree v := by
  have hnt : Nontrivial V := Fintype.one_lt_card_iff_nontrivial.mp (by omega)
  obtain ⟨w, hw⟩ := exists_ne v
  obtain ⟨p⟩ := hG.preconnected v w
  cases p with
  | nil => exact absurd rfl hw
  | @cons _ u _ huv _ =>
    rw [← G.card_neighborFinset_eq_degree]
    exact Finset.card_pos.mpr ⟨u, (G.mem_neighborFinset v u).mpr huv⟩

/-- Generalized $2$-degree `m_v^k` defined recursively by `m_v^0 = 0` and
`m_v^{k+1} = (∑ j ∈ N(v), (d_j + m_j^k)) / (d_v + m_v^k)`. -/
noncomputable def genTwoDegM : ℕ → V → ℝ
  | 0 => fun _ ↦ 0
  | k + 1 => fun v ↦
      (∑ j ∈ G.neighborFinset v, ((G.degree j : ℝ) + genTwoDegM k j)) /
        ((G.degree v : ℝ) + genTwoDegM k v)

/-- Base case `genTwoDegM G 0 v = 0`. -/
@[simp, grind =]
theorem genTwoDegM_zero (v : V) : genTwoDegM G 0 v = 0 := by rfl

/-- Recurrence relation for `genTwoDegM`. -/
@[simp, grind =]
theorem genTwoDegM_succ (k : ℕ) (v : V) :
    genTwoDegM G (k + 1) v =
      (∑ j ∈ G.neighborFinset v, ((G.degree j : ℝ) + genTwoDegM G k j)) /
        ((G.degree v : ℝ) + genTwoDegM G k v) := by rfl

/-- Nonnegativity of `genTwoDegM`. -/
theorem genTwoDegM_nonneg (k : ℕ) (v : V) : 0 ≤ genTwoDegM G k v := by
  induction k generalizing v with
  | zero => simp
  | succ k ih =>
    rw [genTwoDegM_succ]
    exact div_nonneg
      (Finset.sum_nonneg fun j _ ↦ add_nonneg (Nat.cast_nonneg _) (ih j))
      (add_nonneg (Nat.cast_nonneg _) (ih v))

/-- Strict positivity of `d_v + m_v^k` when `0 < G.degree v`. -/
theorem degree_add_genTwoDegM_pos (k : ℕ) {v : V} (hv : 0 < G.degree v) :
    0 < (G.degree v : ℝ) + genTwoDegM G k v :=
  add_pos_of_pos_of_nonneg (Nat.cast_pos.mpr hv) (genTwoDegM_nonneg G k v)

/-- Parameterized generalized $2$-degree `n_v^k(r)` defined recursively by `n_v^0(r) = 0` and
`n_v^{k+1}(r) = (∑ j ∈ N(v), (d_j + n_j^k(r) - r)) / (d_v + n_v^k(r) - r)`. -/
noncomputable def genTwoDegN (r : ℝ) : ℕ → V → ℝ
  | 0 => fun _ ↦ 0
  | k + 1 => fun v ↦
      (∑ j ∈ G.neighborFinset v, ((G.degree j : ℝ) + genTwoDegN r k j - r)) /
        ((G.degree v : ℝ) + genTwoDegN r k v - r)

/-- Base case `genTwoDegN G r 0 v = 0`. -/
@[simp, grind =]
theorem genTwoDegN_zero (r : ℝ) (v : V) : genTwoDegN G r 0 v = 0 := by rfl

/-- Recurrence relation for `genTwoDegN`. -/
@[simp, grind =]
theorem genTwoDegN_succ (r : ℝ) (k : ℕ) (v : V) :
    genTwoDegN G r (k + 1) v =
      (∑ j ∈ G.neighborFinset v, ((G.degree j : ℝ) + genTwoDegN G r k j - r)) /
        ((G.degree v : ℝ) + genTwoDegN G r k v - r) := by rfl

variable {G}

/-- Nonnegativity of `genTwoDegN` on connected graphs with `2 ≤ |V|` when `r < 1`. -/
theorem genTwoDegN_nonneg (hG : G.Connected) (hn : 2 ≤ Fintype.card V) {r : ℝ} (hr : r < 1)
    (k : ℕ) (v : V) : 0 ≤ genTwoDegN G r k v := by
  induction k generalizing v with
  | zero => simp
  | succ k ih =>
    rw [genTwoDegN_succ]
    have hterm : ∀ u : V, 0 ≤ (G.degree u : ℝ) + genTwoDegN G r k u - r := fun u ↦ by
      have h1 : (1 : ℝ) ≤ (G.degree u : ℝ) := by
        exact_mod_cast connected_degree_pos G hG hn u
      linarith [ih u]
    exact div_nonneg (Finset.sum_nonneg fun j _ ↦ hterm j) (hterm v)

/-- Strict positivity of `genTwoDegN` for `1 ≤ k` on connected graphs with
`2 ≤ |V|` when `r < 1`. -/
theorem genTwoDegN_pos (hG : G.Connected) (hn : 2 ≤ Fintype.card V) {r : ℝ} (hr : r < 1)
    {k : ℕ} (hk : 1 ≤ k) (v : V) : 0 < genTwoDegN G r k v := by
  obtain ⟨m, rfl⟩ : ∃ m, k = m + 1 := ⟨k - 1, by omega⟩
  rw [genTwoDegN_succ]
  have hterm_pos : ∀ u : V, 0 < (G.degree u : ℝ) + genTwoDegN G r m u - r := fun u ↦ by
    have h1 : (1 : ℝ) ≤ (G.degree u : ℝ) := by
      exact_mod_cast connected_degree_pos G hG hn u
    linarith [genTwoDegN_nonneg hG hn hr m u]
  have hv_deg : 0 < G.degree v := connected_degree_pos G hG hn v
  rw [← G.card_neighborFinset_eq_degree] at hv_deg
  obtain ⟨w, hw⟩ := Finset.card_pos.mp hv_deg
  have hnum_pos : 0 < ∑ j ∈ G.neighborFinset v, ((G.degree j : ℝ) + genTwoDegN G r m j - r) :=
    Finset.sum_pos' (fun j _ ↦ (hterm_pos j).le) ⟨w, hw, hterm_pos w⟩
  exact div_pos hnum_pos (hterm_pos v)

/-- Strict positivity of `d_v + n_v^k(r) - r` on connected graphs with `2 ≤ |V|` when `r < 1`. -/
theorem degree_add_genTwoDegN_sub_pos (hG : G.Connected) (hn : 2 ≤ Fintype.card V) {r : ℝ}
    (hr : r < 1) (k : ℕ) (v : V) :
    0 < (G.degree v : ℝ) + genTwoDegN G r k v - r := by
  have h1 : (1 : ℝ) ≤ (G.degree v : ℝ) := by
    exact_mod_cast connected_degree_pos G hG hn v
  linarith [genTwoDegN_nonneg hG hn hr k v]

variable (G)

/-- Difference generalized $2$-degree `l_v^k` defined by `l_v^0 = 0`, `l_v^1 = avgTwoDegree G v`,
and `l_v^{k+2} = (∑ j ∈ N(v), (d_j + l_j^{k+1} - l_j^k)) / (d_v + l_v^{k+1} - l_v^k)`. -/
noncomputable def genTwoDegL : ℕ → V → ℝ
  | 0 => fun _ ↦ 0
  | 1 => fun v ↦ avgTwoDegree G v
  | k + 2 => fun v ↦
      (∑ j ∈ G.neighborFinset v, ((G.degree j : ℝ) + genTwoDegL (k + 1) j - genTwoDegL k j)) /
        ((G.degree v : ℝ) + genTwoDegL (k + 1) v - genTwoDegL k v)

/-- Base case `genTwoDegL G 0 v = 0`. -/
@[simp, grind =]
theorem genTwoDegL_zero (v : V) : genTwoDegL G 0 v = 0 := by rfl

/-- Step-1 base case `genTwoDegL G 1 v = avgTwoDegree G v`. -/
@[simp, grind =]
theorem genTwoDegL_one (v : V) : genTwoDegL G 1 v = avgTwoDegree G v := by rfl

/-- Recurrence relation for `genTwoDegL`. -/
@[simp, grind =]
theorem genTwoDegL_add_two (k : ℕ) (v : V) :
    genTwoDegL G (k + 2) v =
      (∑ j ∈ G.neighborFinset v,
          ((G.degree j : ℝ) + genTwoDegL G (k + 1) j - genTwoDegL G k j)) /
        ((G.degree v : ℝ) + genTwoDegL G (k + 1) v - genTwoDegL G k v) := by rfl

end GenTwoDegrees

/-! ### 4. Specialized Diagonal Similarity Bounds -/

section GeneralizedBounds

variable {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]

private lemma maxLapEigenvalue_le_sup'_degree_add_of_pos [Nonempty V] (φ : G.UnitGain)
    {w : V → ℝ} (hw : ∀ v, 0 < w v) :
    φ.maxLapEigenvalue ≤
      Finset.univ.sup' Finset.univ_nonempty
        fun i ↦ (G.degree i : ℝ) + (∑ j ∈ G.neighborFinset i, w j) / w i := by
  let c : V → ℂ := fun v ↦ (w v : ℂ)
  have hc : ∀ v, c v ≠ 0 := fun v ↦ Complex.ofReal_ne_zero.mpr (hw v).ne'
  have hle := maxLapEigenvalue_le_sup'_degree_add_similarity φ hc
  refine hle.trans_eq ?_
  refine congrArg (Finset.univ.sup' Finset.univ_nonempty) (funext fun i ↦ ?_)
  have hnorm : ∀ v, ‖c v‖ = w v := fun v ↦ by
    simp only [c, Complex.norm_real, Real.norm_of_nonneg (hw v).le]
  simp_rw [hnorm, ← Finset.sum_div]

/-- Vertex-maximum average $2$-degree upper bound on `φ.maxLapEigenvalue` for connected graphs
with at least two vertices. -/
theorem maxLapEigenvalue_le_sup'_degree_add_avgTwoDegree_verts (φ : G.UnitGain)
    (hG : G.Connected) (hn : 2 ≤ Fintype.card V) :
    φ.maxLapEigenvalue ≤
      Finset.univ.sup' (@Finset.univ_nonempty V _ hG.nonempty)
        fun i ↦ (G.degree i : ℝ) + avgTwoDegree G i := by
  have : Nonempty V := hG.nonempty
  have hpos : ∀ v : V, (0 : ℝ) < (G.degree v : ℝ) := fun v ↦
    Nat.cast_pos.mpr (connected_degree_pos G hG hn v)
  refine (maxLapEigenvalue_le_sup'_degree_add_of_pos φ hpos).trans_eq ?_
  refine congrArg (Finset.univ.sup' Finset.univ_nonempty) (funext fun i ↦ ?_)
  rw [avgTwoDegree_def]

/-- Generalized $2$-degree `genTwoDegM` upper bound on `φ.maxLapEigenvalue` for `1 ≤ k` on
connected graphs with at least two vertices. -/
theorem maxLapEigenvalue_le_sup'_degree_add_genTwoDegM (φ : G.UnitGain)
    (hG : G.Connected) (hn : 2 ≤ Fintype.card V) {k : ℕ} (hk : 1 ≤ k) :
    φ.maxLapEigenvalue ≤
      Finset.univ.sup' (@Finset.univ_nonempty V _ hG.nonempty)
        fun i ↦ (G.degree i : ℝ) + genTwoDegM G k i := by
  have : Nonempty V := hG.nonempty
  obtain ⟨m, rfl⟩ : ∃ m, k = m + 1 := ⟨k - 1, by omega⟩
  have hpos : ∀ v : V, 0 < (G.degree v : ℝ) + genTwoDegM G m v := fun v ↦
    degree_add_genTwoDegM_pos G m (connected_degree_pos G hG hn v)
  refine (maxLapEigenvalue_le_sup'_degree_add_of_pos φ hpos).trans_eq ?_
  refine congrArg (Finset.univ.sup' Finset.univ_nonempty) (funext fun i ↦ ?_)
  rw [genTwoDegM_succ]

/-- Generalized $2$-degree `genTwoDegN` upper bound on `φ.maxLapEigenvalue` for `r < 1` and
`1 ≤ k` on connected graphs with at least two vertices. -/
theorem maxLapEigenvalue_le_sup'_degree_add_genTwoDegN (φ : G.UnitGain)
    (hG : G.Connected) (hn : 2 ≤ Fintype.card V) {r : ℝ} (hr : r < 1) {k : ℕ} (hk : 1 ≤ k) :
    φ.maxLapEigenvalue ≤
      Finset.univ.sup' (@Finset.univ_nonempty V _ hG.nonempty)
        fun i ↦ (G.degree i : ℝ) + genTwoDegN G r k i := by
  have : Nonempty V := hG.nonempty
  obtain ⟨m, rfl⟩ : ∃ m, k = m + 1 := ⟨k - 1, by omega⟩
  have hpos : ∀ v : V, 0 < (G.degree v : ℝ) + genTwoDegN G r m v - r := fun v ↦
    degree_add_genTwoDegN_sub_pos hG hn hr m v
  refine (maxLapEigenvalue_le_sup'_degree_add_of_pos φ hpos).trans_eq ?_
  refine congrArg (Finset.univ.sup' Finset.univ_nonempty) (funext fun i ↦ ?_)
  rw [genTwoDegN_succ]

/-- Repaired `genTwoDegL` upper bound on `φ.maxLapEigenvalue` for `2 ≤ k` under strict
positivity of the weights `d_v + l_v^{k-1} - l_v^{k-2}`. -/
theorem maxLapEigenvalue_le_sup'_degree_add_genTwoDegL_of_pos [Nonempty V] (φ : G.UnitGain)
    {k : ℕ} (hk : 2 ≤ k)
    (hpos : ∀ v : V, 0 < (G.degree v : ℝ) + genTwoDegL G (k - 1) v - genTwoDegL G (k - 2) v) :
    φ.maxLapEigenvalue ≤
      Finset.univ.sup' Finset.univ_nonempty
        fun i ↦ (G.degree i : ℝ) + genTwoDegL G k i := by
  obtain ⟨m, rfl⟩ : ∃ m, k = m + 2 := ⟨k - 2, by omega⟩
  have hpos' : ∀ v : V,
      0 < (G.degree v : ℝ) + genTwoDegL G (m + 1) v - genTwoDegL G m v := by
    simpa using hpos
  refine (maxLapEigenvalue_le_sup'_degree_add_of_pos φ hpos').trans_eq ?_
  refine congrArg (Finset.univ.sup' Finset.univ_nonempty) (funext fun i ↦ ?_)
  rw [genTwoDegL_add_two]

/-- Specialization of the `genTwoDegL` bound at `k = 2` for connected graphs with at least two
vertices. -/
theorem maxLapEigenvalue_le_sup'_degree_add_genTwoDegL_two (φ : G.UnitGain)
    (hG : G.Connected) (hn : 2 ≤ Fintype.card V) :
    φ.maxLapEigenvalue ≤
      Finset.univ.sup' (@Finset.univ_nonempty V _ hG.nonempty)
        fun i ↦ (G.degree i : ℝ) + genTwoDegL G 2 i := by
  have : Nonempty V := hG.nonempty
  refine maxLapEigenvalue_le_sup'_degree_add_genTwoDegL_of_pos φ le_rfl fun v ↦ ?_
  rw [show (2 - 1 : ℕ) = 1 from rfl, show (2 - 2 : ℕ) = 0 from rfl,
    genTwoDegL_one, genTwoDegL_zero, sub_zero]
  exact add_pos_of_pos_of_nonneg (Nat.cast_pos.mpr (connected_degree_pos G hG hn v))
    (avgTwoDegree_nonneg G v)

/-- Repaired absolute-value `genTwoDegL` upper bound on `φ.maxLapEigenvalue` at iterate `k + 2`
whenever every similarity weight `d_v + l_v^{k+1} - l_v^k` is nonzero. -/
theorem maxLapEigenvalue_le_sup'_degree_add_abs_genTwoDegL [Nonempty V] (φ : G.UnitGain)
    (k : ℕ)
    (hne : ∀ v : V, (G.degree v : ℝ) + genTwoDegL G (k + 1) v - genTwoDegL G k v ≠ 0) :
    φ.maxLapEigenvalue ≤
      Finset.univ.sup' Finset.univ_nonempty fun i ↦
        (G.degree i : ℝ) +
          (∑ j ∈ G.neighborFinset i,
            |(G.degree j : ℝ) + genTwoDegL G (k + 1) j - genTwoDegL G k j|) /
          |(G.degree i : ℝ) + genTwoDegL G (k + 1) i - genTwoDegL G k i| := by
  let c : V → ℂ := fun v ↦
    (((G.degree v : ℝ) + genTwoDegL G (k + 1) v - genTwoDegL G k v : ℝ) : ℂ)
  have hc : ∀ v, c v ≠ 0 := fun v ↦ Complex.ofReal_ne_zero.mpr (hne v)
  refine (maxLapEigenvalue_le_sup'_degree_add_similarity φ hc).trans_eq ?_
  refine congrArg (Finset.univ.sup' Finset.univ_nonempty) (funext fun i ↦ ?_)
  have hnorm : ∀ v, ‖c v‖ = |(G.degree v : ℝ) + genTwoDegL G (k + 1) v - genTwoDegL G k v| :=
    fun v ↦ by simp only [c, Complex.norm_real, Real.norm_eq_abs]
  simp_rw [hnorm, ← Finset.sum_div]

end GeneralizedBounds

/-! ### 5. Trace-Variance Lower Bound, Convergence, and Complete-Graph Attainment -/

section TraceVariance

variable {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj]

/-- Trace-variance lower bound on `φ.maxLapEigenvalue` for `2 ≤ Fintype.card V` and `1 ≤ k`. -/
theorem traceVarianceBound_lapMatrix_le_maxLapEigenvalue (φ : G.UnitGain)
    (hn : 2 ≤ Fintype.card V) {k : ℕ} (hk : 1 ≤ k) :
    Matrix.traceVarianceBound φ.lapMatrix k ≤ φ.maxLapEigenvalue := by
  have : Nonempty V := Fintype.card_pos_iff.mp (by omega)
  rw [maxLapEigenvalue_def]
  exact φ.posSemidef_lapMatrix.traceVarianceBound_le_eigenvaluesInc_last hn hk

/-- Convergence of `Matrix.traceVarianceBound φ.lapMatrix k` to `φ.maxLapEigenvalue` as `k → ∞`
when `2 ≤ Fintype.card V`. -/
theorem tendsto_traceVarianceBound_lapMatrix (φ : G.UnitGain) (hn : 2 ≤ Fintype.card V) :
    Filter.Tendsto (fun k : ℕ ↦ Matrix.traceVarianceBound φ.lapMatrix k) Filter.atTop
      (nhds φ.maxLapEigenvalue) := by
  have : Nonempty V := Fintype.card_pos_iff.mp (by omega)
  rw [maxLapEigenvalue_def]
  exact φ.posSemidef_lapMatrix.tendsto_traceVarianceBound hn

/-- Repaired equality characterization for `Matrix.traceVarianceBound`: when `2 ≤ Fintype.card V`
and `1 ≤ k`, equality holds if and only if the `n - 1` largest eigenvalues of `φ.lapMatrix`
coincide with `φ.maxLapEigenvalue` (every ascending index `1 ≤ i.1`). -/
theorem traceVarianceBound_lapMatrix_eq_maxLapEigenvalue_iff (φ : G.UnitGain)
    (hn : 2 ≤ Fintype.card V) {k : ℕ} (hk : 1 ≤ k) :
    Matrix.traceVarianceBound φ.lapMatrix k = φ.maxLapEigenvalue ↔
      ∀ i : Fin (Fintype.card V), 1 ≤ i.1 →
        φ.isHermitian_lapMatrix.eigenvaluesInc i = φ.maxLapEigenvalue := by
  have : Nonempty V := Fintype.card_pos_iff.mp (by omega)
  rw [maxLapEigenvalue_def]
  exact φ.posSemidef_lapMatrix.traceVarianceBound_eq_eigenvaluesInc_last_iff hn hk

end TraceVariance

section CompleteGraphAttainment

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- Idempotent-like scaling identity `L ^ 2 = (Fintype.card V : ℂ) • L` for the trivial-gain
Laplacian of the complete graph `⊤ : SimpleGraph V`. -/
theorem completeGraph_one_lapMatrix_sq :
    (1 : (⊤ : SimpleGraph V).UnitGain).lapMatrix ^ 2 =
      (Fintype.card V : ℂ) • (1 : (⊤ : SimpleGraph V).UnitGain).lapMatrix := by
  rw [lapMatrix_one, SimpleGraph.lapMatrix_top ℂ]
  ext i j
  simp only [pow_two, Matrix.mul_apply, Matrix.sub_apply, Matrix.natCast_apply,
    apply_ite Nat.cast, Nat.cast_zero, Matrix.of_apply, Pi.one_apply, Matrix.smul_apply,
    smul_eq_mul]
  have hmul :
      ∑ x : V, ((if i = x then (Fintype.card V : ℂ) else 0) - 1) *
          ((if x = j then (Fintype.card V : ℂ) else 0) - 1) =
        ∑ x : V, ((if i = x then (Fintype.card V : ℂ) else 0) *
            (if x = j then (Fintype.card V : ℂ) else 0) -
          (if i = x then (Fintype.card V : ℂ) else 0) -
          (if x = j then (Fintype.card V : ℂ) else 0) + 1) := by
    refine Finset.sum_congr rfl fun x _ ↦ ?_
    ring
  rw [hmul, Finset.sum_add_distrib, Finset.sum_sub_distrib, Finset.sum_sub_distrib]
  have hdiag :
      ∑ x : V, (if i = x then (Fintype.card V : ℂ) else 0) *
          (if x = j then (Fintype.card V : ℂ) else 0) =
        if i = j then (Fintype.card V : ℂ) * (Fintype.card V : ℂ) else 0 := by
    by_cases hij : i = j
    · subst hij
      simp only [↓reduceIte]
      rw [Finset.sum_eq_single i]
      · simp
      · intro x _ hx; simp [hx.symm]
      · simp
    · simp only [hij, ↓reduceIte]
      refine Finset.sum_eq_zero fun x _ ↦ ?_
      by_cases hix : i = x
      · subst hix; simp [hij]
      · simp [hix]
  have h1 : ∑ x : V, (if i = x then (Fintype.card V : ℂ) else 0) = (Fintype.card V : ℂ) := by
    rw [Finset.sum_eq_single i]
    · simp
    · intro x _ hx; simp [hx.symm]
    · simp
  have h2 : ∑ x : V, (if x = j then (Fintype.card V : ℂ) else 0) = (Fintype.card V : ℂ) := by
    rw [Finset.sum_eq_single j]
    · simp
    · intro x _ hx; simp [hx]
    · simp
  rw [hdiag, h1, h2, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_one]
  by_cases hij : i = j <;> simp [hij]
  ring

/-- Power scaling formula `L ^ m = (Fintype.card V : ℂ) ^ (m - 1) • L` for `1 ≤ m` on `(K_n, 1)`. -/
theorem completeGraph_one_lapMatrix_pow {m : ℕ} (hm : 1 ≤ m) :
    (1 : (⊤ : SimpleGraph V).UnitGain).lapMatrix ^ m =
      (Fintype.card V : ℂ) ^ (m - 1) • (1 : (⊤ : SimpleGraph V).UnitGain).lapMatrix := by
  obtain ⟨j, rfl⟩ : ∃ j, m = j + 1 := ⟨m - 1, by omega⟩
  clear hm
  simp only [Nat.add_sub_cancel]
  induction j with
  | zero => simp
  | succ j ih =>
    rw [pow_succ, ih, smul_mul_assoc, ← pow_two, completeGraph_one_lapMatrix_sq,
      smul_smul, ← pow_succ]

/-- Exact trace of `L ^ m` on `(K_n, 1)` for `1 ≤ m`: `(card V) ^ m * (card V - 1)`. -/
theorem completeGraph_one_trace_lapMatrix_pow {m : ℕ} (hm : 1 ≤ m) :
    ((1 : (⊤ : SimpleGraph V).UnitGain).lapMatrix ^ m).trace =
      (Fintype.card V : ℂ) ^ m * ((Fintype.card V : ℂ) - 1) := by
  rw [completeGraph_one_lapMatrix_pow hm, Matrix.trace_smul, smul_eq_mul]
  have htr : (1 : (⊤ : SimpleGraph V).UnitGain).lapMatrix.trace =
      (Fintype.card V : ℂ) * ((Fintype.card V : ℂ) - 1) := by
    rw [Matrix.trace, lapMatrix_one, SimpleGraph.lapMatrix_top ℂ]
    simp only [Matrix.diag_apply, Matrix.sub_apply, Matrix.natCast_apply, ↓reduceIte,
      Matrix.of_apply, Pi.one_apply, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ,
      nsmul_eq_mul, mul_one]
    ring
  rw [htr, ← mul_assoc, ← pow_succ]
  congr 2
  omega

/-- Exact evaluation `Matrix.traceVarianceBound (1 : (⊤ : SimpleGraph V).UnitGain).lapMatrix k =
Fintype.card V` for `2 ≤ Fintype.card V` and `1 ≤ k`. -/
theorem completeGraph_one_traceVarianceBound (hn : 2 ≤ Fintype.card V) {k : ℕ} (hk : 1 ≤ k) :
    Matrix.traceVarianceBound (1 : (⊤ : SimpleGraph V).UnitGain).lapMatrix k = Fintype.card V := by
  rw [Matrix.traceVarianceBound_def]
  have hk2 : 1 ≤ 2 * k := by omega
  have htr1 : RCLike.re ((1 : (⊤ : SimpleGraph V).UnitGain).lapMatrix ^ k).trace =
      (Fintype.card V : ℝ) ^ k * ((Fintype.card V : ℝ) - 1) := by
    rw [RCLike.re_to_complex, completeGraph_one_trace_lapMatrix_pow hk]
    simp only [← Complex.ofReal_natCast, ← Complex.ofReal_pow, ← Complex.ofReal_one,
      ← Complex.ofReal_sub, ← Complex.ofReal_mul, Complex.ofReal_re]
  have htr2 : RCLike.re ((1 : (⊤ : SimpleGraph V).UnitGain).lapMatrix ^ (2 * k)).trace =
      (Fintype.card V : ℝ) ^ (2 * k) * ((Fintype.card V : ℝ) - 1) := by
    rw [RCLike.re_to_complex, completeGraph_one_trace_lapMatrix_pow hk2]
    simp only [← Complex.ofReal_natCast, ← Complex.ofReal_pow, ← Complex.ofReal_one,
      ← Complex.ofReal_sub, ← Complex.ofReal_mul, Complex.ofReal_re]
  set N : ℝ := (Fintype.card V : ℝ)
  have hN2 : (2 : ℝ) ≤ N := by dsimp only [N]; exact_mod_cast hn
  have hN_pos : 0 < N := by linarith
  have hNm1_pos : 0 < N - 1 := by linarith
  have hk_eq : k = (k - 1) + 1 := by omega
  have hnk : N ^ k = N * N ^ (k - 1) := by
    conv_lhs => rw [hk_eq, pow_succ']
  have h1 : (N ^ k * (N - 1)) / N = N ^ (k - 1) * (N - 1) := by
    rw [hnk]
    field_simp [hN_pos.ne']
  have h2 : (N * (N ^ (2 * k) * (N - 1)) - (N ^ k * (N - 1)) ^ 2) / (N ^ 2 * (N - 1)) =
      (N ^ (k - 1)) ^ 2 := by
    have h2k : N ^ (2 * k) = N ^ 2 * (N ^ (k - 1)) ^ 2 := by
      calc N ^ (2 * k) = (N ^ k) ^ 2 := by rw [mul_comm 2 k, pow_mul]
        _ = (N * N ^ (k - 1)) ^ 2 := by rw [hnk]
        _ = N ^ 2 * (N ^ (k - 1)) ^ 2 := by ring
    rw [h2k]
    have hnum : N * (N ^ 2 * (N ^ (k - 1)) ^ 2 * (N - 1)) - (N ^ k * (N - 1)) ^ 2 =
        (N ^ (k - 1)) ^ 2 * (N ^ 2 * (N - 1)) := by
      rw [hnk]
      ring
    rw [hnum, mul_div_cancel_right₀ _ (mul_ne_zero (pow_ne_zero 2 hN_pos.ne') hNm1_pos.ne')]
  rw [htr1, htr2]
  change ((N ^ k * (N - 1)) / N +
      Real.sqrt ((N * (N ^ (2 * k) * (N - 1)) - (N ^ k * (N - 1)) ^ 2) / (N ^ 2 * (N - 1)))) ^
    ((1 : ℝ) / k) = N
  rw [h1, h2, Real.sqrt_sq (pow_nonneg hN_pos.le _)]
  have hsum : N ^ (k - 1) * (N - 1) + N ^ (k - 1) = N ^ k := by
    calc N ^ (k - 1) * (N - 1) + N ^ (k - 1) = N ^ (k - 1) * N := by ring
      _ = N ^ k := by rw [← pow_succ, ← hk_eq]
  rw [hsum, ← Real.rpow_natCast, one_div,
    Real.rpow_rpow_inv hN_pos.le (Nat.cast_ne_zero.mpr (by omega))]

/-- Exact evaluation `(1 : (⊤ : SimpleGraph V).UnitGain).maxLapEigenvalue = Fintype.card V` for
`2 ≤ Fintype.card V`. -/
theorem completeGraph_one_maxLapEigenvalue (hn : 2 ≤ Fintype.card V) :
    (1 : (⊤ : SimpleGraph V).UnitGain).maxLapEigenvalue = Fintype.card V := by
  have : Nonempty V := Fintype.card_pos_iff.mp (by omega)
  let φ : (⊤ : SimpleGraph V).UnitGain := 1
  have hge : (Fintype.card V : ℝ) ≤ φ.maxLapEigenvalue := by
    have htr := completeGraph_one_traceVarianceBound (V := V) hn le_rfl
    have hle := traceVarianceBound_lapMatrix_le_maxLapEigenvalue φ hn le_rfl
    exact htr.symm.trans_le hle
  have hN_pos : (0 : ℝ) < Fintype.card V := by
    have : (2 : ℝ) ≤ Fintype.card V := by exact_mod_cast hn
    linarith
  have hμ_pos : 0 < φ.maxLapEigenvalue := hN_pos.trans_le hge
  obtain ⟨x, hx1, hx_eig, -⟩ := φ.isHermitian_lapMatrix.exists_unit_eigenvector_eigenvaluesInc_last
  rw [← φ.maxLapEigenvalue_def] at hx_eig
  have hx0 : x.ofLp ≠ 0 := fun h0 ↦ by
    have h' : x = 0 := WithLp.ofLp_injective 2 h0
    simp [h'] at hx1
  have hLx : φ.lapMatrix *ᵥ x.ofLp = (φ.maxLapEigenvalue : ℂ) • x.ofLp := by
    have h := congrArg WithLp.ofLp hx_eig
    rw [Matrix.toEuclideanLin, Matrix.toLpLin_apply, WithLp.ofLp_smul] at h
    exact h
  have hL2_l : (φ.lapMatrix ^ 2) *ᵥ x.ofLp =
      ((φ.maxLapEigenvalue : ℂ) * (φ.maxLapEigenvalue : ℂ)) • x.ofLp := by
    rw [pow_two, ← Matrix.mulVec_mulVec, hLx, Matrix.mulVec_smul, hLx, smul_smul]
  have hL2_r : (φ.lapMatrix ^ 2) *ᵥ x.ofLp =
      ((Fintype.card V : ℂ) * (φ.maxLapEigenvalue : ℂ)) • x.ofLp := by
    rw [completeGraph_one_lapMatrix_sq, Matrix.smul_mulVec, hLx, smul_smul]
  have hsmul := smul_left_injective ℂ hx0 (hL2_l.symm.trans hL2_r)
  have hre := congrArg Complex.re hsmul
  simp only [Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, mul_zero, sub_zero,
    Complex.natCast_re, Complex.natCast_im] at hre
  exact mul_right_cancel₀ hμ_pos.ne' hre

/-- Exact attainment of the trace-variance bound on `(K_n, 1)` for `2 ≤ Fintype.card V` and
`1 ≤ k`, showing all `n - 1` largest eigenvalues equal `Fintype.card V` while the smallest
eigenvalue is `0 ≠ Fintype.card V`. -/
theorem completeGraph_one_traceVarianceBound_eq_maxLapEigenvalue
    (hn : 2 ≤ Fintype.card V) {k : ℕ} (hk : 1 ≤ k) :
    Matrix.traceVarianceBound (1 : (⊤ : SimpleGraph V).UnitGain).lapMatrix k =
        (1 : (⊤ : SimpleGraph V).UnitGain).maxLapEigenvalue ∧
      (∀ i : Fin (Fintype.card V), 1 ≤ i.1 →
        (1 : (⊤ : SimpleGraph V).UnitGain).isHermitian_lapMatrix.eigenvaluesInc i =
          Fintype.card V) ∧
      (1 : (⊤ : SimpleGraph V).UnitGain).isHermitian_lapMatrix.eigenvaluesInc ⟨0, by omega⟩ = 0 ∧
      (0 : ℝ) ≠ Fintype.card V := by
  have : Nonempty V := Fintype.card_pos_iff.mp (by omega)
  let φ : (⊤ : SimpleGraph V).UnitGain := 1
  have heq : Matrix.traceVarianceBound φ.lapMatrix k = φ.maxLapEigenvalue := by
    rw [completeGraph_one_traceVarianceBound (V := V) hn hk,
      completeGraph_one_maxLapEigenvalue (V := V) hn]
  have hupper : ∀ i : Fin (Fintype.card V), 1 ≤ i.1 →
      φ.isHermitian_lapMatrix.eigenvaluesInc i = Fintype.card V := by
    intro i hi
    have h := (traceVarianceBound_lapMatrix_eq_maxLapEigenvalue_iff φ hn hk).mp heq i hi
    rwa [completeGraph_one_maxLapEigenvalue (V := V) hn] at h
  have h0 : φ.isHermitian_lapMatrix.eigenvaluesInc ⟨0, by omega⟩ = 0 := by
    rw [← φ.minLapEigenvalue_def]
    exact IsBalanced.minLapEigenvalue_eq_zero φ isBalanced_one
  have hne : (0 : ℝ) ≠ Fintype.card V := by
    have : (2 : ℝ) ≤ Fintype.card V := by exact_mod_cast hn
    linarith
  exact ⟨heq, hupper, h0, hne⟩

end CompleteGraphAttainment

end Papers.arxiv_2102_07560
