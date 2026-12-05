module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Lena Funcke, Tobias Hartung, Karl Jansen,
   Stefan Kühn, Manuel Schneider, Paolo Stornati, "Best-approximation error for parametric
   quantum circuits", arXiv:2107.07378, https://arxiv.org/abs/2107.07378, DOI:
   https://doi.org/10.1109/ICWS53863.2021.00096. Original paper copyright (c) 2021 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.LinearAlgebra.Matrix.Rank
public import Papers.arxiv_2107_07378.BlochExamples
public import Papers.arxiv_2107_07378.Defs

import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.LinearAlgebra.Dimension.Finrank

/-!
# Complexity Analysis and Efficient Sequential Isometric Mapping

Formalization of Sections 8 and 9 of Lena Funcke, Tobias Hartung, Karl Jansen, Stefan Kühn,
Manuel Schneider, and Paolo Stornati, *"Best-approximation error for parametric quantum circuits"*
(`arXiv:2107.07378`), from `main.tex`.

## Main definitions

- `sampleMatrix`, `sampleGramMatrix`: stacked real coordinate matrix $\Sigma_N$ (Section 8,
  Eq. (29)) and real Gram matrix $S_N = \Sigma_N^\top \Sigma_N$ (Eqs. (30)–(31)).
- `SeqEmbedState`, `seqEmbedPrefix`, `seqEmbedVec`, `seqEmbedStep`, `seqEmbed`: the sequential
  isometric embedding algorithm (Section 9, Eqs. (35)–(44)) constructing low-dimensional Euclidean
  coordinates $v_k \in \mathbb{R}^{\dim_\mathbb{R}\mathcal{S}+1}$ solely from the real inner
  products $\Re\langle C(\theta_j), C(\theta_k)\rangle$.
- `seqEmbedSphere`: unit-sphere embedding into `OrthodromicSphere (EuclideanSpace ℝ (Fin D))`.

## Main results

- `sampleGramMatrix_apply`, `sampleGramMatrix_eq_deaGramMatrix`,
  `rank_sampleGramMatrix_eq_rank_sampleMatrix`, `rank_sampleGramMatrix_eq_finrank_span`,
  `sample_rank_deficit_error_ge_pi_div_two`: Section 8 Gram rank identity
  $\mathrm{rank}(S_N) = \mathrm{rank}(\Sigma_N)$ and rank-deficit lower bound
  $\alpha_C(N) \ge \pi / 2$.
- `hadamardTest_shot_variance_bound`, `section8_complexity_scaling_bounds`: Section 8 quantitative
  QPU shot-count and classical scaling bounds ($\mathcal{O}(N^2 \varepsilon^{-2})$,
  $\mathcal{O}(N^3 \varepsilon^{-2})$, and $\mathcal{O}(N^{\lceil D/2\rceil + 1})$).
- `seqEmbed_invariant`, `seqEmbed_gram_isometry`, `seqEmbed_norm_sq`,
  `seqEmbed_dim_eq_finrank_span`, `seqEmbed_basis_addition_iff`,
  `seqEmbedSphere_dist_eq`: Section 9 correctness, positive pivot denominators, nonnegative
  radicands, exact Gram and orthodromic isometry, exact rank invariant (Eq. (34)), and
  basis-addition criterion.
- `seqEmbed_step_one`, `seqEmbed_step_two`, `seqEmbed_step_three_dep`,
  `seqEmbed_step_three_indep`: explicit closed forms for $k = 1, 2, 3$ matching Eqs. (35)–(43).
-/

public section

namespace Papers.arxiv_2107_07378

open scoped RealInnerProductSpace Matrix
open Cslib.Quantum

/-! ### Section 8: Sample matrix, Gram rank identity, and complexity bounds (Eqs. (29)–(32)) -/

/-- Stacked real sample matrix `Σ_N` whose `j`-th column is `stateToReal Q (samples j) =
(Re C(θ_j), Im C(θ_j))ᵀ` (Section 8, Eq. (29)). -/
noncomputable def sampleMatrix {Q N : ℕ} (samples : Fin N → Qubits Q) :
    Matrix ((Fin Q → Bool) ⊕ (Fin Q → Bool)) (Fin N) ℝ :=
  Matrix.of fun r j ↦ (stateToReal Q (samples j)).ofLp r

/-- Real Gram matrix `S_N = Σ_Nᵀ Σ_N` of `N` sampled quantum states (Section 8, Eq. (30)). -/
noncomputable def sampleGramMatrix {Q N : ℕ} (samples : Fin N → Qubits Q) :
    Matrix (Fin N) (Fin N) ℝ :=
  (sampleMatrix samples)ᵀ * sampleMatrix samples

/-- Section 8, Eq. (31): `(S_N)_{j, k} = Re ⟨C(θ_j), C(θ_k)⟩`. -/
theorem sampleGramMatrix_apply {Q N : ℕ} (samples : Fin N → Qubits Q) (j k : Fin N) :
    sampleGramMatrix samples j k = (inner ℂ (samples j) (samples k)).re := by
  rw [sampleGramMatrix, Matrix.mul_apply]
  have hinner : inner ℝ (stateToReal Q (samples j)) (stateToReal Q (samples k)) =
      ∑ r : (Fin Q → Bool) ⊕ (Fin Q → Bool),
        (stateToReal Q (samples j)).ofLp r * (stateToReal Q (samples k)).ofLp r := by
    rw [PiLp.inner_apply]
    refine Finset.sum_congr rfl fun r _ ↦ ?_
    simp [RCLike.inner_apply, mul_comm]
  rw [← inner_stateToReal, hinner]
  refine Finset.sum_congr rfl fun r _ ↦ ?_
  simp [sampleMatrix]

/-- `sampleGramMatrix` coincides with the DEA Gram matrix `deaGramMatrix` from Section 2. -/
theorem sampleGramMatrix_eq_deaGramMatrix {Q N : ℕ} (samples : Fin N → Qubits Q) :
    sampleGramMatrix samples = deaGramMatrix samples := by
  ext j k
  rw [sampleGramMatrix_apply, deaGramMatrix_apply]

/-- Section 8 (lines 362–365): `rank S_N = rank Σ_N`. -/
theorem rank_sampleGramMatrix_eq_rank_sampleMatrix {Q N : ℕ} (samples : Fin N → Qubits Q) :
    (sampleGramMatrix samples).rank = (sampleMatrix samples).rank := by
  rw [sampleGramMatrix]
  exact Matrix.rank_transpose_mul_self (sampleMatrix samples)

/-- `rank S_N` equals the real dimension of the span of the real sample vectors
`stateToReal Q (samples j)`. -/
theorem rank_sampleGramMatrix_eq_finrank_span {Q N : ℕ} (samples : Fin N → Qubits Q) :
    (sampleGramMatrix samples).rank =
      Module.finrank ℝ
        (Submodule.span ℝ (Set.range fun j : Fin N ↦ stateToReal Q (samples j))) := by
  rw [rank_sampleGramMatrix_eq_rank_sampleMatrix, Matrix.rank_eq_finrank_span_cols]
  let e := (WithLp.linearEquiv 2 ℝ ((Fin Q → Bool) ⊕ (Fin Q → Bool) → ℝ))
  have himg : Submodule.map e.toLinearMap
      (Submodule.span ℝ (Set.range fun j : Fin N ↦ stateToReal Q (samples j))) =
      Submodule.span ℝ (Set.range (sampleMatrix samples).col) := by
    rw [Submodule.map_span]
    congr 1
    ext v
    simp only [Set.mem_image, Set.mem_range, exists_exists_eq_and]
    constructor
    · rintro ⟨j, rfl⟩
      refine ⟨j, ?_⟩
      ext r
      rfl
    · rintro ⟨j, rfl⟩
      refine ⟨j, ?_⟩
      ext r
      rfl
  rw [← himg]
  exact LinearEquiv.finrank_map_eq e _

/-- Section 8 (line 362): if `N > 0` normalized `Q`-qubit samples lie in a real subspace `L` and
`rank S_N < finrank ℝ L`, then the discrete best-approximation error on the unit sphere of `L` is
at least `π / 2`. -/
theorem sample_rank_deficit_error_ge_pi_div_two {Q N : ℕ} (hN : 0 < N)
    (samples : Fin N → Qubits Q) (hnorm : ∀ j, ‖samples j‖ = 1)
    (L : Submodule ℝ (EuclideanSpace ℝ ((Fin Q → Bool) ⊕ (Fin Q → Bool))))
    (hL : ∀ j, stateToReal Q (samples j) ∈ L)
    (hrk : (sampleGramMatrix samples).rank < Module.finrank ℝ L) :
    let pts : Fin N → OrthodromicSphere L := fun j ↦
      ⟨⟨stateToReal Q (samples j), hL j⟩, by
        change ‖stateToReal Q (samples j)‖ = 1
        rw [(stateToReal Q).norm_map, hnorm j]⟩
    Real.pi / 2 ≤ ⨆ x : OrthodromicSphere L, Metric.infDist x (Set.range pts) := by
  intro pts
  refine sup_infDist_ge_pi_div_two_of_finrank_span_lt hN pts ?_
  have hspan_eq :
      Submodule.map L.subtype (Submodule.span ℝ (Set.range fun j : Fin N ↦ (pts j).val)) =
      Submodule.span ℝ (Set.range fun j : Fin N ↦ stateToReal Q (samples j)) := by
    rw [Submodule.map_span]
    congr 1
    ext v
    simp [pts]
  have hfin : Module.finrank ℝ (Submodule.span ℝ (Set.range fun j : Fin N ↦ (pts j).val)) =
      Module.finrank ℝ
        (Submodule.span ℝ (Set.range fun j : Fin N ↦ stateToReal Q (samples j))) := by
    rw [← hspan_eq]
    exact (Submodule.finrank_map_subtype_eq L _).symm
  rw [hfin, ← rank_sampleGramMatrix_eq_finrank_span]
  exact hrk

/-- Section 8 (line 370): variance bound for estimating `Re ⟨ψ, φ⟩ = 2 p - 1` from `M` independent
Hadamard-test Bernoulli trials with success probability `p`:
the estimator variance `4 p (1 - p) / M` is at most `1 / M`, hence `M ≥ ⌈1 / (δ ε²)⌉` yields
Chebyshev error bound `≤ δ` for tolerance `ε > 0`. -/
theorem hadamardTest_shot_variance_bound (p : ℝ) {ε δ : ℝ}
    (hε : 0 < ε) (hδ : 0 < δ) {M : ℕ} (hM : 1 / (δ * ε ^ 2) ≤ (M : ℝ)) :
    4 * p * (1 - p) / (M : ℝ) ≤ 1 / (M : ℝ) ∧
      4 * p * (1 - p) / ((M : ℝ) * ε ^ 2) ≤ δ := by
  have hM_pos : (0 : ℝ) < (M : ℝ) := lt_of_lt_of_le (by positivity) hM
  have hp_quad : 4 * p * (1 - p) ≤ 1 := by nlinarith [sq_nonneg (2 * p - 1)]
  constructor
  · exact div_le_div_of_nonneg_right hp_quad hM_pos.le
  · have h1 : 4 * p * (1 - p) / ((M : ℝ) * ε ^ 2) ≤ 1 / ((M : ℝ) * ε ^ 2) :=
      div_le_div_of_nonneg_right hp_quad (by positivity)
    have h2 : 1 / ((M : ℝ) * ε ^ 2) ≤ δ := by
      rw [div_le_iff₀ (by positivity)]
      rw [div_le_iff₀ (by positivity)] at hM
      linarith
    exact h1.trans h2

/-- Section 8 (lines 370–376): arithmetic complexity scaling inequalities combining
`O(N² ε⁻²)` QPU calls, `O(N³)` classical QR rank computation (`≤ O(N³ ε⁻²)`), and
`O(N^{⌈D/2⌉ + 1})` naive vertex-to-sample comparisons. -/
theorem section8_complexity_scaling_bounds {N D : ℕ} (hN : 1 ≤ N)
    {ε C_qpu C_qr C_vor : ℝ} (hε0 : 0 < ε) (hε1 : ε ≤ 1)
    (hCq : 0 ≤ C_qpu) (hCqr : 0 ≤ C_qr) {V : ℕ}
    (hV : (V : ℝ) ≤ C_vor * (N : ℝ) ^ ((D + 1) / 2)) :
    C_qpu * (N : ℝ) ^ 2 * ε⁻¹ ^ 2 + C_qr * (N : ℝ) ^ 3 ≤
        (C_qpu + C_qr) * (N : ℝ) ^ 3 * ε⁻¹ ^ 2 ∧
      (V : ℝ) * (N : ℝ) ≤ C_vor * (N : ℝ) ^ ((D + 1) / 2 + 1) := by
  have hN1 : (1 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN
  have hN_nn : (0 : ℝ) ≤ (N : ℝ) := by positivity
  have hinv : 1 ≤ ε⁻¹ := one_le_inv₀ hε0 |>.mpr hε1
  have hinv2 : 1 ≤ ε⁻¹ ^ 2 := by nlinarith
  constructor
  · have h1 : C_qpu * (N : ℝ) ^ 2 * ε⁻¹ ^ 2 ≤ C_qpu * (N : ℝ) ^ 3 * ε⁻¹ ^ 2 := by
      have hN23 : (N : ℝ) ^ 2 ≤ (N : ℝ) ^ 3 := by nlinarith
      exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hN23 hCq) (by positivity)
    have h2 : C_qr * (N : ℝ) ^ 3 ≤ C_qr * (N : ℝ) ^ 3 * ε⁻¹ ^ 2 := by
      calc C_qr * (N : ℝ) ^ 3 = C_qr * (N : ℝ) ^ 3 * 1 := (mul_one _).symm
        _ ≤ C_qr * (N : ℝ) ^ 3 * ε⁻¹ ^ 2 :=
            mul_le_mul_of_nonneg_left hinv2 (by positivity)
    linarith
  · rw [pow_succ]
    calc (V : ℝ) * (N : ℝ) ≤ C_vor * (N : ℝ) ^ ((D + 1) / 2) * (N : ℝ) :=
          mul_le_mul_of_nonneg_right hV hN_nn
      _ = C_vor * ((N : ℝ) ^ ((D + 1) / 2) * (N : ℝ)) := by ring

/-! ### Section 9: Efficient sequential isometric embedding into `ℝ^{dim S + 1}` (Eqs. (33)–(44)) -/

/-- State of the Section 9 sequential isometric embedding after processing the first `k` sample
vectors: `basisIdx` stores the ordered list `[β_0, …, β_{b-1}]` of chosen basis sample indices,
and `coords i j` stores the `j`-th coordinate `v_{i, j}` of the `i`-th embedded vector. -/
structure SeqEmbedState where
  /-- Ordered indices `[β_0, …, β_{b-1}]` of the current subspace basis `B_k`. -/
  basisIdx : List ℕ
  /-- Coordinate matrix `coords i j = v_{i, j}` (zero-indexed). -/
  coords : ℕ → ℕ → ℝ

/-- Recursively computes the first `n` coordinates `(v_{k, 0}, …, v_{k, n-1})` of the `k`-th
embedded vector using only the Gram entries `G k β_m` and previously computed basis coordinates
(Section 9, Eq. (44)). -/
noncomputable def seqEmbedPrefix (G : ℕ → ℕ → ℝ) (basisIdx : List ℕ) (coords : ℕ → ℕ → ℝ)
    (k : ℕ) : ℕ → (ℕ → ℝ)
  | 0 => fun _ ↦ 0
  | m + 1 =>
      let prev := seqEmbedPrefix G basisIdx coords k m
      let βm := basisIdx.getD m 0
      let wm := (G k βm - ∑ j ∈ Finset.range m, prev j * coords βm j) / coords βm m
      fun j ↦ if j = m then wm else prev j

/-- Stability of `seqEmbedPrefix`: increasing the prefix length does not alter earlier entries. -/
theorem seqEmbedPrefix_eq_of_lt (G : ℕ → ℕ → ℝ) (basisIdx : List ℕ) (coords : ℕ → ℕ → ℝ)
    (k : ℕ) : ∀ {m n j : ℕ}, j < m → m ≤ n →
      seqEmbedPrefix G basisIdx coords k n j = seqEmbedPrefix G basisIdx coords k m j := by
  intro m n j hjm hmn
  induction hmn with
  | refl => rfl
  | @step n' hmn' ih =>
    have hne : j ≠ n' := (lt_of_lt_of_le hjm hmn').ne
    simp only [seqEmbedPrefix, hne, ↓reduceIte]
    exact ih

/-- Recursive formula for the `m`-th coordinate computed by `seqEmbedPrefix` (Eq. (44)). -/
theorem seqEmbedPrefix_apply_of_lt (G : ℕ → ℕ → ℝ) (basisIdx : List ℕ) (coords : ℕ → ℕ → ℝ)
    (k : ℕ) {m n : ℕ} (hmn : m < n) :
    seqEmbedPrefix G basisIdx coords k n m =
      (G k (basisIdx.getD m 0) -
        ∑ j ∈ Finset.range m,
          seqEmbedPrefix G basisIdx coords k n j * coords (basisIdx.getD m 0) j) /
        coords (basisIdx.getD m 0) m := by
  rw [seqEmbedPrefix_eq_of_lt G basisIdx coords k (Nat.lt_succ_self m) hmn]
  simp only [seqEmbedPrefix, ↓reduceIte]
  congr 2
  refine Finset.sum_congr rfl fun j hj ↦ ?_
  rw [Finset.mem_range] at hj
  rw [seqEmbedPrefix_eq_of_lt G basisIdx coords k hj hmn.le]

/-- Full coordinate vector `v_k : ℕ → ℝ` produced at step `k` (Section 9, Eqs. (43)–(44)):
coordinates `0, …, b-1` from `seqEmbedPrefix`, coordinate `b` given by
`√(1 - ∑_{j < b} v_{k, j}²)`, and `0` for all `j > b`. -/
noncomputable def seqEmbedVec (G : ℕ → ℕ → ℝ) (basisIdx : List ℕ) (coords : ℕ → ℕ → ℝ)
    (k j : ℕ) : ℝ :=
  let b := basisIdx.length
  let w := seqEmbedPrefix G basisIdx coords k b
  if j < b then w j
  else if j = b then Real.sqrt (1 - ∑ i ∈ Finset.range b, (w i) ^ 2)
  else 0

/-- Single step of the Section 9 sequential embedding algorithm: maps sample `k` to `v_k` and
appends `k` to `basisIdx` iff `v_{k, b} ≠ 0` (line 468). -/
noncomputable def seqEmbedStep (G : ℕ → ℕ → ℝ) (st : SeqEmbedState) (k : ℕ) : SeqEmbedState :=
  let w := seqEmbedVec G st.basisIdx st.coords k
  let b := st.basisIdx.length
  { basisIdx := if w b ≠ 0 then st.basisIdx ++ [k] else st.basisIdx
    coords := fun i j ↦ if i = k then w j else st.coords i j }

/-- Full sequential isometric embedding state after processing samples `0, 1, …, k - 1`
(Section 9, Eqs. (35)–(44)). -/
noncomputable def seqEmbed (G : ℕ → ℕ → ℝ) : ℕ → SeqEmbedState
  | 0 => { basisIdx := [], coords := fun _ _ ↦ 0 }
  | k + 1 => seqEmbedStep G (seqEmbed G k) k

private lemma list_getD_append_left {α : Type*} (l₁ l₂ : List α) (d : α) {m : ℕ}
    (hm : m < l₁.length) :
    (l₁ ++ l₂).getD m d = l₁.getD m d := by
  simp [List.getD_eq_getElem?_getD, List.getElem?_append_left hm]

private lemma list_getD_append_singleton_self {α : Type*} (l : List α) (x d : α) :
    (l ++ [x]).getD l.length d = x := by
  simp [List.getD_eq_getElem?_getD]

/-- Inductive invariant for the Section 9 sequential isometric embedding algorithm:
after `k` steps on unit vectors `u : ℕ → E` with Gram function `G i j = ⟨u i, u j⟩`, there exists
an orthonormal family `q_0, …, q_{b-1}` (`b = basisIdx.length`) spanning `span ℝ (u '' Iio k)`
such that pivots are strictly positive, coordinates are upper-triangular and supported on `< b`,
and `u i = ∑_{j < b} v_{i, j} q_j` for every `i < k`. -/
theorem seqEmbed_invariant {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (u : ℕ → E) (hu : ∀ i, ‖u i‖ = 1) (k : ℕ) :
    let G : ℕ → ℕ → ℝ := fun i j ↦ inner ℝ (u i) (u j)
    let st := seqEmbed G k
    let b := st.basisIdx.length
    ∃ q : ℕ → E,
      (∀ m < b, ‖q m‖ = 1) ∧
      (∀ m < b, ∀ n < b, m ≠ n → inner ℝ (q m) (q n) = 0) ∧
      (∀ m < b, st.basisIdx.getD m 0 < k) ∧
      (∀ m < b, 0 < st.coords (st.basisIdx.getD m 0) m) ∧
      (∀ m < b, ∀ j, m < j → st.coords (st.basisIdx.getD m 0) j = 0) ∧
      (∀ i < k, ∀ j, b ≤ j → st.coords i j = 0) ∧
      (∀ i < k, u i = ∑ j ∈ Finset.range b, st.coords i j • q j) ∧
      Submodule.span ℝ (q '' Set.Iio b) = Submodule.span ℝ (u '' Set.Iio k) := by
  set G : ℕ → ℕ → ℝ := fun i j ↦ inner ℝ (u i) (u j)
  induction k with
  | zero =>
    refine ⟨fun _ ↦ 0, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · intro m hm; simp [seqEmbed] at hm
    · intro m hm; simp [seqEmbed] at hm
    · intro m hm; simp [seqEmbed] at hm
    · intro m hm; simp [seqEmbed] at hm
    · intro m hm; simp [seqEmbed] at hm
    · intro i hi; omega
    · intro i hi; omega
    · simp [seqEmbed]
  | succ k ih =>
    rcases ih with ⟨q, hq_norm, hq_orth, hidx_lt, hpiv_pos, hpiv_zero, hsupp, hexp, hspan⟩
    set st := seqEmbed G k
    set b := st.basisIdx.length
    set wPref := seqEmbedPrefix G st.basisIdx st.coords k b
    set w := seqEmbedVec G st.basisIdx st.coords k
    have hw_eq : ∀ m < b, wPref m = inner ℝ (u k) (q m) := by
      intro m
      induction m using Nat.strong_induction_on with
      | ind m ihm =>
        intro hm
        have hstep := seqEmbedPrefix_apply_of_lt G st.basisIdx st.coords k hm
        set βm := st.basisIdx.getD m 0
        have hβm_lt : βm < k := hidx_lt m hm
        have hpiv : 0 < st.coords βm m := hpiv_pos m hm
        have hu_βm : u βm =
            (∑ j ∈ Finset.range m, st.coords βm j • q j) + st.coords βm m • q m := by
          have h1 := hexp βm hβm_lt
          have htrunc : ∑ j ∈ Finset.range b, st.coords βm j • q j =
              ∑ j ∈ Finset.range (m + 1), st.coords βm j • q j := by
            symm
            refine Finset.sum_subset (Finset.range_mono hm) fun j hj hjnot ↦ ?_
            rw [Finset.mem_range] at hj hjnot
            rw [hpiv_zero m hm j (by omega), zero_smul]
          rw [h1, htrunc, Finset.sum_range_succ]
        have hG_eq : G k βm =
            (∑ j ∈ Finset.range m, wPref j * st.coords βm j) +
              st.coords βm m * inner ℝ (u k) (q m) := by
          change inner ℝ (u k) (u βm) = _
          rw [hu_βm, inner_add_right, inner_sum, real_inner_smul_right]
          congr 1
          refine Finset.sum_congr rfl fun j hj ↦ ?_
          rw [Finset.mem_range] at hj
          rw [real_inner_smul_right, ihm j hj (hj.trans hm), mul_comm]
        change seqEmbedPrefix G st.basisIdx st.coords k b m = inner ℝ (u k) (q m)
        rw [hstep]
        change (G k βm - ∑ j ∈ Finset.range m, wPref j * st.coords βm j) / st.coords βm m =
          inner ℝ (u k) (q m)
        rw [hG_eq]
        field_simp [hpiv.ne']
        ring
    set proj : E := ∑ j ∈ Finset.range b, wPref j • q j
    set r : E := u k - proj
    have hr_orth : ∀ j < b, inner ℝ r (q j) = 0 := by
      intro j hj
      rw [inner_sub_left, sum_inner]
      have hsum : ∑ i ∈ Finset.range b, inner ℝ (wPref i • q i) (q j) = wPref j := by
        rw [Finset.sum_eq_single j]
        · rw [real_inner_smul_left, real_inner_self_eq_norm_sq, hq_norm j hj]
          ring
        · intro i hi hij
          rw [Finset.mem_range] at hi
          rw [real_inner_smul_left, hq_orth i hi j hj hij, mul_zero]
        · intro hnot; exact absurd (Finset.mem_range.mpr hj) hnot
      rw [hsum, hw_eq j hj, sub_self]
    have hproj_norm_sq : ‖proj‖ ^ 2 = ∑ j ∈ Finset.range b, (wPref j) ^ 2 := by
      rw [← real_inner_self_eq_norm_sq, sum_inner]
      refine Finset.sum_congr rfl fun j hj ↦ ?_
      rw [Finset.mem_range] at hj
      rw [inner_sum, Finset.sum_eq_single j]
      · rw [real_inner_smul_left, real_inner_smul_right, real_inner_self_eq_norm_sq, hq_norm j hj]
        ring
      · intro i hi hij
        rw [Finset.mem_range] at hi
        rw [real_inner_smul_left, real_inner_smul_right, hq_orth j hj i hi hij.symm]
        ring
      · intro hnot; exact absurd (Finset.mem_range.mpr hj) hnot
    have hr_proj_orth : inner ℝ r proj = 0 := by
      rw [inner_sum]
      refine Finset.sum_eq_zero fun j hj ↦ ?_
      rw [Finset.mem_range] at hj
      rw [real_inner_smul_right, hr_orth j hj, mul_zero]
    have hpyth : ‖r‖ ^ 2 = 1 - ∑ j ∈ Finset.range b, (wPref j) ^ 2 := by
      have huk : u k = r + proj := by dsimp only [r]; abel
      have h1 : ‖u k‖ ^ 2 = ‖r‖ ^ 2 + ‖proj‖ ^ 2 := by
        rw [huk, norm_add_sq_real, hr_proj_orth]; ring
      rw [hu k, hproj_norm_sq] at h1
      linarith
    have hwb : w b = ‖r‖ := by
      change (if b < b then wPref b else if b = b then
        Real.sqrt (1 - ∑ i ∈ Finset.range b, (wPref i) ^ 2) else 0) = ‖r‖
      simp only [lt_irrefl, ↓reduceIte, ← hpyth, Real.sqrt_sq (norm_nonneg r)]
    have hw_lt : ∀ j < b, w j = wPref j := by
      intro j hj
      change (if j < b then wPref j else _) = wPref j
      simp [hj]
    have hw_gt : ∀ j, b < j → w j = 0 := by
      intro j hj
      have h1 : ¬ j < b := by omega
      have h2 : j ≠ b := by omega
      change (if j < b then wPref j else if j = b then _ else 0) = 0
      simp [h1, h2]
    have hIio_succ : u '' Set.Iio (k + 1) = insert (u k) (u '' Set.Iio k) := by
      ext x
      simp only [Set.mem_image, Set.mem_Iio, Set.mem_insert_iff]
      constructor
      · rintro ⟨i, hi, rfl⟩
        rcases Nat.lt_succ_iff_lt_or_eq.mp hi with hlt | rfl
        · right; exact ⟨i, hlt, rfl⟩
        · left; rfl
      · rintro (rfl | ⟨i, hi, rfl⟩)
        · exact ⟨k, Nat.lt_succ_self k, rfl⟩
        · exact ⟨i, Nat.lt_succ_of_lt hi, rfl⟩
    have hst_next : seqEmbed G (k + 1) =
        { basisIdx := if w b ≠ 0 then st.basisIdx ++ [k] else st.basisIdx
          coords := fun i j ↦ if i = k then w j else st.coords i j } := rfl
    by_cases hwb0 : w b = 0
    · have hr0 : r = 0 := norm_eq_zero.mp (hwb.symm.trans hwb0)
      have huk_eq : u k = proj := sub_eq_zero.mp hr0
      have hst_eq : seqEmbed G (k + 1) =
          { basisIdx := st.basisIdx
            coords := fun i j ↦ if i = k then w j else st.coords i j } := by
        rw [hst_next]; simp [hwb0]
      refine ⟨q, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
      · rw [hst_eq]; exact hq_norm
      · rw [hst_eq]; exact hq_orth
      · intro m hm
        rw [hst_eq] at hm ⊢
        exact Nat.lt_succ_of_lt (hidx_lt m hm)
      · intro m hm
        rw [hst_eq] at hm ⊢
        dsimp only
        have hne : st.basisIdx.getD m 0 ≠ k := (hidx_lt m hm).ne
        simp only [hne, ↓reduceIte]
        exact hpiv_pos m hm
      · intro m hm j hmj
        rw [hst_eq] at hm ⊢
        dsimp only
        have hne : st.basisIdx.getD m 0 ≠ k := (hidx_lt m hm).ne
        simp only [hne, ↓reduceIte]
        exact hpiv_zero m hm j hmj
      · intro i hi j hbj
        rw [hst_eq] at hbj ⊢
        dsimp only
        split_ifs with hik
        · rcases eq_or_lt_of_le hbj with rfl | hgt
          · exact hwb0
          · exact hw_gt j hgt
        · exact hsupp i (by omega) j hbj
      · intro i hi
        rw [hst_eq]
        dsimp only
        split_ifs with hik
        · subst hik
          rw [huk_eq]
          refine Finset.sum_congr rfl fun j hj ↦ ?_
          rw [Finset.mem_range] at hj
          rw [hw_lt j hj]
        · exact hexp i (by omega)
      · rw [hst_eq]
        dsimp only
        rw [hIio_succ, Submodule.span_insert_eq_span, hspan]
        rw [← hspan, huk_eq]
        refine Submodule.sum_mem _ fun j hj ↦ ?_
        rw [Finset.mem_range] at hj
        exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨j, hj, rfl⟩)
    · have hr_pos : 0 < ‖r‖ := lt_of_le_of_ne (norm_nonneg r) (fun h ↦ hwb0 (hwb.trans h.symm))
      let q' : ℕ → E := fun j ↦ if j = b then (‖r‖⁻¹ : ℝ) • r else q j
      have hst_eq : seqEmbed G (k + 1) =
          { basisIdx := st.basisIdx ++ [k]
            coords := fun i j ↦ if i = k then w j else st.coords i j } := by
        rw [hst_next]; simp [hwb0]
      have hlen' : (seqEmbed G (k + 1)).basisIdx.length = b + 1 := by
        rw [hst_eq]; simp [b]
      have hq'_norm : ∀ m < b + 1, ‖q' m‖ = 1 := by
        intro m hm
        dsimp only [q']
        split_ifs with hmb
        · rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hr_pos.le),
            inv_mul_cancel₀ hr_pos.ne']
        · exact hq_norm m (by omega)
      have hq'_orth : ∀ m < b + 1, ∀ n < b + 1, m ≠ n → inner ℝ (q' m) (q' n) = 0 := by
        intro m hm n hn hmn
        dsimp only [q']
        split_ifs with h1 h2
        · exact absurd (h1.trans h2.symm) hmn
        · rw [real_inner_smul_left, hr_orth n (by omega), mul_zero]
        · rw [real_inner_smul_right, real_inner_comm, hr_orth m (by omega), mul_zero]
        · exact hq_orth m (by omega) n (by omega) hmn
      have hq'_span : Submodule.span ℝ (q' '' Set.Iio (b + 1)) =
          Submodule.span ℝ (u '' Set.Iio (k + 1)) := by
        have hq_img : q' '' Set.Iio (b + 1) = insert (q' b) (q '' Set.Iio b) := by
          ext x
          simp only [Set.mem_image, Set.mem_Iio, Set.mem_insert_iff]
          constructor
          · rintro ⟨j, hj, rfl⟩
            rcases Nat.lt_succ_iff_lt_or_eq.mp hj with hlt | rfl
            · right; exact ⟨j, hlt, by simp [q', hlt.ne]⟩
            · left; rfl
          · rintro (rfl | ⟨j, hj, rfl⟩)
            · exact ⟨b, Nat.lt_succ_self b, rfl⟩
            · exact ⟨j, Nat.lt_succ_of_lt hj, by simp [q', hj.ne]⟩
        rw [hq_img, hIio_succ, Submodule.span_insert, Submodule.span_insert, hspan]
        refine le_antisymm ?_ ?_
        · refine sup_le ?_ le_sup_right
          rw [Submodule.span_singleton_le_iff_mem]
          have hqb_eq : q' b = (‖r‖⁻¹ : ℝ) • u k - (‖r‖⁻¹ : ℝ) • proj := by
            simp only [q', ↓reduceIte, r, smul_sub]
          rw [hqb_eq]
          refine Submodule.sub_mem _ ?_ ?_
          · exact Submodule.mem_sup_left (Submodule.smul_mem _ _ (Submodule.subset_span rfl))
          · refine Submodule.mem_sup_right (Submodule.smul_mem _ _ ?_)
            rw [← hspan]
            refine Submodule.sum_mem _ fun j hj ↦ ?_
            rw [Finset.mem_range] at hj
            exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨j, hj, rfl⟩)
        · refine sup_le ?_ le_sup_right
          rw [Submodule.span_singleton_le_iff_mem]
          have huk_eq : u k = ‖r‖ • q' b + proj := by
            simp only [q', ↓reduceIte, smul_smul, mul_inv_cancel₀ hr_pos.ne', one_smul, r]
            abel
          rw [huk_eq]
          refine Submodule.add_mem _ ?_ ?_
          · exact Submodule.mem_sup_left (Submodule.smul_mem _ _ (Submodule.subset_span rfl))
          · refine Submodule.mem_sup_right ?_
            rw [← hspan]
            refine Submodule.sum_mem _ fun j hj ↦ ?_
            rw [Finset.mem_range] at hj
            exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨j, hj, rfl⟩)
      refine ⟨q', ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
      · simpa only [hlen'] using hq'_norm
      · simpa only [hlen'] using hq'_orth
      · intro m hm
        rw [hlen'] at hm
        rw [hst_eq]; dsimp only
        rcases Nat.lt_succ_iff_lt_or_eq.mp hm with hlt | rfl
        · rw [list_getD_append_left _ _ _ hlt]
          exact Nat.lt_succ_of_lt (hidx_lt m hlt)
        · rw [list_getD_append_singleton_self]
          exact Nat.lt_succ_self k
      · intro m hm
        rw [hlen'] at hm
        rw [hst_eq]; dsimp only
        rcases Nat.lt_succ_iff_lt_or_eq.mp hm with hlt | rfl
        · rw [list_getD_append_left _ _ _ hlt]
          have hne : st.basisIdx.getD m 0 ≠ k := (hidx_lt m hlt).ne
          simp only [hne, ↓reduceIte]
          exact hpiv_pos m hlt
        · rw [list_getD_append_singleton_self]
          simp only [↓reduceIte]
          exact hwb ▸ hr_pos
      · intro m hm j hmj
        rw [hlen'] at hm
        rw [hst_eq]; dsimp only
        rcases Nat.lt_succ_iff_lt_or_eq.mp hm with hlt | rfl
        · rw [list_getD_append_left _ _ _ hlt]
          have hne : st.basisIdx.getD m 0 ≠ k := (hidx_lt m hlt).ne
          simp only [hne, ↓reduceIte]
          exact hpiv_zero m hlt j hmj
        · rw [list_getD_append_singleton_self]
          simp only [↓reduceIte]
          exact hw_gt j hmj
      · intro i hi j hbj
        rw [hlen'] at hbj
        rw [hst_eq]; dsimp only
        split_ifs with hik
        · exact hw_gt j (by omega)
        · exact hsupp i (by omega) j (by omega)
      · intro i hi
        rw [hlen', hst_eq]; dsimp only
        split_ifs with hik
        · subst hik
          rw [Finset.sum_range_succ]
          have hsum_prev : ∑ j ∈ Finset.range b, w j • q' j = proj := by
            refine Finset.sum_congr rfl fun j hj ↦ ?_
            rw [Finset.mem_range] at hj
            simp only [q', hj.ne, ↓reduceIte, hw_lt j hj]
          rw [hsum_prev, hwb]
          simp only [q', ↓reduceIte, smul_smul, mul_inv_cancel₀ hr_pos.ne', one_smul, r]
          abel
        · rw [Finset.sum_range_succ, hsupp i (by omega) b le_rfl, zero_smul, add_zero]
          rw [hexp i (by omega)]
          refine Finset.sum_congr rfl fun j hj ↦ ?_
          rw [Finset.mem_range] at hj
          simp only [q', hj.ne, ↓reduceIte]
      · simpa only [hlen'] using hq'_span

/-- Section 9 (Eqs. (35)–(44)): exact Gram isometry — for all `i, j < k`, the Euclidean inner
product of the embedded coordinate vectors `v_i` and `v_j` equals `⟨u i, u j⟩`. -/
theorem seqEmbed_gram_isometry {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (u : ℕ → E) (hu : ∀ i, ‖u i‖ = 1) (k : ℕ) {i j : ℕ} (hi : i < k) (hj : j < k) :
    let G : ℕ → ℕ → ℝ := fun a b ↦ inner ℝ (u a) (u b)
    let st := seqEmbed G k
    ∑ m ∈ Finset.range st.basisIdx.length, st.coords i m * st.coords j m =
      inner ℝ (u i) (u j) := by
  dsimp only
  set G : ℕ → ℕ → ℝ := fun a b ↦ inner ℝ (u a) (u b)
  rcases seqEmbed_invariant u hu k with
    ⟨q, hq_norm, hq_orth, _, _, _, _, hexp, _⟩
  rw [hexp i hi, hexp j hj, sum_inner]
  refine Finset.sum_congr rfl fun m hm ↦ ?_
  rw [Finset.mem_range] at hm
  rw [inner_sum, Finset.sum_eq_single m]
  · rw [real_inner_smul_left, real_inner_smul_right, real_inner_self_eq_norm_sq, hq_norm m hm]
    ring
  · intro n hn hnm
    rw [Finset.mem_range] at hn
    rw [real_inner_smul_left, real_inner_smul_right, hq_orth m hm n hn hnm.symm]
    ring
  · intro hnot; exact absurd (Finset.mem_range.mpr hm) hnot

/-- Section 9: every embedded vector `v_i` (`i < k`) has unit Euclidean norm. -/
theorem seqEmbed_norm_sq {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (u : ℕ → E) (hu : ∀ i, ‖u i‖ = 1) (k : ℕ) {i : ℕ} (hi : i < k) :
    let G : ℕ → ℕ → ℝ := fun a b ↦ inner ℝ (u a) (u b)
    let st := seqEmbed G k
    ∑ m ∈ Finset.range st.basisIdx.length, (st.coords i m) ^ 2 = 1 := by
  dsimp only
  have h := seqEmbed_gram_isometry u hu k hi hi
  dsimp only at h
  rw [real_inner_self_eq_norm_sq, hu i, one_pow] at h
  simpa only [sq] using h

/-- Section 9 (Eq. (34)): the number of basis vectors `b_k` selected after `k` steps equals
`dim_ℝ span {u_0, …, u_{k-1}}`. -/
theorem seqEmbed_dim_eq_finrank_span {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (u : ℕ → E) (hu : ∀ i, ‖u i‖ = 1) (k : ℕ) :
    let G : ℕ → ℕ → ℝ := fun a b ↦ inner ℝ (u a) (u b)
    (seqEmbed G k).basisIdx.length =
      Module.finrank ℝ (Submodule.span ℝ (u '' Set.Iio k)) := by
  dsimp only
  set G : ℕ → ℕ → ℝ := fun a b ↦ inner ℝ (u a) (u b)
  set b := (seqEmbed G k).basisIdx.length
  rcases seqEmbed_invariant u hu k with
    ⟨q, hq_norm, hq_orth, _, _, _, _, _, hspan⟩
  rw [← hspan]
  have horth : Orthonormal ℝ (fun m : Fin b ↦ q m.1) := by
    rw [orthonormal_iff_ite]
    intro m n
    split_ifs with hmn
    · subst hmn; rw [real_inner_self_eq_norm_sq, hq_norm m.1 m.2, one_pow]
    · exact hq_orth m.1 m.2 n.1 n.2 (Fin.val_ne_of_ne hmn)
  have hrange : Set.range (fun m : Fin b ↦ q m.1) = q '' Set.Iio b := by
    ext x
    simp only [Set.mem_range, Set.mem_image, Set.mem_Iio]
    exact ⟨fun ⟨m, hm⟩ ↦ ⟨m.1, m.2, hm⟩, fun ⟨m, hm, hx⟩ ↦ ⟨⟨m, hm⟩, hx⟩⟩
  rw [← hrange, finrank_span_eq_card horth.linearIndependent, Fintype.card_fin]

/-- Section 9 (lines 415, 432, 449, 468): sample `k` is added to the basis `B_{k+1}` iff its
trailing coordinate `v_{k, b_k}` is nonzero, iff `u k ∉ span {u_0, …, u_{k-1}}`. -/
theorem seqEmbed_basis_addition_iff {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (u : ℕ → E) (hu : ∀ i, ‖u i‖ = 1) (k : ℕ) :
    let G : ℕ → ℕ → ℝ := fun a b ↦ inner ℝ (u a) (u b)
    let st := seqEmbed G k
    seqEmbedVec G st.basisIdx st.coords k st.basisIdx.length ≠ 0 ↔
      u k ∉ Submodule.span ℝ (u '' Set.Iio k) := by
  dsimp only
  set G : ℕ → ℕ → ℝ := fun a b ↦ inner ℝ (u a) (u b)
  set st := seqEmbed G k
  set b := st.basisIdx.length
  have hdim_k := seqEmbed_dim_eq_finrank_span u hu k
  have hdim_k1 := seqEmbed_dim_eq_finrank_span u hu (k + 1)
  dsimp only at hdim_k hdim_k1
  have hIio : u '' Set.Iio (k + 1) = insert (u k) (u '' Set.Iio k) := by
    ext x
    simp only [Set.mem_image, Set.mem_Iio, Set.mem_insert_iff]
    constructor
    · rintro ⟨i, hi, rfl⟩
      rcases Nat.lt_succ_iff_lt_or_eq.mp hi with hlt | rfl
      · right; exact ⟨i, hlt, rfl⟩
      · left; rfl
    · rintro (rfl | ⟨i, hi, rfl⟩)
      · exact ⟨k, Nat.lt_succ_self k, rfl⟩
      · exact ⟨i, Nat.lt_succ_of_lt hi, rfl⟩
  have hfin_k : FiniteDimensional ℝ (Submodule.span ℝ (u '' Set.Iio k)) := by
    have hfinset : (u '' Set.Iio k).Finite := (Set.finite_lt_nat k).image u
    exact FiniteDimensional.span_of_finite ℝ hfinset
  have hlen_step : (seqEmbed G (k + 1)).basisIdx.length =
      if seqEmbedVec G st.basisIdx st.coords k b ≠ 0 then b + 1 else b := by
    simp only [seqEmbed, seqEmbedStep, st, b]
    split_ifs <;> simp
  constructor
  · intro hne hmem
    have hsame : Submodule.span ℝ (u '' Set.Iio (k + 1)) = Submodule.span ℝ (u '' Set.Iio k) := by
      rw [hIio, Submodule.span_insert_eq_span hmem]
    rw [hsame, ← hdim_k, hlen_step] at hdim_k1
    simp only [hne, ne_eq, not_false_eq_true, ↓reduceIte] at hdim_k1
    change b + 1 = b at hdim_k1
    omega
  · intro hnotmem hzero
    have hlt : Module.finrank ℝ (Submodule.span ℝ (u '' Set.Iio k)) <
        Module.finrank ℝ (Submodule.span ℝ (u '' Set.Iio (k + 1))) := by
      rw [hIio]
      have hss : Submodule.span ℝ (u '' Set.Iio k) <
          Submodule.span ℝ (insert (u k) (u '' Set.Iio k)) := by
        refine lt_of_le_of_ne (Submodule.span_mono (Set.subset_insert _ _)) fun heq ↦ ?_
        apply hnotmem
        rw [heq]
        exact Submodule.subset_span (Set.mem_insert _ _)
      have hfin_k1 : FiniteDimensional ℝ (Submodule.span ℝ (insert (u k) (u '' Set.Iio k))) :=
        FiniteDimensional.span_of_finite ℝ (((Set.finite_lt_nat k).image u).insert (u k))
      exact Submodule.finrank_lt_finrank_of_lt hss
    rw [← hdim_k, ← hdim_k1, hlen_step] at hlt
    simp only [hzero, ne_eq, not_true_eq_false, ↓reduceIte] at hlt
    exact lt_irrefl _ hlt

/-- Unit-sphere embedding into `OrthodromicSphere (EuclideanSpace ℝ (Fin D))` produced by the
Section 9 algorithm for `Q`-qubit states whenever `b_k ≤ D` (e.g., `D = dim_ℝ S + 1`). -/
noncomputable def seqEmbedSphere {Q : ℕ} (samples : ℕ → Qubits Q) (hnorm : ∀ i, ‖samples i‖ = 1)
    (k D : ℕ) (hD : (seqEmbed (fun a b ↦ (inner ℂ (samples a) (samples b)).re) k).basisIdx.length ≤
      D) {i : ℕ} (hi : i < k) :
    OrthodromicSphere (EuclideanSpace ℝ (Fin D)) :=
  let G : ℕ → ℕ → ℝ := fun a b ↦ (inner ℂ (samples a) (samples b)).re
  let st := seqEmbed G k
  ⟨WithLp.toLp 2 (fun m : Fin D ↦ st.coords i m.1), by
    have hG_eq : G = fun a b ↦ inner ℝ (stateToReal Q (samples a)) (stateToReal Q (samples b)) := by
      ext a b; exact (inner_stateToReal Q (samples a) (samples b)).symm
    have hu : ∀ a, ‖stateToReal Q (samples a)‖ = 1 := fun a ↦ by
      rw [(stateToReal Q).norm_map, hnorm a]
    have hsq : ∑ m ∈ Finset.range st.basisIdx.length, (st.coords i m) ^ 2 = 1 := by
      simpa only [st, hG_eq] using seqEmbed_norm_sq (fun a ↦ stateToReal Q (samples a)) hu k hi
    have hsupp : ∀ j, st.basisIdx.length ≤ j → st.coords i j = 0 := by
      rcases seqEmbed_invariant (fun a ↦ stateToReal Q (samples a)) hu k with
        ⟨_, _, _, _, _, _, hs, _, _⟩
      simpa only [st, hG_eq] using hs i hi
    have hnorm_sq : ‖WithLp.toLp 2 (fun m : Fin D ↦ st.coords i m.1)‖ ^ 2 = 1 := by
      rw [EuclideanSpace.norm_sq_eq]
      have h1 : ∑ m : Fin D, ‖st.coords i m.1‖ ^ 2 =
          ∑ m ∈ Finset.range D, (st.coords i m) ^ 2 := by
        rw [Fin.sum_univ_eq_sum_range (fun m ↦ ‖st.coords i m‖ ^ 2)]
        refine Finset.sum_congr rfl fun m _ ↦ by simp [Real.norm_eq_abs, sq_abs]
      have h2 : ∑ m ∈ Finset.range D, (st.coords i m) ^ 2 =
          ∑ m ∈ Finset.range st.basisIdx.length, (st.coords i m) ^ 2 := by
        symm
        refine Finset.sum_subset (Finset.range_mono hD) fun m hm hmnot ↦ ?_
        rw [Finset.mem_range] at hm hmnot
        rw [hsupp m (by omega)]; ring
      rw [h1, h2, hsq]
    nlinarith [norm_nonneg (WithLp.toLp 2 (fun m : Fin D ↦ st.coords i m.1))]⟩

/-- Section 9: the sequential embedding into `OrthodromicSphere (EuclideanSpace ℝ (Fin D))`
preserves all pairwise orthodromic distances of `Q`-qubit states identically. -/
theorem seqEmbedSphere_dist_eq {Q : ℕ} (samples : ℕ → Qubits Q) (hnorm : ∀ i, ‖samples i‖ = 1)
    (k D : ℕ) (hD : (seqEmbed (fun a b ↦ (inner ℂ (samples a) (samples b)).re) k).basisIdx.length ≤
      D) {i j : ℕ} (hi : i < k) (hj : j < k) :
    dist (seqEmbedSphere samples hnorm k D hD hi) (seqEmbedSphere samples hnorm k D hD hj) =
      Real.arccos (inner ℂ (samples i) (samples j)).re := by
  set G : ℕ → ℕ → ℝ := fun a b ↦ (inner ℂ (samples a) (samples b)).re
  set st := seqEmbed G k
  have hG_eq : G = fun a b ↦ inner ℝ (stateToReal Q (samples a)) (stateToReal Q (samples b)) := by
    ext a b; exact (inner_stateToReal Q (samples a) (samples b)).symm
  have hu : ∀ a, ‖stateToReal Q (samples a)‖ = 1 := fun a ↦ by
    rw [(stateToReal Q).norm_map, hnorm a]
  have hiso : ∑ m ∈ Finset.range st.basisIdx.length, st.coords i m * st.coords j m =
      (inner ℂ (samples i) (samples j)).re := by
    have h := seqEmbed_gram_isometry (fun a ↦ stateToReal Q (samples a)) hu k hi hj
    dsimp only at h
    rw [inner_stateToReal] at h
    simpa only [st, hG_eq] using h
  have hsupp : ∀ m, st.basisIdx.length ≤ m → st.coords i m = 0 := by
    rcases seqEmbed_invariant (fun a ↦ stateToReal Q (samples a)) hu k with
      ⟨_, _, _, _, _, _, hs, _, _⟩
    simpa only [st, hG_eq] using hs i hi
  rw [OrthodromicSphere.dist_eq_arccos]
  congr 1
  change inner ℝ (WithLp.toLp 2 (fun m : Fin D ↦ st.coords i m.1))
    (WithLp.toLp 2 (fun m : Fin D ↦ st.coords j m.1)) = (inner ℂ (samples i) (samples j)).re
  rw [PiLp.inner_apply, Fin.sum_univ_eq_sum_range (fun m ↦ inner ℝ (st.coords i m) (st.coords j m))]
  have hsum : ∑ m ∈ Finset.range D, inner ℝ (st.coords i m) (st.coords j m) =
      ∑ m ∈ Finset.range st.basisIdx.length, st.coords i m * st.coords j m := by
    have h1 : ∑ m ∈ Finset.range D, inner ℝ (st.coords i m) (st.coords j m) =
        ∑ m ∈ Finset.range D, st.coords i m * st.coords j m := by
      refine Finset.sum_congr rfl fun m _ ↦ by simp [RCLike.inner_apply, mul_comm]
    rw [h1]
    symm
    refine Finset.sum_subset (Finset.range_mono hD) fun m hm hmnot ↦ ?_
    rw [Finset.mem_range] at hm hmnot
    rw [hsupp m (by omega), zero_mul]
  rw [hsum, hiso]

/-! ### Explicit closed forms for `k = 1, 2, 3` (Section 9, Eqs. (35)–(43)) -/

/-- Section 9, Eq. (35): the first sample is always mapped to `e_0 = (1, 0, 0, …)` with
`B_1 = [0]`. -/
theorem seqEmbed_step_one (G : ℕ → ℕ → ℝ) :
    (seqEmbed G 1).basisIdx = [0] ∧
      (seqEmbed G 1).coords 0 0 = 1 ∧
      ∀ j, 1 ≤ j → (seqEmbed G 1).coords 0 j = 0 := by
  have hw0 : seqEmbedVec G [] (fun _ _ ↦ 0) 0 0 = 1 := by
    simp [seqEmbedVec]
  have hw_gt : ∀ j, 1 ≤ j → seqEmbedVec G [] (fun _ _ ↦ 0) 0 j = 0 := by
    intro j hj
    have hne : j ≠ 0 := by omega
    simp [seqEmbedVec, hne]
  refine ⟨?_, ?_, ?_⟩
  · simp [seqEmbed, seqEmbedStep, hw0]
  · simp [seqEmbed, seqEmbedStep, hw0]
  · intro j hj
    simp [seqEmbed, seqEmbedStep, hw_gt j hj]

/-- Section 9, Eqs. (36)–(38): the second sample is mapped to
`v_1 = (G 1 0, √(1 - (G 1 0)²), 0, …)` and appended to `B_2` iff `v_{1, 1} ≠ 0`. -/
theorem seqEmbed_step_two (G : ℕ → ℕ → ℝ) :
    let st2 := seqEmbed G 2
    st2.coords 1 0 = G 1 0 ∧
      st2.coords 1 1 = Real.sqrt (1 - (G 1 0) ^ 2) ∧
      (∀ j, 2 ≤ j → st2.coords 1 j = 0) ∧
      st2.basisIdx = if Real.sqrt (1 - (G 1 0) ^ 2) ≠ 0 then [0, 1] else [0] := by
  rcases seqEmbed_step_one G with ⟨hb1, hc00, _⟩
  have hst2 : seqEmbed G 2 = seqEmbedStep G (seqEmbed G 1) 1 := rfl
  have hlen1 : (seqEmbed G 1).basisIdx.length = 1 := by rw [hb1]; rfl
  have hpref0 : seqEmbedPrefix G (seqEmbed G 1).basisIdx (seqEmbed G 1).coords 1 1 0 = G 1 0 := by
    simp [seqEmbedPrefix, hb1, hc00]
  have hw0 : seqEmbedVec G (seqEmbed G 1).basisIdx (seqEmbed G 1).coords 1 0 = G 1 0 := by
    simp [seqEmbedVec, hlen1, hpref0]
  have hw1 : seqEmbedVec G (seqEmbed G 1).basisIdx (seqEmbed G 1).coords 1 1 =
      Real.sqrt (1 - (G 1 0) ^ 2) := by
    simp [seqEmbedVec, hlen1, hpref0]
  have hw_gt : ∀ j, 2 ≤ j →
      seqEmbedVec G (seqEmbed G 1).basisIdx (seqEmbed G 1).coords 1 j = 0 := by
    intro j hj
    have h1 : ¬ j < 1 := by omega
    have h2 : j ≠ 1 := by omega
    simp [seqEmbedVec, hlen1, h1, h2]
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [hst2, seqEmbedStep]; dsimp only; simp only [↓reduceIte, hw0]
  · rw [hst2, seqEmbedStep]; dsimp only; simp only [↓reduceIte, hw1]
  · intro j hj; rw [hst2, seqEmbedStep]; dsimp only; simp only [↓reduceIte, hw_gt j hj]
  · rw [hst2, seqEmbedStep]; dsimp only; rw [hlen1, hw1, hb1]; rfl

/-- Section 9, Eqs. (39)–(41): when `v_2 ∉ B_2` (`√(1 - (G 1 0)²) = 0`), the third sample is
mapped to `v_2 = (G 2 0, √(1 - (G 2 0)²), 0, …)`. -/
theorem seqEmbed_step_three_dep (G : ℕ → ℕ → ℝ) (hdep : Real.sqrt (1 - (G 1 0) ^ 2) = 0) :
    let st3 := seqEmbed G 3
    st3.coords 2 0 = G 2 0 ∧
      st3.coords 2 1 = Real.sqrt (1 - (G 2 0) ^ 2) ∧
      (∀ j, 2 ≤ j → st3.coords 2 j = 0) := by
  rcases seqEmbed_step_one G with ⟨_, hc00, _⟩
  rcases seqEmbed_step_two G with ⟨_, _, _, hb2⟩
  have hb2' : (seqEmbed G 2).basisIdx = [0] := by simpa [hdep] using hb2
  have hc00' : (seqEmbed G 2).coords 0 0 = 1 := by
    have hst2 : seqEmbed G 2 = seqEmbedStep G (seqEmbed G 1) 1 := rfl
    rw [hst2, seqEmbedStep]; dsimp only; simpa using hc00
  have hlen2 : (seqEmbed G 2).basisIdx.length = 1 := by rw [hb2']; rfl
  have hpref0 : seqEmbedPrefix G (seqEmbed G 2).basisIdx (seqEmbed G 2).coords 2 1 0 = G 2 0 := by
    simp [seqEmbedPrefix, hb2', hc00']
  have hw0 : seqEmbedVec G (seqEmbed G 2).basisIdx (seqEmbed G 2).coords 2 0 = G 2 0 := by
    simp [seqEmbedVec, hlen2, hpref0]
  have hw1 : seqEmbedVec G (seqEmbed G 2).basisIdx (seqEmbed G 2).coords 2 1 =
      Real.sqrt (1 - (G 2 0) ^ 2) := by
    simp [seqEmbedVec, hlen2, hpref0]
  have hw_gt : ∀ j, 2 ≤ j →
      seqEmbedVec G (seqEmbed G 2).basisIdx (seqEmbed G 2).coords 2 j = 0 := by
    intro j hj
    have h1 : ¬ j < 1 := by omega
    have h2 : j ≠ 1 := by omega
    simp [seqEmbedVec, hlen2, h1, h2]
  have hst3 : seqEmbed G 3 = seqEmbedStep G (seqEmbed G 2) 2 := rfl
  refine ⟨?_, ?_, ?_⟩
  · rw [hst3, seqEmbedStep]; dsimp only; simp only [↓reduceIte, hw0]
  · rw [hst3, seqEmbedStep]; dsimp only; simp only [↓reduceIte, hw1]
  · intro j hj; rw [hst3, seqEmbedStep]; dsimp only; simp only [↓reduceIte, hw_gt j hj]

/-- Section 9, Eqs. (42)–(43): when `v_2 ∈ B_2` (`v_{1, 1} = √(1 - (G 1 0)²) ≠ 0`), the third
sample is mapped to
`v_2 = (G 2 0, (G 2 1 - v_{2, 0} v_{1, 0}) / v_{1, 1}, √(1 - v_{2, 0}² - v_{2, 1}²), 0, …)`. -/
theorem seqEmbed_step_three_indep (G : ℕ → ℕ → ℝ) (hind : Real.sqrt (1 - (G 1 0) ^ 2) ≠ 0) :
    let st3 := seqEmbed G 3
    let v10 := G 1 0
    let v11 := Real.sqrt (1 - (G 1 0) ^ 2)
    let v20 := G 2 0
    let v21 := (G 2 1 - v20 * v10) / v11
    st3.coords 2 0 = v20 ∧
      st3.coords 2 1 = v21 ∧
      st3.coords 2 2 = Real.sqrt (1 - v20 ^ 2 - v21 ^ 2) ∧
      (∀ j, 3 ≤ j → st3.coords 2 j = 0) := by
  rcases seqEmbed_step_one G with ⟨_, hc00, _⟩
  rcases seqEmbed_step_two G with ⟨hc10, hc11, _, hb2⟩
  have hb2' : (seqEmbed G 2).basisIdx = [0, 1] := by simpa [hind] using hb2
  have hc00' : (seqEmbed G 2).coords 0 0 = 1 := by
    have hst2 : seqEmbed G 2 = seqEmbedStep G (seqEmbed G 1) 1 := rfl
    rw [hst2, seqEmbedStep]; dsimp only; simpa using hc00
  have hlen2 : (seqEmbed G 2).basisIdx.length = 2 := by rw [hb2']; rfl
  set v10 := G 1 0
  set v11 := Real.sqrt (1 - (G 1 0) ^ 2)
  set v20 := G 2 0
  set v21 := (G 2 1 - v20 * v10) / v11
  have hpref0 : seqEmbedPrefix G (seqEmbed G 2).basisIdx (seqEmbed G 2).coords 2 2 0 = v20 := by
    simp [seqEmbedPrefix, hb2', hc00', v20]
  have hpref1 : seqEmbedPrefix G (seqEmbed G 2).basisIdx (seqEmbed G 2).coords 2 2 1 = v21 := by
    simp [seqEmbedPrefix, hb2', hc00', hc10, hc11, v10, v11, v20, v21]
  have hw0 : seqEmbedVec G (seqEmbed G 2).basisIdx (seqEmbed G 2).coords 2 0 = v20 := by
    simp [seqEmbedVec, hlen2, hpref0]
  have hw1 : seqEmbedVec G (seqEmbed G 2).basisIdx (seqEmbed G 2).coords 2 1 = v21 := by
    simp [seqEmbedVec, hlen2, hpref1]
  have hw2 : seqEmbedVec G (seqEmbed G 2).basisIdx (seqEmbed G 2).coords 2 2 =
      Real.sqrt (1 - v20 ^ 2 - v21 ^ 2) := by
    simp only [seqEmbedVec, hlen2, lt_irrefl, ↓reduceIte, Finset.sum_range_succ,
      Finset.sum_range_zero, zero_add, hpref0, hpref1]
    congr 1; ring
  have hw_gt : ∀ j, 3 ≤ j →
      seqEmbedVec G (seqEmbed G 2).basisIdx (seqEmbed G 2).coords 2 j = 0 := by
    intro j hj
    have h1 : ¬ j < 2 := by omega
    have h2 : j ≠ 2 := by omega
    simp [seqEmbedVec, hlen2, h1, h2]
  have hst3 : seqEmbed G 3 = seqEmbedStep G (seqEmbed G 2) 2 := rfl
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [hst3, seqEmbedStep]; dsimp only; simp only [↓reduceIte, hw0]
  · rw [hst3, seqEmbedStep]; dsimp only; simp only [↓reduceIte, hw1]; rfl
  · rw [hst3, seqEmbedStep]; dsimp only; simp only [↓reduceIte, hw2]; rfl
  · intro j hj; rw [hst3, seqEmbedStep]; dsimp only; simp only [↓reduceIte, hw_gt j hj]

end Papers.arxiv_2107_07378
