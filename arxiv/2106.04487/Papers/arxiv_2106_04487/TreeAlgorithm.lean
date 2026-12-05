module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: John Paul Ryan, Sebastian Ament, Carla P.
   Gomes, Anil Damle, "The Fast Kernel Transform", arXiv:2106.04487 (v1),
   https://arxiv.org/abs/2106.04487. Original paper copyright (c) 2021 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2106_04487.TreeDecomposition

/-!
# Algorithm 1 Low-Rank Factorization and End-to-End Error Bound

Formalizes the low-rank `s2m`/`m2t` factorization Eq. (3) (`\label{eq:lowrank}`), the concrete
FKT mode index set `FktModeIdx` (`\binom{d+p}{p}` for `d ≥ 3`), the separable source/target
multipole basis functions and matrices (`fktSourceBasis`, `fktTargetBasis`, `fktS2M`, `fktM2T`),
Algorithm 1 (`\label{alg:fact}`, `fktTreeMVM`), and the end-to-end Algorithm 1 approximation error
bound (`fktTreeMVM_error_le`, `fktTreeMVM_error_le_of_truncation_error`) instantiating Lemma 4.1
(`\label{lem:error}`) of Ryan, Ament, Gomes, and Damle, *The Fast Kernel Transform*
(`arXiv:2106.04487v1`), proved under standard Lean axioms.

## Main declarations

* `Papers.«arxiv-2106.04487».s2mMatrix`, `Papers.«arxiv-2106.04487».m2tMatrix`,
  `Papers.«arxiv-2106.04487».m2t_mulVec_s2m_mulVec_eq_lowRank_sum`: generic low-rank `s2m`/`m2t`
  factorization Eq. (3).
* `Papers.«arxiv-2106.04487».FktModeIdx`, `Papers.«arxiv-2106.04487».card_fktModeIdx_eq_choose`:
  FKT mode index set and its exact cardinality `\binom{d + p}{p}` for `d ≥ 3`.
* `Papers.«arxiv-2106.04487».fktTruncatedKernel_eq_sum_modes`,
  `Papers.«arxiv-2106.04487».fktM2T_mulVec_fktS2M_eq_trunc_sum`: separable mode factorization of
  the truncated FKT kernel and `fktM2T *ᵥ (fktS2M *ᵥ y_B)` block equivalence.
* `Papers.«arxiv-2106.04487».fktTreeMVM`, `Papers.«arxiv-2106.04487».fktTreeMVM_error_le`,
  `Papers.«arxiv-2106.04487».fktTreeMVM_error_le_of_truncation_error`: Algorithm 1 output and
  end-to-end entrywise error bound instantiating Lemma 4.1.
-/

public section

open Finset
open scoped Matrix

namespace Papers.arxiv_2106_04487

section LowRankAlgorithmAndErrorBound

/-- Generic source-to-multipole matrix `s2m` of shape `ι × B` (Section 3.3, `\label{eq:lowrank}`
& Algorithm 1). -/
def s2mMatrix {d N : ℕ} {ι : Type*} (V : ι → EuclideanSpace ℝ (Fin d) → ℝ)
    (c : EuclideanSpace ℝ (Fin d)) (pts : Fin N → EuclideanSpace ℝ (Fin d))
    (B : Finset (Fin N)) : Matrix ι B ℝ :=
  Matrix.of fun k j ↦ V k (pts j.1 - c)

@[simp]
theorem s2mMatrix_apply {d N : ℕ} {ι : Type*} (V : ι → EuclideanSpace ℝ (Fin d) → ℝ)
    (c : EuclideanSpace ℝ (Fin d)) (pts : Fin N → EuclideanSpace ℝ (Fin d))
    (B : Finset (Fin N)) (k : ι) (j : B) :
    s2mMatrix V c pts B k j = V k (pts j.1 - c) := by
  simp [s2mMatrix]

/-- Generic multipole-to-target matrix `m2t` of shape `F × ι` (Section 3.3, `\label{eq:lowrank}`
& Algorithm 1). -/
def m2tMatrix {d N : ℕ} {ι : Type*} (U : ι → EuclideanSpace ℝ (Fin d) → ℝ)
    (c : EuclideanSpace ℝ (Fin d)) (pts : Fin N → EuclideanSpace ℝ (Fin d))
    (F : Finset (Fin N)) : Matrix F ι ℝ :=
  Matrix.of fun i k ↦ U k (pts i.1 - c)

@[simp]
theorem m2tMatrix_apply {d N : ℕ} {ι : Type*} (U : ι → EuclideanSpace ℝ (Fin d) → ℝ)
    (c : EuclideanSpace ℝ (Fin d)) (pts : Fin N → EuclideanSpace ℝ (Fin d))
    (F : Finset (Fin N)) (i : F) (k : ι) :
    m2tMatrix U c pts F i k = U k (pts i.1 - c) := by
  simp [m2tMatrix]

/-- Dense low-rank approximation block `\overline{K}_{F, B}` with entries
`\sum_k U_k(r_i - c) V_k(r_j - c)`. -/
def lowRankBlockMatrix {d N : ℕ} {ι : Type*} [Fintype ι]
    (U V : ι → EuclideanSpace ℝ (Fin d) → ℝ) (c : EuclideanSpace ℝ (Fin d))
    (pts : Fin N → EuclideanSpace ℝ (Fin d)) (F B : Finset (Fin N)) : Matrix F B ℝ :=
  Matrix.of fun i j ↦ ∑ k : ι, U k (pts i.1 - c) * V k (pts j.1 - c)

@[simp]
theorem lowRankBlockMatrix_apply {d N : ℕ} {ι : Type*} [Fintype ι]
    (U V : ι → EuclideanSpace ℝ (Fin d) → ℝ) (c : EuclideanSpace ℝ (Fin d))
    (pts : Fin N → EuclideanSpace ℝ (Fin d)) (F B : Finset (Fin N)) (i : F) (j : B) :
    lowRankBlockMatrix U V c pts F B i j =
      ∑ k : ι, U k (pts i.1 - c) * V k (pts j.1 - c) := by
  simp [lowRankBlockMatrix]

/-- Matrix factorization `m2t * s2m = \overline{K}_{F, B}` (Section 3.2–3.3, line 224 & Eq. (3)). -/
theorem m2tMatrix_mul_s2mMatrix {d N : ℕ} {ι : Type*} [Fintype ι]
    (U V : ι → EuclideanSpace ℝ (Fin d) → ℝ) (c : EuclideanSpace ℝ (Fin d))
    (pts : Fin N → EuclideanSpace ℝ (Fin d)) (F B : Finset (Fin N)) :
    m2tMatrix U c pts F * s2mMatrix V c pts B = lowRankBlockMatrix U V c pts F B := by
  ext i j
  simp [Matrix.mul_apply]

/-- **Algorithm 1 `s2m`/`m2t` matrix-vector equivalence (Section 3.3, Eq. (3) `\label{eq:lowrank}`,
lines 278–286)**: computing `m2t *ᵥ (s2m *ᵥ y_B)` reproduces the dense low-rank block sum
`\sum_{j ∈ B} (\sum_k U_k(r_i - c) V_k(r_j - c)) y_j`. -/
theorem m2t_mulVec_s2m_mulVec_eq_lowRank_sum {d N : ℕ} {ι : Type*} [Fintype ι]
    (U V : ι → EuclideanSpace ℝ (Fin d) → ℝ) (c : EuclideanSpace ℝ (Fin d))
    (pts : Fin N → EuclideanSpace ℝ (Fin d)) (F B : Finset (Fin N))
    (y : Fin N → ℝ) (i : F) :
    ((m2tMatrix U c pts F).mulVec ((s2mMatrix V c pts B).mulVec fun j : B ↦ y j.1)) i =
      ∑ j ∈ B, (∑ k : ι, U k (pts i.1 - c) * V k (pts j - c)) * y j := by
  rw [Matrix.mulVec_mulVec, m2tMatrix_mul_s2mMatrix]
  simpa [Matrix.mulVec, dotProduct] using
    Finset.sum_attach B (fun j ↦ (∑ k : ι, U k (pts i.1 - c) * V k (pts j - c)) * y j)

/-- Mode index type for the `p`-term FKT multipole expansion in `ℝ^d`:
triples `(k, h, s)` with `0 ≤ k ≤ p`, harmonic index `h : Fin (harmonicDim d k)`, and radial
even-step index `s < ⌊(p - k)/2⌋ + 1` corresponding to `j = k + 2 s`. -/
abbrev FktModeIdx (d p : ℕ) :=
  Σ k : Fin (p + 1), Fin (harmonicDim d k.1) × Fin ((p - k.1) / 2 + 1)

/-- The number of FKT modes equals `fktTermCount d p` (Eq. (19) `\label{eq:num_multipoles}`). -/
theorem card_fktModeIdx_eq_fktTermCount (d p : ℕ) :
    Fintype.card (FktModeIdx d p) = fktTermCount d p := by
  rw [fktTermCount_def, Fintype.card_sigma, Fin.sum_univ_eq_sum_range
    (fun k ↦ Fintype.card (Fin (harmonicDim d k) × Fin ((p - k) / 2 + 1)))]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  simp

/-- For `d ≥ 3`, the FKT low-rank dimension is exactly `\binom{d + p}{p}`
(Section 4.2, line 421). -/
theorem card_fktModeIdx_eq_choose {d : ℕ} (hd : 3 ≤ d) (p : ℕ) :
    Fintype.card (FktModeIdx d p) = (d + p).choose p := by
  rw [card_fktModeIdx_eq_fktTermCount, fktTermCount_eq_choose hd p]

/-- Target-side radial factor in `radialHarmonicTerm K d k j r' r = r' ^ j * fktRadialTarget`. -/
noncomputable def fktRadialTarget (K : ℝ → ℝ) (d k j : ℕ) (r : ℝ) : ℝ :=
  if j = 0 then (if k = 0 then K r else 0)
  else ∑ m ∈ Finset.Icc 1 j, iteratedDeriv m K r * r ^ ((m : ℤ) - (j : ℤ)) * tCoeff d k j m

/-- Unfolding equation for `fktRadialTarget`. -/
theorem fktRadialTarget_def (K : ℝ → ℝ) (d k j : ℕ) (r : ℝ) :
    fktRadialTarget K d k j r =
      if j = 0 then (if k = 0 then K r else 0)
      else ∑ m ∈ Finset.Icc 1 j,
        iteratedDeriv m K r * r ^ ((m : ℤ) - (j : ℤ)) * tCoeff d k j m := by rfl

/-- Separable rank-1 factorization of each radial term `\mathcal{K}^{(k)}_j(r', r)`. -/
theorem radialHarmonicTerm_eq_pow_mul_target (K : ℝ → ℝ) (d k j : ℕ) (r' r : ℝ) :
    radialHarmonicTerm K d k j r' r = r' ^ j * fktRadialTarget K d k j r := by
  rw [radialHarmonicTerm_def, fktRadialTarget_def]
  by_cases hj : j = 0
  · subst hj; simp
  · simp [hj]

private lemma radialHarmonicTerm_of_odd_diff {K : ℝ → ℝ} {d k j : ℕ}
    (hodd : (j - k) % 2 ≠ 0) (r' r : ℝ) :
    radialHarmonicTerm K d k j r' r = 0 := by
  rw [radialHarmonicTerm_def]
  by_cases hj : j = 0
  · subst hj; simp at hodd
  · simp only [hj, ↓reduceIte]
    have hsum : ∑ m ∈ Finset.Icc 1 j,
        iteratedDeriv m K r * r ^ ((m : ℤ) - (j : ℤ)) * tCoeff d k j m = 0 := by
      refine Finset.sum_eq_zero fun m _ ↦ ?_
      rw [tCoeff_def, tBarCoeff_of_odd_diff hodd, mul_zero, mul_zero]
    rw [hsum, mul_zero]

/-- Even-step reindexing of `radialHarmonicPartial K d p k r' r` over `Fin ((p - k) / 2 + 1)`. -/
theorem radialHarmonicPartial_eq_sum_even (K : ℝ → ℝ) (d p k : ℕ) (hk : k ≤ p) (r' r : ℝ) :
    radialHarmonicPartial K d p k r' r =
      ∑ s : Fin ((p - k) / 2 + 1),
        r' ^ (k + 2 * s.1) * fktRadialTarget K d k (k + 2 * s.1) r := by
  rw [radialHarmonicPartial_def]
  have hsub : (Finset.Icc k p).filter (fun j ↦ (j - k) % 2 = 0) =
      (Finset.range ((p - k) / 2 + 1)).image (fun s ↦ k + 2 * s) := by
    ext j
    simp only [Finset.mem_filter, Finset.mem_Icc, Finset.mem_image, Finset.mem_range]
    constructor
    · rintro ⟨⟨hkj, hjp⟩, hev⟩
      exact ⟨(j - k) / 2, by omega, by omega⟩
    · rintro ⟨s, hs, rfl⟩
      exact ⟨⟨by omega, by omega⟩, by omega⟩
  have hdrop : ∑ j ∈ Finset.Icc k p, radialHarmonicTerm K d k j r' r =
      ∑ j ∈ (Finset.Icc k p).filter (fun j ↦ (j - k) % 2 = 0),
        radialHarmonicTerm K d k j r' r := by
    symm
    refine Finset.sum_subset (Finset.filter_subset _ _) fun j hj hnot ↦ ?_
    simp only [Finset.mem_filter, hj, true_and] at hnot
    exact radialHarmonicTerm_of_odd_diff hnot r' r
  rw [hdrop, hsub, Finset.sum_image (fun a _ b _ h ↦ by omega), ← Fin.sum_univ_eq_sum_range]
  refine Finset.sum_congr rfl fun s _ ↦ ?_
  exact radialHarmonicTerm_eq_pow_mul_target K d k (k + 2 * s.1) r' r

/-- FKT source basis `V_{k, h, s}(u) = Y_k^h(u) * ‖u‖^{k + 2s}` forming the `s2m` matrix
(Section 3.4, Eq. (9) `\label{eq:finaltrunc}`). -/
noncomputable def fktSourceBasis {d : ℕ} (hd : 1 ≤ d) (p : ℕ) (mode : FktModeIdx d p)
    (u : EuclideanSpace ℝ (Fin d)) : ℝ :=
  sphericalHarmonicAt hd mode.1.1 mode.2.1 u * ‖u‖ ^ (mode.1.1 + 2 * mode.2.2.1)

/-- FKT target basis `U_{k, h, s}(v) = Y_k^h(v) * fktRadialTarget K d k (k + 2s) ‖v‖` forming
the `m2t` matrix (Section 3.4, Eq. (9) `\label{eq:finaltrunc}`). -/
noncomputable def fktTargetBasis (K : ℝ → ℝ) {d : ℕ} (hd : 1 ≤ d) (p : ℕ) (mode : FktModeIdx d p)
    (v : EuclideanSpace ℝ (Fin d)) : ℝ :=
  sphericalHarmonicAt hd mode.1.1 mode.2.1 v *
    fktRadialTarget K d mode.1.1 (mode.1.1 + 2 * mode.2.2.1) ‖v‖

/-- Exact separable mode decomposition of `fktTruncatedKernel` (Section 3.4, lines 351–353 &
Section 4.2, lines 392–397). -/
theorem fktTruncatedKernel_eq_sum_modes (K : ℝ → ℝ) {d : ℕ} (hd : 1 ≤ d) (p : ℕ)
    (u v : EuclideanSpace ℝ (Fin d)) :
    fktTruncatedKernel K hd p u v =
      ∑ mode : FktModeIdx d p,
        fktTargetBasis K hd p mode v * fktSourceBasis hd p mode u := by
  rw [fktTruncatedKernel_def, Fintype.sum_sigma]
  simp only [fktTargetBasis, fktSourceBasis]
  rw [Fin.sum_univ_eq_sum_range
    (fun k ↦ ∑ x : Fin (harmonicDim d k) × Fin ((p - k) / 2 + 1),
      (sphericalHarmonicAt hd k x.1 v * fktRadialTarget K d k (k + 2 * x.2.1) ‖v‖) *
        (sphericalHarmonicAt hd k x.1 u * ‖u‖ ^ (k + 2 * x.2.1)))]
  refine Finset.sum_congr rfl fun k hk ↦ ?_
  have hk_le : k ≤ p := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
  rw [radialHarmonicPartial_eq_sum_even K d p k hk_le ‖u‖ ‖v‖, Fintype.sum_prod_type,
    Finset.sum_mul]
  refine Finset.sum_congr rfl fun h _ ↦ ?_
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun s _ ↦ ?_
  ring

/-- Concrete FKT `s2m` matrix for node source set `B` and center `c` (Algorithm 1, line 247). -/
noncomputable def fktS2M {d N : ℕ} (hd : 1 ≤ d) (p : ℕ) (c : EuclideanSpace ℝ (Fin d))
    (pts : Fin N → EuclideanSpace ℝ (Fin d)) (B : Finset (Fin N)) :
    Matrix (FktModeIdx d p) B ℝ :=
  s2mMatrix (fktSourceBasis hd p) c pts B

/-- Concrete FKT `m2t` matrix for far-field set `F` and center `c` (Algorithm 1, line 248). -/
noncomputable def fktM2T (K : ℝ → ℝ) {d N : ℕ} (hd : 1 ≤ d) (p : ℕ)
    (c : EuclideanSpace ℝ (Fin d)) (pts : Fin N → EuclideanSpace ℝ (Fin d))
    (F : Finset (Fin N)) : Matrix F (FktModeIdx d p) ℝ :=
  m2tMatrix (fktTargetBasis K hd p) c pts F

/-- **Algorithm 1 FKT `s2m`/`m2t` block equivalence**: multiplying `fktM2T` by `fktS2M *ᵥ y_B`
computes the exact truncated FKT kernel sum `\sum_{j ∈ B} K_p(r_j - c, r_i - c) y_j`. -/
theorem fktM2T_mulVec_fktS2M_eq_trunc_sum (K : ℝ → ℝ) {d N : ℕ} (hd : 1 ≤ d) (p : ℕ)
    (c : EuclideanSpace ℝ (Fin d)) (pts : Fin N → EuclideanSpace ℝ (Fin d))
    (F B : Finset (Fin N)) (y : Fin N → ℝ) (i : F) :
    ((fktM2T K hd p c pts F).mulVec ((fktS2M hd p c pts B).mulVec fun j : B ↦ y j.1)) i =
      ∑ j ∈ B, fktTruncatedKernel K hd p (pts j - c) (pts i.1 - c) * y j := by
  rw [fktM2T, fktS2M, m2t_mulVec_s2m_mulVec_eq_lowRank_sum]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [fktTruncatedKernel_eq_sum_modes]

/-- Full Algorithm 1 (`\label{alg:fact}`) Fast Kernel Transform output `z̃`: exact dense leaf
near-field interactions plus centered rank-`fktTermCount d p` truncated multipole far-field
interactions. -/
noncomputable def fktTreeMVM (K : ℝ → ℝ) {d N : ℕ} (hd : 1 ≤ d) (p : ℕ)
    (t : SpatialTree d N) (pts : Fin N → EuclideanSpace ℝ (Fin d)) (y : Fin N → ℝ) :
    Fin N → ℝ :=
  fun i ↦ nearMVM K t pts y i +
    farMVM (fun c a b ↦ fktTruncatedKernel K hd p (pts b - c) (pts a - c)) t y i

/-- Unfolding equation for `fktTreeMVM`. -/
theorem fktTreeMVM_def (K : ℝ → ℝ) {d N : ℕ} (hd : 1 ≤ d) (p : ℕ)
    (t : SpatialTree d N) (pts : Fin N → EuclideanSpace ℝ (Fin d)) (y : Fin N → ℝ) (i : Fin N) :
    fktTreeMVM K hd p t pts y i =
      nearMVM K t pts y i +
        farMVM (fun c a b ↦ fktTruncatedKernel K hd p (pts b - c) (pts a - c)) t y i := by
  rfl

private lemma abs_sum_mul_sub_le {ι : Type*} (s : Finset ι) (a b y : ι → ℝ) {ε : ℝ}
    (h : ∀ j ∈ s, |a j - b j| ≤ ε) :
    |(∑ j ∈ s, a j * y j) - ∑ j ∈ s, b j * y j| ≤ ε * ∑ j ∈ s, |y j| := by
  calc
    |(∑ j ∈ s, a j * y j) - ∑ j ∈ s, b j * y j|
      = |∑ j ∈ s, (a j - b j) * y j| := by
          rw [← Finset.sum_sub_distrib]
          congr 1; refine Finset.sum_congr rfl fun j _ ↦ by ring
    _ ≤ ∑ j ∈ s, |(a j - b j) * y j| := Finset.abs_sum_le_sum_abs _ _
    _ = ∑ j ∈ s, |a j - b j| * |y j| := Finset.sum_congr rfl fun j _ ↦ abs_mul _ _
    _ ≤ ∑ j ∈ s, ε * |y j| :=
          Finset.sum_le_sum fun j hj ↦ mul_le_mul_of_nonneg_right (h j hj) (abs_nonneg _)
    _ = ε * ∑ j ∈ s, |y j| := by rw [← Finset.mul_sum]

private lemma farMVM_sub_abs_le_aux (K : ℝ → ℝ) {d N : ℕ}
    (Kbar : EuclideanSpace ℝ (Fin d) → Fin N → Fin N → ℝ)
    (t : SpatialTree d N) (ancFar : Finset (Fin N)) (h : SpatialTree.ValidPartitionAux t ancFar)
    (pts : Fin N → EuclideanSpace ℝ (Fin d)) (y : Fin N → ℝ) {ε : ℝ} (hε : 0 ≤ ε)
    (hloc : ∀ b ∈ t.nodes, ∀ i ∈ b.far, ∀ j ∈ b.indices,
      |K ‖pts i - pts j‖ - Kbar b.center i j| ≤ ε)
    (i : Fin N) :
    |farMVM (fun _ a b ↦ K ‖pts a - pts b‖) t y i - farMVM Kbar t y i| ≤
      if i ∈ ancFar then 0 else ε * ∑ j ∈ t.indices, |y j| := by
  induction t generalizing ancFar with
  | leaf idx lo hi f nr =>
    rcases (SpatialTree.validPartitionAux_leaf_iff idx lo hi f nr ancFar).mp h with
      ⟨hf_disj, _, _⟩
    simp only [farMVM_leaf, farBlock_apply, SpatialTree.indices_leaf]
    have hnode : (⟨idx, boxCenter lo hi, f⟩ : TreeNode d N) ∈
        (SpatialTree.leaf idx lo hi f nr).nodes := by simp
    by_cases ha : i ∈ ancFar
    · have hnf : i ∉ f := Finset.disjoint_right.mp hf_disj ha
      simp [ha, hnf]
    · simp only [ha, ↓reduceIte]
      by_cases hf : i ∈ f
      · simp only [hf, ↓reduceIte]
        exact abs_sum_mul_sub_le idx (fun j ↦ K ‖pts i - pts j‖)
          (fun j ↦ Kbar (boxCenter lo hi) i j) y
          (fun j hj ↦ hloc ⟨idx, boxCenter lo hi, f⟩ hnode i hf j hj)
      · simp only [hf, ↓reduceIte, sub_self, abs_zero]
        exact mul_nonneg hε (Finset.sum_nonneg fun _ _ ↦ abs_nonneg _)
  | branch idx lo hi f l r ihl ihr =>
    rcases (SpatialTree.validPartitionAux_branch_iff idx lo hi f l r ancFar).mp h with
      ⟨hf_disj, hlr_disj, hlr_union, hl, hr⟩
    have hnode : (⟨idx, boxCenter lo hi, f⟩ : TreeNode d N) ∈
        (SpatialTree.branch idx lo hi f l r).nodes := by simp
    have hbl := ihl (f ∪ ancFar) hl (fun b hb ↦ hloc b (by simp [hb]))
    have hbr := ihr (f ∪ ancFar) hr (fun b hb ↦ hloc b (by simp [hb]))
    simp only [farMVM_branch, farBlock_apply, SpatialTree.indices_branch]
    set a := (if i ∈ f then ∑ j ∈ idx, K ‖pts i - pts j‖ * y j else 0) -
        (if i ∈ f then ∑ j ∈ idx, Kbar (boxCenter lo hi) i j * y j else 0)
    set b := farMVM (fun _ a b ↦ K ‖pts a - pts b‖) l y i - farMVM Kbar l y i
    set c := farMVM (fun _ a b ↦ K ‖pts a - pts b‖) r y i - farMVM Kbar r y i
    have htri : |((if i ∈ f then ∑ j ∈ idx, K ‖pts i - pts j‖ * y j else 0) +
          farMVM (fun _ a b ↦ K ‖pts a - pts b‖) l y i +
          farMVM (fun _ a b ↦ K ‖pts a - pts b‖) r y i) -
        ((if i ∈ f then ∑ j ∈ idx, Kbar (boxCenter lo hi) i j * y j else 0) +
          farMVM Kbar l y i + farMVM Kbar r y i)| ≤ |a| + |b| + |c| := by
      have hrew : ((if i ∈ f then ∑ j ∈ idx, K ‖pts i - pts j‖ * y j else 0) +
            farMVM (fun _ a b ↦ K ‖pts a - pts b‖) l y i +
            farMVM (fun _ a b ↦ K ‖pts a - pts b‖) r y i) -
          ((if i ∈ f then ∑ j ∈ idx, Kbar (boxCenter lo hi) i j * y j else 0) +
            farMVM Kbar l y i + farMVM Kbar r y i) = (a + b) + c := by
        dsimp only [a, b, c]; ring
      rw [hrew]
      linarith [abs_add_le (a + b) c, abs_add_le a b]
    by_cases ha : i ∈ ancFar
    · have hnf : i ∉ f := Finset.disjoint_right.mp hf_disj ha
      have ha0 : |a| = 0 := by dsimp only [a]; simp [hnf]
      simp only [Finset.mem_union_right _ ha, ↓reduceIte] at hbl hbr
      simp only [ha, ↓reduceIte]
      linarith
    · simp only [ha, ↓reduceIte]
      by_cases hf : i ∈ f
      · simp only [Finset.mem_union_left _ hf, ↓reduceIte] at hbl hbr
        have ha_le : |a| ≤ ε * ∑ j ∈ idx, |y j| := by
          dsimp only [a]; simp only [hf, ↓reduceIte]
          exact abs_sum_mul_sub_le idx (fun j ↦ K ‖pts i - pts j‖)
            (fun j ↦ Kbar (boxCenter lo hi) i j) y
            (fun j hj ↦ hloc ⟨idx, boxCenter lo hi, f⟩ hnode i hf j hj)
        linarith
      · have hnot : i ∉ f ∪ ancFar := by simp [hf, ha]
        have ha0 : |a| = 0 := by dsimp only [a]; simp [hf]
        simp only [hnot, ↓reduceIte] at hbl hbr
        have hsum_idx : ∑ j ∈ idx, |y j| = (∑ j ∈ l.indices, |y j|) + ∑ j ∈ r.indices, |y j| := by
          rw [← hlr_union, Finset.sum_union hlr_disj]
        rw [hsum_idx, mul_add]
        linarith

/-- **End-to-End Algorithm 1 Error Bound**: for any valid FKT spatial tree partition, if every
node-far pair `(b, i ∈ F_b, j ∈ B_b)` satisfies the local truncation error bound `≤ ε`, then the
global matrix-vector product error is bounded entrywise by `ε * ‖y‖_1`. -/
theorem fktTreeMVM_error_le (K : ℝ → ℝ) {d N : ℕ} (hd : 1 ≤ d) (p : ℕ)
    {t : SpatialTree d N} (ht : t.ValidPartition)
    (pts : Fin N → EuclideanSpace ℝ (Fin d)) (y : Fin N → ℝ) {ε : ℝ} (hε : 0 ≤ ε)
    (hloc : ∀ b ∈ t.nodes, ∀ i ∈ b.far, ∀ j ∈ b.indices,
      |K ‖pts i - pts j‖ - fktTruncatedKernel K hd p (pts j - b.center) (pts i - b.center)| ≤ ε)
    (i : Fin N) :
    |exactKernelMVM K pts y i - fktTreeMVM K hd p t pts y i| ≤ ε * ∑ j : Fin N, |y j| := by
  rw [exactKernelMVM_eq_nearMVM_add_farMVM K ht pts y i, fktTreeMVM_def]
  have hcancel :
      (nearMVM K t pts y i + farMVM (fun _ a b ↦ K ‖pts a - pts b‖) t y i) -
        (nearMVM K t pts y i +
          farMVM (fun c a b ↦ fktTruncatedKernel K hd p (pts b - c) (pts a - c)) t y i) =
      farMVM (fun _ a b ↦ K ‖pts a - pts b‖) t y i -
        farMVM (fun c a b ↦ fktTruncatedKernel K hd p (pts b - c) (pts a - c)) t y i := by
    ring
  rw [hcancel]
  have h := farMVM_sub_abs_le_aux K
    (fun c a b ↦ fktTruncatedKernel K hd p (pts b - c) (pts a - c))
    t ∅ ht.aux pts y hε hloc i
  rw [ht.indices_eq] at h
  simpa using h

/-- **End-to-End Algorithm 1 Error Bound instantiating Lemma 4.1 (`truncation_error_le`)**:
when `d ≥ 3`, `K ∈ C^∞({y | y ≠ 0})`, and every node-far pair `(b, i ∈ F_b, j ∈ B_b)` satisfies
the centered multipole convergence hypotheses around `b.center` with Lemma 4.1 tail series at
most `ε`, Algorithm 1 achieves entrywise error at most `ε * ∑ j, |y j|`. -/
theorem fktTreeMVM_error_le_of_truncation_error {K : ℝ → ℝ} {d N : ℕ} (hd : 3 ≤ d) (p : ℕ)
    {t : SpatialTree d N} (ht : t.ValidPartition)
    (pts : Fin N → EuclideanSpace ℝ (Fin d)) (y : Fin N → ℝ)
    (hK : ContDiffOn ℝ ⊤ K {x | x ≠ 0}) {ε : ℝ} (hε : 0 ≤ ε)
    (hne : ∀ b ∈ t.nodes, ∀ i ∈ b.far, pts i ≠ b.center)
    (hMaj : ∀ b ∈ t.nodes, ∀ i ∈ b.far, ∀ j ∈ b.indices,
      Summable (fun n : ℕ ↦
        |iteratedDeriv n (fun δ : ℝ ↦ K (‖pts i - b.center‖ * Real.sqrt (1 + δ))) 0 /
            (n.factorial : ℝ)| *
          ((‖pts j - b.center‖ / ‖pts i - b.center‖) *
            (‖pts j - b.center‖ / ‖pts i - b.center‖ + 2)) ^ n))
    (hTaylor : ∀ b ∈ t.nodes, ∀ i ∈ b.far, ∀ j ∈ b.indices,
      let u := pts j - b.center
      let v := pts i - b.center
      let cosGamma : ℝ := if ‖u‖ = 0 then 0 else @inner ℝ _ _ u v / (‖u‖ * ‖v‖)
      HasSum (fun n : ℕ ↦
        (epsOfAngle ‖u‖ ‖v‖ cosGamma) ^ n / (n.factorial : ℝ) *
          iteratedDeriv n (fun δ : ℝ ↦ K (‖v‖ * Real.sqrt (1 + δ))) 0)
        (K ‖u - v‖))
    (htail : ∀ b ∈ t.nodes, ∀ i ∈ b.far, ∀ j ∈ b.indices,
      ∑' k : ℕ, ((k + d - 3).choose k : ℝ) *
        |∑' m : ℕ, radialGegenbauerTerm K d k (max (p + 1) k + m)
          ‖pts j - b.center‖ ‖pts i - b.center‖| ≤ ε)
    (i : Fin N) :
    |exactKernelMVM K pts y i - fktTreeMVM K (by omega) p t pts y i| ≤
      ε * ∑ j : Fin N, |y j| := by
  refine fktTreeMVM_error_le K (by omega) p ht pts y hε (fun b hb a ha j hj ↦ ?_) i
  have hv : pts a - b.center ≠ 0 := sub_ne_zero.mpr (hne b hb a ha)
  have hlem := (truncation_error_le hd p (pts j - b.center) (pts a - b.center) hv hK
    (hMaj b hb a ha j hj) (hTaylor b hb a ha j hj)).2
  have hsub : (pts j - b.center) - (pts a - b.center) = pts j - pts a := by abel
  rw [hsub, norm_sub_rev] at hlem
  exact le_trans hlem (htail b hb a ha j hj)

end LowRankAlgorithmAndErrorBound

end Papers.arxiv_2106_04487
