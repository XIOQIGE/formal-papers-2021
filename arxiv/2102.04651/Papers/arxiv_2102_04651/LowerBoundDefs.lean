module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Vojtech Rödl, Marcelo Sales, "A blurred
   view of Van der Waerden type theorems", arXiv:2102.04651, https://arxiv.org/abs/2102.04651,
   DOI: https://doi.org/10.1017/s0963548321000535. Original paper copyright (c) 2021 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2102_04651.AlternateLabeling

/-!
# Hierarchical Block Partition and Inductive Coloring for Van der Waerden Lower Bounds

This module defines the four-level consecutive interval partition
($Y_i$, $Y_{i, j}$, $Z_u^{i, j}$, $Z_{u, v}^{i, j}$) of $[N_1]$ and the inductive $r$-coloring
$\varphi$ constructed from an $(r - 1)$-coloring $\varphi_0$ in Section 2.2 of Rödl and Sales,
*A blurred view of Van der Waerden type theorems* (`arXiv:2102.04651`, `arXiv:2102.04651v2`),
under standard Lean axioms. It proves exact partition, disjointness, cardinality, shift-pullback,
and alternate-labeling bridge lemmas used in the lower-bound proof.

## Main declarations

* `Papers.«arxiv-2102.04651».lcmThreshold`,
  `Papers.«arxiv-2102.04651».lcmThreshold_ge_four`,
  `Papers.«arxiv-2102.04651».exp_le_lcm_of_lcmThreshold_le`: explicit threshold $S_0 \ge 4$ above
  which $\mathrm{lcm}(s/2 + 1, \dots, s) \ge \exp(0.9 s)$.
* `Papers.«arxiv-2102.04651».baseSize`, `Papers.«arxiv-2102.04651».blockLen`,
  `Papers.«arxiv-2102.04651».sumBlockLen`, `Papers.«arxiv-2102.04651».totalGridSize`: integer
  scale parameters $N_0$, $D_j$, $\sum_{u=1}^j D_u$, and $N_1 = r w t \sum_{j=1}^{s/2} D_j$.
* `Papers.«arxiv-2102.04651».alphaOffset`, `Papers.«arxiv-2102.04651».betaOffset`,
  `Papers.«arxiv-2102.04651».gammaOffset`, `Papers.«arxiv-2102.04651».sigmaOffset`,
  `Papers.«arxiv-2102.04651».intervalY`, `Papers.«arxiv-2102.04651».intervalYij`,
  `Papers.«arxiv-2102.04651».intervalZ`, `Papers.«arxiv-2102.04651».intervalZuv`: consecutive
  interval hierarchy on $[N_1]$.
* `Papers.«arxiv-2102.04651».inductiveColoring`: the $r$-coloring $\varphi$ mapping each block
  $Z_{u, v}^{i, j}$ via `omitColor` composed with $\varphi_0$ (omitting color $v$).

## Source correspondence

Corresponds to `FuzzyAP_k.tex` (`arXiv:2102.04651v2`), Section 2.2
(`\label{pf:waerden}`, lines 478–530).

## Formalization notes

None.
-/

public section

namespace Papers.arxiv_2102_04651

section LcmThreshold

/-- Canonical threshold `S₀ ≥ 4` such that for all `s_half ≥ S₀`,
`exp(0.9 * (2 * s_half)) ≤ lcm(s_half + 1, ..., 2 * s_half)`. -/
noncomputable def lcmThreshold : ℕ :=
  exists_exp_le_lcm_upper_half.choose

/-- Lower bound `4 ≤ lcmThreshold`. -/
theorem lcmThreshold_ge_four : 4 ≤ lcmThreshold := by
  exact exists_exp_le_lcm_upper_half.choose_spec.1

/-- Exponential lower bound on the upper-half least common multiple above `lcmThreshold`. -/
theorem exp_le_lcm_of_lcmThreshold_le {s_half : ℕ} (hs : lcmThreshold ≤ s_half) :
    Real.exp ((9 / 10 : ℝ) * ((2 * s_half : ℕ) : ℝ)) ≤
      (((Finset.Icc (s_half + 1) (2 * s_half)).lcm id : ℕ) : ℝ) := by
  exact exists_exp_le_lcm_upper_half.choose_spec.2 s_half hs

end LcmThreshold

section BlockHierarchy

/-- Base grid length `N₀ = (2 * s_half) * (r - 1)! * M₀`. -/
def baseSize (M₀ r s_half : ℕ) : ℕ :=
  (2 * s_half) * Nat.factorial (r - 1) * M₀

/-- Definitional equality for `baseSize`. -/
theorem baseSize_def (M₀ r s_half : ℕ) :
    baseSize M₀ r s_half = (2 * s_half) * Nat.factorial (r - 1) * M₀ := by rfl

/-- Step-`j` block length `D_j = (2 * s_half - j + 1) * (r - 1)! * M₀`. -/
def blockLen (M₀ r s_half j : ℕ) : ℕ :=
  (2 * s_half - j + 1) * Nat.factorial (r - 1) * M₀

/-- Definitional equality for `blockLen`. -/
theorem blockLen_def (M₀ r s_half j : ℕ) :
    blockLen M₀ r s_half j = (2 * s_half - j + 1) * Nat.factorial (r - 1) * M₀ := by rfl

/-- Positivity `1 ≤ blockLen M₀ r s_half j` for `1 ≤ M₀`. -/
theorem blockLen_pos {M₀ r s_half j : ℕ} (hM₀ : 1 ≤ M₀) :
    1 ≤ blockLen M₀ r s_half j := by
  rw [blockLen_def]
  have h1 : 1 ≤ 2 * s_half - j + 1 := by omega
  have h2 : 1 ≤ Nat.factorial (r - 1) := Nat.factorial_pos _
  exact Nat.mul_pos (Nat.mul_pos h1 h2) hM₀

/-- Upper bound `blockLen M₀ r s_half j ≤ baseSize M₀ r s_half` for `1 ≤ j` and `1 ≤ s_half`. -/
theorem blockLen_le_baseSize {M₀ r s_half j : ℕ} (hj : 1 ≤ j) (hs : 1 ≤ s_half) :
    blockLen M₀ r s_half j ≤ baseSize M₀ r s_half := by
  rw [blockLen_def, baseSize_def]
  have hsub : 2 * s_half - j + 1 ≤ 2 * s_half := by omega
  exact Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ hsub)

/-- Lower bound `s_half * (r - 1)! * M₀ < blockLen M₀ r s_half j` for `1 ≤ M₀` and
`j ≤ s_half`. -/
theorem half_baseSize_lt_blockLen {M₀ r s_half j : ℕ} (hM₀ : 1 ≤ M₀) (hj : j ≤ s_half) :
    s_half * Nat.factorial (r - 1) * M₀ < blockLen M₀ r s_half j := by
  rw [blockLen_def]
  have hlt : s_half < 2 * s_half - j + 1 := by omega
  have hpos : 0 < Nat.factorial (r - 1) * M₀ := Nat.mul_pos (Nat.factorial_pos _) hM₀
  calc
    s_half * Nat.factorial (r - 1) * M₀
      = s_half * (Nat.factorial (r - 1) * M₀) := by ring
    _ < (2 * s_half - j + 1) * (Nat.factorial (r - 1) * M₀) :=
        Nat.mul_lt_mul_of_pos_right hlt hpos
    _ = (2 * s_half - j + 1) * Nat.factorial (r - 1) * M₀ := by ring

/-- Prefix sum `∑_{u = 1}^j D_u` of block lengths. -/
def sumBlockLen (M₀ r s_half j : ℕ) : ℕ :=
  ∑ u ∈ Finset.Icc 1 j, blockLen M₀ r s_half u

/-- Definitional equality for `sumBlockLen`. -/
theorem sumBlockLen_def (M₀ r s_half j : ℕ) :
    sumBlockLen M₀ r s_half j = ∑ u ∈ Finset.Icc 1 j, blockLen M₀ r s_half u := by rfl

/-- At `j = 0`, `sumBlockLen` vanishes. -/
@[simp]
theorem sumBlockLen_zero (M₀ r s_half : ℕ) : sumBlockLen M₀ r s_half 0 = 0 := by
  simp [sumBlockLen]

/-- Step recurrence `sumBlockLen M₀ r s_half (j + 1) = sumBlockLen M₀ r s_half j + D_{j + 1}`. -/
theorem sumBlockLen_succ (M₀ r s_half j : ℕ) :
    sumBlockLen M₀ r s_half (j + 1) = sumBlockLen M₀ r s_half j + blockLen M₀ r s_half (j + 1) := by
  rw [sumBlockLen_def, sumBlockLen_def]
  have heq : Finset.Icc 1 (j + 1) = insert (j + 1) (Finset.Icc 1 j) := by
    ext u
    simp only [Finset.mem_Icc, Finset.mem_insert]
    omega
  rw [heq, Finset.sum_insert (by simp), add_comm]

private lemma two_mul_sum_Icc_sub (K m : ℕ) (hm : m ≤ K) :
    2 * (∑ j ∈ Finset.Icc 1 m, (K - j + 1)) = m * (2 * K - m + 1) := by
  induction m with
  | zero => simp
  | succ m ih =>
    have hm' : m ≤ K := by omega
    have h2K : m ≤ 2 * K := by omega
    have h2K' : m + 1 ≤ 2 * K := by omega
    have heq : Finset.Icc 1 (m + 1) = insert (m + 1) (Finset.Icc 1 m) := by
      ext u; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
    rw [heq, Finset.sum_insert (by simp), Nat.mul_add, ih hm']
    zify [hm, hm', h2K, h2K']
    ring

/-- Closed form `2 * ∑_{j = 1}^{s_half} D_j = s_half * (3 * s_half + 1) * (r - 1)! * M₀`. -/
theorem two_mul_sumBlockLen_full (M₀ r s_half : ℕ) :
    2 * sumBlockLen M₀ r s_half s_half =
      s_half * (3 * s_half + 1) * Nat.factorial (r - 1) * M₀ := by
  rw [sumBlockLen_def]
  have hfactor :
      ∑ u ∈ Finset.Icc 1 s_half, blockLen M₀ r s_half u =
        (∑ u ∈ Finset.Icc 1 s_half, (2 * s_half - u + 1)) * (Nat.factorial (r - 1) * M₀) := by
    rw [Finset.sum_mul]
    refine Finset.sum_congr rfl fun u _ ↦ ?_
    rw [blockLen_def, mul_assoc]
  rw [hfactor, ← mul_assoc, two_mul_sum_Icc_sub (2 * s_half) s_half (by omega)]
  have hsub : 2 * (2 * s_half) - s_half + 1 = 3 * s_half + 1 := by omega
  rw [hsub]
  ring

/-- Total target grid length `N₁ = r * w * t * ∑_{j = 1}^{s_half} D_j`. -/
def totalGridSize (M₀ r s_half w t : ℕ) : ℕ :=
  r * w * t * sumBlockLen M₀ r s_half s_half

/-- Definitional equality for `totalGridSize`. -/
theorem totalGridSize_def (M₀ r s_half w t : ℕ) :
    totalGridSize M₀ r s_half w t = r * w * t * sumBlockLen M₀ r s_half s_half := by rfl

/-- Level-1 offset `α_i = (i - 1) * r * t * ∑_{u = 1}^{s_half} D_u` (`1 ≤ i ≤ w`). -/
def alphaOffset (M₀ r s_half t i : ℕ) : ℕ :=
  (i - 1) * (r * t * sumBlockLen M₀ r s_half s_half)

/-- Level-2 offset `β_{i, j} = α_i + r * t * ∑_{u = 1}^{j - 1} D_u` (`1 ≤ j ≤ s_half`). -/
def betaOffset (M₀ r s_half t i j : ℕ) : ℕ :=
  alphaOffset M₀ r s_half t i + r * t * sumBlockLen M₀ r s_half (j - 1)

/-- Level-3 offset `γ_{i, j, u} = β_{i, j} + (u - 1) * r * D_j` (`1 ≤ u ≤ t`). -/
def gammaOffset (M₀ r s_half t i j u : ℕ) : ℕ :=
  betaOffset M₀ r s_half t i j + (u - 1) * (r * blockLen M₀ r s_half j)

/-- Level-4 offset `σ_{i, j, u, v} = γ_{i, j, u} + v * D_j` (`0 ≤ v < r`). -/
def sigmaOffset (M₀ r s_half t i j u v : ℕ) : ℕ :=
  gammaOffset M₀ r s_half t i j u + v * blockLen M₀ r s_half j

/-- Definitional equalities for the four offset functions. -/
theorem offsets_def (M₀ r s_half t i j u v : ℕ) :
    alphaOffset M₀ r s_half t i = (i - 1) * (r * t * sumBlockLen M₀ r s_half s_half) ∧
    betaOffset M₀ r s_half t i j =
      alphaOffset M₀ r s_half t i + r * t * sumBlockLen M₀ r s_half (j - 1) ∧
    gammaOffset M₀ r s_half t i j u =
      betaOffset M₀ r s_half t i j + (u - 1) * (r * blockLen M₀ r s_half j) ∧
    sigmaOffset M₀ r s_half t i j u v =
      gammaOffset M₀ r s_half t i j u + v * blockLen M₀ r s_half j := by
  exact ⟨rfl, rfl, rfl, rfl⟩

/-- Level-1 interval `Y_i`. -/
def intervalY (M₀ r s_half t i : ℕ) : Finset ℕ :=
  Finset.Icc (alphaOffset M₀ r s_half t i + 1)
    (alphaOffset M₀ r s_half t i + r * t * sumBlockLen M₀ r s_half s_half)

/-- Level-2 interval `Y_{i, j} = [β_{i, j} + 1, β_{i, j} + r * t * D_j]`. -/
def intervalYij (M₀ r s_half t i j : ℕ) : Finset ℕ :=
  Finset.Icc (betaOffset M₀ r s_half t i j + 1)
    (betaOffset M₀ r s_half t i j + r * t * blockLen M₀ r s_half j)

/-- Level-3 interval `Z_u^{i, j} = [γ_{i, j, u} + 1, γ_{i, j, u} + r * D_j]`. -/
def intervalZ (M₀ r s_half t i j u : ℕ) : Finset ℕ :=
  Finset.Icc (gammaOffset M₀ r s_half t i j u + 1)
    (gammaOffset M₀ r s_half t i j u + r * blockLen M₀ r s_half j)

/-- Level-4 `D_j`-block `Z_{u, v}^{i, j} = [σ_{i, j, u, v} + 1, σ_{i, j, u, v} + D_j]`. -/
def intervalZuv (M₀ r s_half t i j u v : ℕ) : Finset ℕ :=
  Finset.Icc (sigmaOffset M₀ r s_half t i j u v + 1)
    (sigmaOffset M₀ r s_half t i j u v + blockLen M₀ r s_half j)

/-- Definitional equality for `intervalYij`. -/
theorem intervalYij_def (M₀ r s_half t i j : ℕ) :
    intervalYij M₀ r s_half t i j =
      Finset.Icc (betaOffset M₀ r s_half t i j + 1)
        (betaOffset M₀ r s_half t i j + r * t * blockLen M₀ r s_half j) := by rfl

/-- Definitional equality for `intervalZuv`. -/
theorem intervalZuv_def (M₀ r s_half t i j u v : ℕ) :
    intervalZuv M₀ r s_half t i j u v =
      Finset.Icc (sigmaOffset M₀ r s_half t i j u v + 1)
        (sigmaOffset M₀ r s_half t i j u v + blockLen M₀ r s_half j) := by rfl

/-- Exact cardinality of `intervalYij`. -/
@[simp]
theorem card_intervalYij (M₀ r s_half t i j : ℕ) :
    (intervalYij M₀ r s_half t i j).card = r * t * blockLen M₀ r s_half j := by
  rw [intervalYij_def, Nat.card_Icc]
  omega

/-- Exact cardinality of `intervalZuv`. -/
@[simp]
theorem card_intervalZuv (M₀ r s_half t i j u v : ℕ) :
    (intervalZuv M₀ r s_half t i j u v).card = blockLen M₀ r s_half j := by
  rw [intervalZuv_def, Nat.card_Icc]
  omega

/-- Identification of `intervalZuv` with a shifted `dBlock` inside `intervalYij`:
`intervalZuv M₀ r s_half t i j u v` is `dBlock D_j ((u - 1) * r + v)` shifted upward by
`betaOffset M₀ r s_half t i j`. -/
theorem intervalZuv_eq_dBlock_shift (M₀ r s_half t i j u v : ℕ) :
    intervalZuv M₀ r s_half t i j u v =
      (dBlock (blockLen M₀ r s_half j) ((u - 1) * r + v)).image
        (· + betaOffset M₀ r s_half t i j) := by
  obtain ⟨_, _, hγ, hσ⟩ := offsets_def M₀ r s_half t i j u v
  have hbase :
      sigmaOffset M₀ r s_half t i j u v =
        betaOffset M₀ r s_half t i j + ((u - 1) * r + v) * blockLen M₀ r s_half j := by
    rw [hσ, hγ]
    ring
  ext x
  simp only [intervalZuv_def, Finset.mem_Icc, Finset.mem_image, mem_dBlock, hbase,
    Nat.add_mul, one_mul]
  constructor
  · rintro ⟨hlo, hhi⟩
    refine ⟨x - betaOffset M₀ r s_half t i j, ⟨by omega, by omega⟩, by omega⟩
  · rintro ⟨y, ⟨hy1, hy2⟩, rfl⟩
    exact ⟨by omega, by omega⟩

/-- Consecutive adjacency of `intervalYij` within a fixed `i`:
`betaOffset ... i (j + 1) = betaOffset ... i j + r * t * D_j` for `1 ≤ j`. -/
theorem betaOffset_step (M₀ r s_half t i j : ℕ) (hj : 1 ≤ j) :
    betaOffset M₀ r s_half t i (j + 1) =
      betaOffset M₀ r s_half t i j + r * t * blockLen M₀ r s_half j := by
  simp only [betaOffset]
  have hsub : j + 1 - 1 = j := by omega
  have hprev : j = (j - 1) + 1 := by omega
  rw [hsub, hprev, sumBlockLen_succ, ← hprev]
  ring

/-- Across `i` boundary, `intervalYij ... i s_half` is immediately followed by
`intervalYij ... (i + 1) 1`. -/
theorem betaOffset_wrap (M₀ r s_half t i : ℕ) (hi : 1 ≤ i) (hs : 1 ≤ s_half) :
    betaOffset M₀ r s_half t (i + 1) 1 =
      betaOffset M₀ r s_half t i s_half + r * t * blockLen M₀ r s_half s_half := by
  simp only [betaOffset, alphaOffset, Nat.sub_self, sumBlockLen_zero, mul_zero, add_zero]
  have hi_eq : i + 1 - 1 = (i - 1) + 1 := by omega
  have hsplit : sumBlockLen M₀ r s_half s_half =
      sumBlockLen M₀ r s_half (s_half - 1) + blockLen M₀ r s_half s_half := by
    conv_lhs => rw [show s_half = (s_half - 1) + 1 by omega, sumBlockLen_succ,
      show s_half - 1 + 1 = s_half by omega]
  calc
    (i + 1 - 1) * (r * t * sumBlockLen M₀ r s_half s_half)
      = (i - 1) * (r * t * sumBlockLen M₀ r s_half s_half) +
          r * t * sumBlockLen M₀ r s_half s_half := by rw [hi_eq, Nat.add_mul, one_mul]
    _ = (i - 1) * (r * t * sumBlockLen M₀ r s_half s_half) +
          (r * t * sumBlockLen M₀ r s_half (s_half - 1) +
            r * t * blockLen M₀ r s_half s_half) := by rw [hsplit, Nat.mul_add]
    _ = (i - 1) * (r * t * sumBlockLen M₀ r s_half s_half) +
          r * t * sumBlockLen M₀ r s_half (s_half - 1) +
          r * t * blockLen M₀ r s_half s_half := by ring

/-- Every `intervalYij` (`1 ≤ i ≤ w`, `1 ≤ j ≤ s_half`) lies inside `[1, N₁]`. -/
theorem intervalYij_subset_totalGrid {M₀ r s_half w t i j : ℕ}
    (hi1 : 1 ≤ i) (hiw : i ≤ w) (hj1 : 1 ≤ j) (hjs : j ≤ s_half) :
    intervalYij M₀ r s_half t i j ⊆ Finset.Icc 1 (totalGridSize M₀ r s_half w t) := by
  intro x hx
  rw [intervalYij_def, Finset.mem_Icc] at hx
  rw [Finset.mem_Icc, totalGridSize_def]
  have hsum_split :
      sumBlockLen M₀ r s_half (j - 1) + blockLen M₀ r s_half j ≤
        sumBlockLen M₀ r s_half s_half := by
    have hj_eq : (j - 1) + 1 = j := by omega
    have h1 : sumBlockLen M₀ r s_half (j - 1) + blockLen M₀ r s_half j =
        sumBlockLen M₀ r s_half j := by
      conv_rhs => rw [← hj_eq, sumBlockLen_succ, hj_eq]
    rw [h1, sumBlockLen_def, sumBlockLen_def]
    exact Finset.sum_le_sum_of_subset (Finset.Icc_subset_Icc_right hjs)
  have htop :
      betaOffset M₀ r s_half t i j + r * t * blockLen M₀ r s_half j ≤
        r * w * t * sumBlockLen M₀ r s_half s_half := by
    simp only [betaOffset, alphaOffset]
    calc
      (i - 1) * (r * t * sumBlockLen M₀ r s_half s_half) +
          r * t * sumBlockLen M₀ r s_half (j - 1) + r * t * blockLen M₀ r s_half j
        = (i - 1) * (r * t * sumBlockLen M₀ r s_half s_half) +
            r * t * (sumBlockLen M₀ r s_half (j - 1) + blockLen M₀ r s_half j) := by ring
      _ ≤ (i - 1) * (r * t * sumBlockLen M₀ r s_half s_half) +
            r * t * sumBlockLen M₀ r s_half s_half :=
          Nat.add_le_add_left (Nat.mul_le_mul_left _ hsum_split) _
      _ = ((i - 1) + 1) * (r * t * sumBlockLen M₀ r s_half s_half) := by ring
      _ = i * (r * t * sumBlockLen M₀ r s_half s_half) := by rw [Nat.sub_add_cancel hi1]
      _ ≤ w * (r * t * sumBlockLen M₀ r s_half s_half) := Nat.mul_le_mul_right _ hiw
      _ = r * w * t * sumBlockLen M₀ r s_half s_half := by ring
  exact ⟨by omega, le_trans hx.2 htop⟩

/-- Partition of `[1, N₁]` into the `w * s_half` consecutive intervals `intervalYij`. -/
theorem mem_totalGrid_iff_exists_intervalYij {M₀ r s_half w t x : ℕ}
    (hM₀ : 1 ≤ M₀) (hr : 1 ≤ r) (hs : 1 ≤ s_half) (ht : 1 ≤ t) :
    x ∈ Finset.Icc 1 (totalGridSize M₀ r s_half w t) ↔
      ∃ i ∈ Finset.Icc 1 w, ∃ j ∈ Finset.Icc 1 s_half, x ∈ intervalYij M₀ r s_half t i j := by
  constructor
  · intro hx
    rw [Finset.mem_Icc, totalGridSize_def] at hx
    set S := r * t * sumBlockLen M₀ r s_half s_half with hS_def
    have hS_pos : 0 < S := by
      have hD1 : 1 ≤ blockLen M₀ r s_half 1 := blockLen_pos hM₀
      have hsum_pos : 1 ≤ sumBlockLen M₀ r s_half s_half := by
        rw [sumBlockLen_def]
        have hmem1 : 1 ∈ Finset.Icc 1 s_half := Finset.mem_Icc.mpr ⟨le_rfl, hs⟩
        exact le_trans hD1 (Finset.single_le_sum (fun _ _ ↦ Nat.zero_le _) hmem1)
      rw [hS_def]
      exact Nat.mul_pos (Nat.mul_pos hr ht) hsum_pos
    have htot_eq : r * w * t * sumBlockLen M₀ r s_half s_half = w * S := by
      rw [hS_def]; ring
    rw [htot_eq] at hx
    set q : ℕ := (x - 1) / S
    let i : ℕ := q + 1
    have hi1 : 1 ≤ i := Nat.le_add_left 1 q
    have hi_le : i ≤ w := by
      have hlt : x - 1 < w * S := by omega
      have hdiv : q < w := (Nat.div_lt_iff_lt_mul hS_pos).mpr hlt
      dsimp only [i]
      omega
    have halpha_eq : alphaOffset M₀ r s_half t i = q * S := by
      simp only [alphaOffset, i, Nat.add_sub_cancel, ← hS_def]
    have hx_alpha :
        alphaOffset M₀ r s_half t i + 1 ≤ x ∧ x ≤ alphaOffset M₀ r s_half t i + S := by
      have hdiv_mul : S * q + (x - 1) % S = x - 1 := Nat.div_add_mod (x - 1) S
      have hmod_lt : (x - 1) % S < S := Nat.mod_lt (x - 1) hS_pos
      have hSq : q * S = S * q := mul_comm q S
      rw [halpha_eq, hSq]
      exact ⟨by omega, by omega⟩
    let y : ℕ := x - alphaOffset M₀ r s_half t i
    have hy_range : 1 ≤ y ∧ y ≤ r * t * sumBlockLen M₀ r s_half s_half := by
      rw [← hS_def]
      dsimp only [y]
      exact ⟨by omega, by omega⟩
    have hex_j : ∃ j ∈ Finset.Icc 1 s_half,
        r * t * sumBlockLen M₀ r s_half (j - 1) + 1 ≤ y ∧
          y ≤ r * t * sumBlockLen M₀ r s_half j := by
      by_contra hnone
      push Not at hnone
      have h_ind : ∀ j ≤ s_half, r * t * sumBlockLen M₀ r s_half j < y := by
        intro j
        induction j with
        | zero => intro _; simp; omega
        | succ m ihm =>
          intro hms
          have hm := ihm (by omega)
          have hstep := hnone (m + 1) (Finset.mem_Icc.mpr ⟨by omega, hms⟩)
            (by simp only [Nat.add_sub_cancel]; omega)
          omega
      exact absurd (h_ind s_half le_rfl) (not_lt_of_ge hy_range.2)
    obtain ⟨j, hj_mem, hj_lo, hj_hi⟩ := hex_j
    refine ⟨i, Finset.mem_Icc.mpr ⟨hi1, hi_le⟩, j, hj_mem, ?_⟩
    rw [intervalYij_def, Finset.mem_Icc]
    have hj1 : 1 ≤ j := (Finset.mem_Icc.mp hj_mem).1
    have hj_succ : sumBlockLen M₀ r s_half j =
        sumBlockLen M₀ r s_half (j - 1) + blockLen M₀ r s_half j := by
      conv_lhs => rw [show j = (j - 1) + 1 by omega, sumBlockLen_succ, show j - 1 + 1 = j by omega]
    rw [hj_succ, Nat.mul_add] at hj_hi
    simp only [betaOffset]
    dsimp only [y] at hj_lo hj_hi
    exact ⟨by omega, by omega⟩
  · rintro ⟨i, hi, j, hj, hx⟩
    exact intervalYij_subset_totalGrid (Finset.mem_Icc.mp hi).1 (Finset.mem_Icc.mp hi).2
      (Finset.mem_Icc.mp hj).1 (Finset.mem_Icc.mp hj).2 hx

/-- Canonical order-preserving injection `Fin (r - 1) → Fin r` omitting `v : Fin r` (`2 ≤ r`). -/
def omitColor {r : ℕ} (hr : 2 ≤ r) (v : Fin r) (c : Fin (r - 1)) : Fin r :=
  Fin.cast (by omega : (r - 1) + 1 = r)
    ((Fin.cast (by omega : r = (r - 1) + 1) v).succAbove c)

/-- `omitColor hr v c` never equals `v`. -/
theorem omitColor_ne {r : ℕ} (hr : 2 ≤ r) (v : Fin r) (c : Fin (r - 1)) :
    omitColor hr v c ≠ v := by
  intro heq
  have hval := congrArg Fin.val heq
  dsimp only [omitColor] at hval
  simp only [Fin.val_cast] at hval
  have hne := Fin.succAbove_ne (Fin.cast (by omega : r = (r - 1) + 1) v) c
  exact hne (Fin.ext hval)

/-- `omitColor hr v` is injective on `Fin (r - 1)`. -/
theorem omitColor_injective {r : ℕ} (hr : 2 ≤ r) (v : Fin r) :
    Function.Injective (omitColor hr v) := by
  intro c₁ c₂ heq
  have hval := congrArg Fin.val heq
  dsimp only [omitColor] at hval
  simp only [Fin.val_cast] at hval
  exact Fin.succAbove_right_injective (Fin.ext hval)

/-- Inductive `r`-coloring `φ : ℕ → Fin r`: on each block `Z_{u, v}^{i, j}`, shifts `x` into
`[1, D_j] ⊆ [1, N₀]` and applies `omitColor hr v ∘ φ₀`, omitting color `v` on `Z_{u, v}^{i, j}`. -/
noncomputable def inductiveColoring (M₀ r s_half t : ℕ) (hr : 2 ≤ r)
    (φ₀ : ℕ → Fin (r - 1)) (x : ℕ) : Fin r := by
  classical
  exact
    if h : ∃ p : ℕ × ℕ × ℕ × Fin r,
        1 ≤ p.1 ∧ 1 ≤ p.2.1 ∧ p.2.1 ≤ s_half ∧ 1 ≤ p.2.2.1 ∧ p.2.2.1 ≤ t ∧
          x ∈ intervalZuv M₀ r s_half t p.1 p.2.1 p.2.2.1 p.2.2.2.1 then
      let p := h.choose
      omitColor hr p.2.2.2 (φ₀ (x - sigmaOffset M₀ r s_half t p.1 p.2.1 p.2.2.1 p.2.2.2.1))
    else ⟨0, by omega⟩

private lemma intervalYij_disjoint {M₀ r s_half t i₁ j₁ i₂ j₂ : ℕ}
    (hi₁ : 1 ≤ i₁) (hj₁ : 1 ≤ j₁) (hjs₁ : j₁ ≤ s_half)
    (hi₂ : 1 ≤ i₂) (hj₂ : 1 ≤ j₂) (hjs₂ : j₂ ≤ s_half)
    (hne : (i₁, j₁) ≠ (i₂, j₂)) :
    Disjoint (intervalYij M₀ r s_half t i₁ j₁) (intervalYij M₀ r s_half t i₂ j₂) := by
  have hlt_offset : ∀ {a₁ b₁ a₂ b₂ : ℕ},
      1 ≤ a₁ → 1 ≤ b₁ → b₁ ≤ s_half → 1 ≤ a₂ → 1 ≤ b₂ → b₂ ≤ s_half →
      (a₁ < a₂ ∨ (a₁ = a₂ ∧ b₁ < b₂)) →
      betaOffset M₀ r s_half t a₁ b₁ + r * t * blockLen M₀ r s_half b₁ ≤
        betaOffset M₀ r s_half t a₂ b₂ := by
    intro a₁ b₁ a₂ b₂ ha₁ hb₁ hbs₁ ha₂ hb₂ _ hord
    rcases hord with ha_lt | ⟨rfl, hb_lt⟩
    · have hsum_le : sumBlockLen M₀ r s_half (b₁ - 1) + blockLen M₀ r s_half b₁ ≤
          sumBlockLen M₀ r s_half s_half := by
        have h1 : sumBlockLen M₀ r s_half (b₁ - 1) + blockLen M₀ r s_half b₁ =
            sumBlockLen M₀ r s_half b₁ := by
          conv_rhs => rw [show b₁ = (b₁ - 1) + 1 by omega, sumBlockLen_succ,
            show b₁ - 1 + 1 = b₁ by omega]
        rw [h1, sumBlockLen_def, sumBlockLen_def]
        exact Finset.sum_le_sum_of_subset (Finset.Icc_subset_Icc_right hbs₁)
      simp only [betaOffset, alphaOffset]
      calc
        (a₁ - 1) * (r * t * sumBlockLen M₀ r s_half s_half) +
            r * t * sumBlockLen M₀ r s_half (b₁ - 1) + r * t * blockLen M₀ r s_half b₁
          = (a₁ - 1) * (r * t * sumBlockLen M₀ r s_half s_half) +
              r * t * (sumBlockLen M₀ r s_half (b₁ - 1) + blockLen M₀ r s_half b₁) := by ring
        _ ≤ (a₁ - 1) * (r * t * sumBlockLen M₀ r s_half s_half) +
              r * t * sumBlockLen M₀ r s_half s_half :=
            Nat.add_le_add_left (Nat.mul_le_mul_left _ hsum_le) _
        _ = a₁ * (r * t * sumBlockLen M₀ r s_half s_half) := by
            have : (a₁ - 1) + 1 = a₁ := by omega
            calc _ = ((a₁ - 1) + 1) * (r * t * sumBlockLen M₀ r s_half s_half) := by ring
            _ = _ := by rw [this]
        _ ≤ (a₂ - 1) * (r * t * sumBlockLen M₀ r s_half s_half) :=
            Nat.mul_le_mul_right _ (by omega)
        _ ≤ (a₂ - 1) * (r * t * sumBlockLen M₀ r s_half s_half) +
              r * t * sumBlockLen M₀ r s_half (b₂ - 1) := Nat.le_add_right _ _
    · simp only [betaOffset]
      have h1 : sumBlockLen M₀ r s_half (b₁ - 1) + blockLen M₀ r s_half b₁ =
          sumBlockLen M₀ r s_half b₁ := by
        conv_rhs => rw [show b₁ = (b₁ - 1) + 1 by omega, sumBlockLen_succ,
          show b₁ - 1 + 1 = b₁ by omega]
      have h2 : sumBlockLen M₀ r s_half b₁ ≤ sumBlockLen M₀ r s_half (b₂ - 1) := by
        rw [sumBlockLen_def, sumBlockLen_def]
        exact Finset.sum_le_sum_of_subset (Finset.Icc_subset_Icc_right (by omega))
      calc
        alphaOffset M₀ r s_half t a₁ + r * t * sumBlockLen M₀ r s_half (b₁ - 1) +
            r * t * blockLen M₀ r s_half b₁
          = alphaOffset M₀ r s_half t a₁ +
              r * t * (sumBlockLen M₀ r s_half (b₁ - 1) + blockLen M₀ r s_half b₁) := by ring
        _ = alphaOffset M₀ r s_half t a₁ + r * t * sumBlockLen M₀ r s_half b₁ := by rw [h1]
        _ ≤ alphaOffset M₀ r s_half t a₁ + r * t * sumBlockLen M₀ r s_half (b₂ - 1) :=
            Nat.add_le_add_left (Nat.mul_le_mul_left _ h2) _
  rw [Finset.disjoint_left]
  intro x hx1 hx2
  rw [intervalYij_def, Finset.mem_Icc] at hx1 hx2
  rcases lt_trichotomy i₁ i₂ with hi_lt | rfl | hi_gt
  · have := hlt_offset hi₁ hj₁ hjs₁ hi₂ hj₂ hjs₂ (Or.inl hi_lt); omega
  · rcases lt_trichotomy j₁ j₂ with hj_lt | rfl | hj_gt
    · have := hlt_offset hi₁ hj₁ hjs₁ hi₂ hj₂ hjs₂ (Or.inr ⟨rfl, hj_lt⟩); omega
    · exact hne rfl
    · have := hlt_offset hi₂ hj₂ hjs₂ hi₁ hj₁ hjs₁ (Or.inr ⟨rfl, hj_gt⟩); omega
  · have := hlt_offset hi₂ hj₂ hjs₂ hi₁ hj₁ hjs₁ (Or.inl hi_gt); omega

/-- Pairwise disjointness of `intervalYij` across `(i, j)`. -/
theorem disjoint_intervalYij {M₀ r s_half t i₁ j₁ i₂ j₂ : ℕ}
    (hi₁ : 1 ≤ i₁) (hj₁ : 1 ≤ j₁) (hjs₁ : j₁ ≤ s_half)
    (hi₂ : 1 ≤ i₂) (hj₂ : 1 ≤ j₂) (hjs₂ : j₂ ≤ s_half)
    (hne : (i₁, j₁) ≠ (i₂, j₂)) :
    Disjoint (intervalYij M₀ r s_half t i₁ j₁) (intervalYij M₀ r s_half t i₂ j₂) := by
  exact intervalYij_disjoint hi₁ hj₁ hjs₁ hi₂ hj₂ hjs₂ hne

/-- Inclusion `intervalZuv M₀ r s_half t i j u v.1 ⊆ intervalYij M₀ r s_half t i j` for
`1 ≤ u ≤ t` and `v : Fin r`. -/
theorem intervalZuv_subset_intervalYij {M₀ r s_half t i j u : ℕ} (hu1 : 1 ≤ u) (hut : u ≤ t)
    (v : Fin r) :
    intervalZuv M₀ r s_half t i j u v.1 ⊆ intervalYij M₀ r s_half t i j := by
  rw [intervalZuv_eq_dBlock_shift, intervalYij_def]
  intro x hx
  obtain ⟨y, hy, rfl⟩ := Finset.mem_image.mp hx
  have hlt : (u - 1) * r + v.1 < r * t := by
    have hv := v.2
    calc
      (u - 1) * r + v.1 < (u - 1) * r + r := Nat.add_lt_add_left hv _
      _ = ((u - 1) + 1) * r := by ring
      _ = u * r := by rw [Nat.sub_add_cancel hu1]
      _ ≤ t * r := Nat.mul_le_mul_right _ hut
      _ = r * t := mul_comm t r
  have hy_sub := dBlock_subset_Icc hlt hy
  rw [Finset.mem_Icc] at hy_sub ⊢
  omega

/-- Exact evaluation of `inductiveColoring` on `x ∈ intervalZuv M₀ r s_half t i j u v.1`. -/
theorem inductiveColoring_apply_of_mem {M₀ r s_half t i j u : ℕ} {v : Fin r}
    (hr : 2 ≤ r) (hi1 : 1 ≤ i) (hj1 : 1 ≤ j) (hjs : j ≤ s_half)
    (hu1 : 1 ≤ u) (hut : u ≤ t) (φ₀ : ℕ → Fin (r - 1))
    {x : ℕ} (hx : x ∈ intervalZuv M₀ r s_half t i j u v.1) :
    inductiveColoring M₀ r s_half t hr φ₀ x =
      omitColor hr v (φ₀ (x - sigmaOffset M₀ r s_half t i j u v.1)) := by
  classical
  have hex : ∃ p : ℕ × ℕ × ℕ × Fin r,
      1 ≤ p.1 ∧ 1 ≤ p.2.1 ∧ p.2.1 ≤ s_half ∧ 1 ≤ p.2.2.1 ∧ p.2.2.1 ≤ t ∧
        x ∈ intervalZuv M₀ r s_half t p.1 p.2.1 p.2.2.1 p.2.2.2.1 :=
    ⟨⟨i, j, u, v⟩, hi1, hj1, hjs, hu1, hut, hx⟩
  change (if h : ∃ p : ℕ × ℕ × ℕ × Fin r,
      1 ≤ p.1 ∧ 1 ≤ p.2.1 ∧ p.2.1 ≤ s_half ∧ 1 ≤ p.2.2.1 ∧ p.2.2.1 ≤ t ∧
        x ∈ intervalZuv M₀ r s_half t p.1 p.2.1 p.2.2.1 p.2.2.2.1 then
      let p := h.choose
      omitColor hr p.2.2.2 (φ₀ (x - sigmaOffset M₀ r s_half t p.1 p.2.1 p.2.2.1 p.2.2.2.1))
    else ⟨0, by omega⟩) = _
  rw [dite_eq_left_of_eq_true (eq_true hex)]
  have hspec := hex.choose_spec
  generalize hex.choose = p₀ at hspec ⊢
  rcases p₀ with ⟨i', j', u', v'⟩
  obtain ⟨hi'1, hj'1, hj's, hu'1, hu't, hx'⟩ := hspec
  dsimp only at hi'1 hj'1 hj's hu'1 hu't hx' ⊢
  have hij_eq : (i', j') = (i, j) := by
    by_contra hne
    have hdis := intervalYij_disjoint (M₀ := M₀) (r := r) (t := t) hi'1 hj'1 hj's hi1 hj1 hjs hne
    exact Finset.disjoint_left.mp hdis
      (intervalZuv_subset_intervalYij hu'1 hu't v' hx')
      (intervalZuv_subset_intervalYij hu1 hut v hx)
  obtain ⟨rfl, rfl⟩ := Prod.mk.inj hij_eq
  rw [intervalZuv_eq_dBlock_shift] at hx hx'
  obtain ⟨y, hy, hy_eq⟩ := Finset.mem_image.mp hx
  obtain ⟨y', hy', hy'_eq⟩ := Finset.mem_image.mp hx'
  have hyy' : y = y' := by omega
  subst hyy'
  have hblk_eq : (u' - 1) * r + v'.1 = (u - 1) * r + v.1 := by
    by_contra hne
    exact Finset.disjoint_left.mp (disjoint_dBlock (D := blockLen M₀ r s_half j') hne) hy' hy
  have hv_eq : v' = v := by
    have hmod1 : ((u' - 1) * r + v'.1) % r = v'.1 := by
      rw [Nat.mul_add_mod_of_lt v'.2]
    have hmod2 : ((u - 1) * r + v.1) % r = v.1 := by
      rw [Nat.mul_add_mod_of_lt v.2]
    exact Fin.ext (by rw [← hmod1, hblk_eq, hmod2])
  subst hv_eq
  have hu_eq : u' = u := by
    have hmul : (u' - 1) * r = (u - 1) * r := by omega
    have hsub_eq : u' - 1 = u - 1 := Nat.eq_of_mul_eq_mul_right (by omega) hmul
    omega
  subst hu_eq
  rfl

/-- Color `v` never appears on `intervalZuv M₀ r s_half t i j u v.1` under `inductiveColoring`. -/
theorem inductiveColoring_ne_of_mem {M₀ r s_half t i j u : ℕ} {v : Fin r}
    (hr : 2 ≤ r) (hi1 : 1 ≤ i) (hj1 : 1 ≤ j) (hjs : j ≤ s_half)
    (hu1 : 1 ≤ u) (hut : u ≤ t) (φ₀ : ℕ → Fin (r - 1))
    {x : ℕ} (hx : x ∈ intervalZuv M₀ r s_half t i j u v.1) :
    inductiveColoring M₀ r s_half t hr φ₀ x ≠ v := by
  rw [inductiveColoring_apply_of_mem hr hi1 hj1 hjs hu1 hut φ₀ hx]
  exact omitColor_ne hr v _

/-- If `φ₀` has no monochromatic `AP_{k₀}(ε)` on `[1, N₀]`, then `inductiveColoring` has no
monochromatic `AP_{k₀}(ε)` inside any block `intervalZuv M₀ r s_half t i j u v.1`. -/
theorem not_hasMonoApproxArithProg_intervalZuv {ε : ℝ} {k₀ M₀ r s_half t i j u : ℕ} {v : Fin r}
    (hr : 2 ≤ r) (hi1 : 1 ≤ i) (hj1 : 1 ≤ j) (hjs : j ≤ s_half)
    (hu1 : 1 ≤ u) (hut : u ≤ t) {φ₀ : ℕ → Fin (r - 1)}
    (hφ₀ : ¬ HasMonoApproxArithProg ε k₀ (r - 1) (Finset.Icc 1 (baseSize M₀ r s_half)) φ₀) :
    ¬ HasMonoApproxArithProg ε k₀ r (intervalZuv M₀ r s_half t i j u v.1)
      (inductiveColoring M₀ r s_half t hr φ₀) := by
  intro hmono
  rw [hasMonoApproxArithProg_iff] at hmono
  obtain ⟨col, X, hX_sub, hX_ap, hX_col⟩ := hmono
  by_cases hX_empty : X = ∅
  · subst hX_empty
    obtain ⟨x_emb, hx_map, _, d, hd, hdist⟩ := isApproxArithProg_iff.mp hX_ap
    have hk₀_zero : k₀ = 0 := by
      have := Finset.card_map x_emb (s := Finset.univ)
      rw [hx_map, Finset.card_empty, Finset.card_fin] at this
      exact this.symm
    subst hk₀_zero
    exact hφ₀ (hasMonoApproxArithProg_iff.mpr ⟨⟨0, by omega⟩, ∅, Finset.empty_subset _,
      isApproxArithProg_iff.mpr ⟨⟨Fin.elim0, fun a ↦ Fin.elim0 a⟩, by ext z; simp,
        0, 1, zero_lt_one, fun a ↦ Fin.elim0 a⟩, fun z hz ↦ False.elim (Finset.notMem_empty z hz)⟩)
  obtain ⟨x₀, hx₀⟩ := Finset.nonempty_iff_ne_empty.mpr hX_empty
  have hx₀_eval := inductiveColoring_apply_of_mem hr hi1 hj1 hjs hu1 hut φ₀ (hX_sub hx₀)
  have hcol_eq : col = omitColor hr v (φ₀ (x₀ - sigmaOffset M₀ r s_half t i j u v.1)) := by
    rw [← hX_col x₀ hx₀, hx₀_eval]
  set c₀ : Fin (r - 1) := φ₀ (x₀ - sigmaOffset M₀ r s_half t i j u v.1)
  let σ := sigmaOffset M₀ r s_half t i j u v.1
  have hσ_le : ∀ x ∈ X, σ ≤ x := fun x hx ↦ by
    have := (Finset.mem_Icc.mp (hX_sub hx)).1
    dsimp only [σ]; omega
  refine hφ₀ (hasMonoApproxArithProg_iff.mpr ⟨c₀, X.image (· - σ), ?_, hX_ap.image_sub_right hσ_le,
    ?_⟩)
  · intro y hy
    obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp hy
    have hmem := Finset.mem_Icc.mp (hX_sub hx)
    have hD_le : blockLen M₀ r s_half j ≤ baseSize M₀ r s_half :=
      blockLen_le_baseSize hj1 (le_trans hj1 hjs)
    rw [Finset.mem_Icc]
    dsimp only [σ] at *
    exact ⟨by omega, by omega⟩
  · intro y hy
    obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp hy
    have heval := inductiveColoring_apply_of_mem hr hi1 hj1 hjs hu1 hut φ₀ (hX_sub hx)
    have h_eq : omitColor hr v (φ₀ (x - σ)) = omitColor hr v c₀ := by
      dsimp only [σ]
      rw [← heval, hX_col x hx, hcol_eq]
    exact omitColor_injective hr v h_eq

/-- Shifting `intervalYij M₀ r s_half t i j` back to `[1, r * t * D_j]` and assigning `-1` on
color-`c` blocks (`v = c`) and `+1` on `v ≠ c` produces an `IsAlternateLabelingNat` in which every
shifted point of a `c`-monochromatic set `X` has label `+1`. -/
theorem exists_alternateLabelingNat_on_intervalYij {M₀ r s_half t i j : ℕ}
    (hM₀ : 1 ≤ M₀) (hr : 2 ≤ r) (hi1 : 1 ≤ i) (hj1 : 1 ≤ j) (hjs : j ≤ s_half)
    (φ₀ : ℕ → Fin (r - 1)) (c : Fin r) :
    ∃ χ' : ℕ → ℤ,
      IsAlternateLabelingNat r t (blockLen M₀ r s_half j) χ' ∧
      ∀ x ∈ intervalYij M₀ r s_half t i j,
        inductiveColoring M₀ r s_half t hr φ₀ x = c →
        χ' (x - betaOffset M₀ r s_half t i j) = 1 := by
  let D := blockLen M₀ r s_half j
  have hD : 1 ≤ D := blockLen_pos hM₀
  let χ' : ℕ → ℤ := fun y ↦
    if ((y - 1) / D) % r = c.1 then -1 else 1
  have hpat : ∀ u < t, ∀ v : Fin r, ∀ y ∈ dBlock D (u * r + v.1),
      χ' y = if v = c then -1 else 1 := by
    intro u _ v y hy
    rw [mem_dBlock] at hy
    have hdiv : (y - 1) / D = u * r + v.1 := by
      have h1 : (u * r + v.1) * D ≤ y - 1 := by omega
      have h2 : y - 1 < ((u * r + v.1) + 1) * D := by omega
      exact Nat.div_eq_of_lt_le h1 (by simpa [Nat.add_mul, one_mul] using h2)
    have hmod : ((y - 1) / D % r) = v.1 := by
      rw [hdiv, Nat.mul_add_mod_of_lt v.2]
    dsimp only [χ']
    rw [hmod]
    by_cases hvc : v = c
    · subst hvc; simp
    · have hne : v.1 ≠ c.1 := fun hv ↦ hvc (Fin.ext hv)
      simp [hvc, hne]
  refine ⟨χ', isAlternateLabelingNat_of_block_pattern (by omega) hD c χ' hpat, ?_⟩
  intro x hx hcol
  have hy_mem : x - betaOffset M₀ r s_half t i j ∈ Finset.Icc 1 (r * t * D) := by
    rw [intervalYij_def, Finset.mem_Icc] at hx
    rw [Finset.mem_Icc]
    dsimp only [D]
    exact ⟨by omega, by omega⟩
  rw [← biUnion_dBlock, Finset.mem_biUnion] at hy_mem
  obtain ⟨idx, hidx_mem, hy_blk⟩ := hy_mem
  rw [Finset.mem_range] at hidx_mem
  let u₀ : ℕ := idx / r
  let v₀ : Fin r := ⟨idx % r, Nat.mod_lt _ (by omega)⟩
  have hidx_eq : u₀ * r + v₀.1 = idx := by
    dsimp only [u₀, v₀]
    rw [mul_comm, Nat.div_add_mod]
  have hu₀_lt : u₀ < t := by
    dsimp only [u₀]
    exact (Nat.div_lt_iff_lt_mul (by omega)).mpr (by linarith [mul_comm r t])
  rw [← hidx_eq] at hy_blk
  rw [hpat u₀ hu₀_lt v₀ _ hy_blk]
  have hv_ne_c : v₀ ≠ c := by
    intro hv_eq
    have hx_zuv : x ∈ intervalZuv M₀ r s_half t i j (u₀ + 1) c.1 := by
      rw [← hv_eq, intervalZuv_eq_dBlock_shift]
      simp only [Nat.add_sub_cancel]
      refine Finset.mem_image.mpr ⟨x - betaOffset M₀ r s_half t i j, hy_blk, ?_⟩
      rw [intervalYij_def, Finset.mem_Icc] at hx
      omega
    exact inductiveColoring_ne_of_mem hr hi1 hj1 hjs (Nat.le_add_left 1 u₀)
      (Nat.succ_le_of_lt hu₀_lt) φ₀ hx_zuv hcol
  simp [hv_ne_c]

end BlockHierarchy

end Papers.arxiv_2102_04651
