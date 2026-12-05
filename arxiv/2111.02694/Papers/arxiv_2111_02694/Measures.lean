module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Hiroki Takahasi, "Hausdorff dimension of sets with restricted, slowly growing partial quotients",
arXiv:2111.02694v1, https://arxiv.org/abs/2111.02694v1, Proc. Amer. Math. Soc. (2023),
DOI: https://doi.org/10.1090/proc/15579. Original paper copyright (c) 2023 the author(s),
licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
statements and proofs translated and formalized in Lean 4; no endorsement by the original author is
implied. See README.md. -/

public import PaperLib.Dynamics.IntervalMap.GaussMap.HirstDimension
public import PaperLib.Dynamics.IntervalMap.GaussMap.Lyapunov
public import PaperLib.Dynamics.IntervalMap.GaussMap.Bernoulli

/-!
# Bernoulli Measures Supported on Finite Blocks of Restricted $1$-Cylinders

Formalizes Section 3 of Hiroki Takahasi, *"Hausdorff dimension of sets with restricted, slowly
growing partial quotients"* (`arXiv:2111.02694v1`): given an infinite set $B \subseteq \mathbb{N}$
with $\tau(B) > 0$ and $\varepsilon \in (0, \tau(B)/2)$, constructs an inductively defined strictly
increasing block boundary sequence $\{b_m\}_{m \ge 0}$ in $B \cap \mathbb{N}_+$ with
$\sum_{b_m \le k < b_{m+1},\, k \in B} k^{-\tau(B)+\varepsilon} \ge 1$ and the corresponding
normalized Bernoulli measures $\mu_m$ supported on $B_m = \{k \in B : b_m \le k < b_{m+1}\}$,
proving that each $\mu_m$ is $T$-invariant and ergodic with finite entropy and Lyapunov exponent
satisfying
$$
  \liminf_{m \to \infty} \frac{h(\mu_m)}{\chi(\mu_m)} \ge \frac{\tau(B)}{2} - \varepsilon.
$$

## Main declarations

- `blockBoundarySeq`, `blockBoundarySeq_zero`, `blockBoundarySeq_mem`,
  `one_le_blockBoundarySeq`, `strictMono_blockBoundarySeq`, `tendsto_blockBoundarySeq`,
  `one_le_sum_blockBoundarySeq_rpow`: inductive block boundaries $b_m \in B \cap \mathbb{N}_+$.
- `measureBlockFinset`, `mem_measureBlockFinset_iff`, `nonempty_measureBlockFinset`,
  `one_le_of_mem_measureBlockFinset`, `one_le_sum_measureBlockFinset_rpow`: finite digit blocks
  $B_m = \{k \in B : b_m \le k < b_{m+1}\}$.
- `blockNormSum`, `blockNormSum_def`, `blockBernoulliWeightMeasure`,
  `isProbabilityMeasure_blockBernoulliWeightMeasure`, `blockBernoulliMeasure`,
  `blockBernoulliMeasure_def`, `isProbabilityMeasure_blockBernoulliMeasure`,
  `ergodic_blockBernoulliMeasure`, `blockBernoulliMeasure_supp_eq_one`,
  `blockBernoulliMeasure_real_cylinder_one`, `entropy_blockBernoulliMeasure_ge`,
  `lyapunov_blockBernoulliMeasure_le`, `exists_ergodic_block_bernoulli_measures`:
  Lemma 2 and its explicit witnesses.

## Source correspondence

In `main.tex` (`arXiv:2111.02694v1`):
- Section 3 (*Measures supported on restricted $1$-cylinders*, Lemma 2, Eqs. (3.1)–(3.3)):
  `blockBoundarySeq`, `measureBlockFinset`, `blockBernoulliMeasure`,
  `exists_ergodic_block_bernoulli_measures`.
-/

public section

open Filter MeasureTheory ProbabilityTheory Set Topology
open scoped ENNReal MeasureTheory NNReal Topology

namespace Papers.arxiv_2111_02694

open GenContFract PaperLib.GenContFract

/-! ### Inductive Block Boundaries and Finite Digit Blocks -/

section BlockSequence

private noncomputable def nextBlockBoundary (B : Set ℕ) (ε : ℝ) (cur : ℕ) : ℕ := by
  classical
  exact if h : ∃ N : ℕ, N ∈ B ∩ Set.Ici 1 ∧ cur < N ∧
      (1 : ℝ) ≤ ∑ k ∈ (Finset.Ico cur N).filter (· ∈ B),
        (k : ℝ) ^ (-(exponentOfConvergence B - ε))
    then Nat.find h else cur + 1

private lemma nextBlockBoundary_spec {B : Set ℕ} (hτ : 0 < exponentOfConvergence B)
    {ε : ℝ} (hε0 : 0 < ε) (hε : ε < exponentOfConvergence B / 2) (cur : ℕ) :
    let N := nextBlockBoundary B ε cur
    N ∈ B ∩ Set.Ici 1 ∧ cur < N ∧
      ∃ (_ : DecidablePred (· ∈ B)),
        (1 : ℝ) ≤ @Finset.sum ℕ ℝ _ ((Finset.Ico cur N).filter (· ∈ B))
          (fun k ↦ (k : ℝ) ^ (-(exponentOfConvergence B - ε))) := by
  classical
  let _ := hτ
  have hs0 : 0 ≤ exponentOfConvergence B - ε := by linarith
  have hs_lt : exponentOfConvergence B - ε < exponentOfConvergence (B ∩ Set.Ici 1) := by
    rw [exponentOfConvergence_inter_Ici B 1]; linarith
  obtain ⟨N₀, hN₀_mem, hN₀_gt, hN₀_sum⟩ :=
    exists_finset_sum_rpow_neg_ge_of_lt_exponentOfConvergence hs0 hs_lt cur 1
  have hex : ∃ N : ℕ, N ∈ B ∩ Set.Ici 1 ∧ cur < N ∧
      (1 : ℝ) ≤ ∑ k ∈ (Finset.Ico cur N).filter (· ∈ B),
        (k : ℝ) ^ (-(exponentOfConvergence B - ε)) := by
    refine ⟨N₀, hN₀_mem, hN₀_gt, hN₀_sum.trans ?_⟩
    refine Finset.sum_le_sum_of_subset_of_nonneg (fun k hk ↦ ?_)
      (fun _ _ _ ↦ Real.rpow_nonneg (Nat.cast_nonneg _) _)
    simp only [Finset.mem_filter, Set.mem_inter_iff] at hk ⊢
    exact ⟨hk.1, hk.2.1⟩
  dsimp only [nextBlockBoundary]
  rw [dite_eq_left hex]
  obtain ⟨h1, h2, h3⟩ := Nat.find_spec hex
  exact ⟨h1, h2, inferInstance, h3⟩

/-- Inductive block boundary sequence $\{b_m\}_{m \ge 0}$ in $B \cap \mathbb{N}_+$ starting at
$b_0 = \min(B \cap \mathbb{N}_+)$ and advancing by the minimal $b_{m+1} \in B \cap \mathbb{N}_+$
satisfying $\sum_{b_m \le k < b_{m+1},\, k \in B} k^{-(\tau(B) - \varepsilon)} \ge 1$. -/
noncomputable def blockBoundarySeq (B : Set ℕ) (ε : ℝ) : ℕ → ℕ
  | 0 => sInf (B ∩ Set.Ici 1)
  | m + 1 => nextBlockBoundary B ε (blockBoundarySeq B ε m)

/-- Base value `blockBoundarySeq B ε 0 = sInf (B ∩ Set.Ici 1)`. -/
@[simp]
theorem blockBoundarySeq_zero (B : Set ℕ) (ε : ℝ) :
    blockBoundarySeq B ε 0 = sInf (B ∩ Set.Ici 1) := by
  rfl

/-- Membership `blockBoundarySeq B ε m ∈ B ∩ Set.Ici 1` for all `m : ℕ` when `0 < τ(B)` and
`0 < ε < τ(B) / 2`. -/
theorem blockBoundarySeq_mem {B : Set ℕ} (hτ : 0 < exponentOfConvergence B)
    {ε : ℝ} (hε0 : 0 < ε) (hε : ε < exponentOfConvergence B / 2) (m : ℕ) :
    blockBoundarySeq B ε m ∈ B ∩ Set.Ici 1 := by
  cases m with
  | zero =>
    have hBinf : (B ∩ Set.Ici 1).Infinite := by
      rw [← exponentOfConvergence_inter_Ici B 1] at hτ
      exact infinite_of_exponentOfConvergence_pos hτ
    exact Nat.sInf_mem hBinf.nonempty
  | succ m => exact (nextBlockBoundary_spec hτ hε0 hε (blockBoundarySeq B ε m)).1

/-- Positivity `1 ≤ blockBoundarySeq B ε m` for all `m : ℕ`. -/
theorem one_le_blockBoundarySeq {B : Set ℕ} (hτ : 0 < exponentOfConvergence B)
    {ε : ℝ} (hε0 : 0 < ε) (hε : ε < exponentOfConvergence B / 2) (m : ℕ) :
    1 ≤ blockBoundarySeq B ε m :=
  (blockBoundarySeq_mem hτ hε0 hε m).2

/-- Strict monotonicity of `blockBoundarySeq B ε`. -/
theorem strictMono_blockBoundarySeq {B : Set ℕ} (hτ : 0 < exponentOfConvergence B)
    {ε : ℝ} (hε0 : 0 < ε) (hε : ε < exponentOfConvergence B / 2) :
    StrictMono (blockBoundarySeq B ε) :=
  strictMono_nat_of_lt_succ fun m ↦
    (nextBlockBoundary_spec hτ hε0 hε (blockBoundarySeq B ε m)).2.1

/-- Divergence `Tendsto (blockBoundarySeq B ε) atTop atTop`. -/
theorem tendsto_blockBoundarySeq {B : Set ℕ} (hτ : 0 < exponentOfConvergence B)
    {ε : ℝ} (hε0 : 0 < ε) (hε : ε < exponentOfConvergence B / 2) :
    Tendsto (blockBoundarySeq B ε) atTop atTop :=
  (strictMono_blockBoundarySeq hτ hε0 hε).tendsto_atTop

/-- The `m`-th finite digit block $B_m = \{k \in B : b_m \le k < b_{m+1}\}$. -/
noncomputable def measureBlockFinset (B : Set ℕ) (ε : ℝ) (m : ℕ) : Finset ℕ := by
  classical
  exact (Finset.Ico (blockBoundarySeq B ε m) (blockBoundarySeq B ε (m + 1))).filter (· ∈ B)

/-- Membership characterization for `measureBlockFinset B ε m`. -/
@[simp]
theorem mem_measureBlockFinset_iff {B : Set ℕ} {ε : ℝ} {m k : ℕ} :
    k ∈ measureBlockFinset B ε m ↔
      blockBoundarySeq B ε m ≤ k ∧ k < blockBoundarySeq B ε (m + 1) ∧ k ∈ B := by
  classical
  simp only [measureBlockFinset, Finset.mem_filter, Finset.mem_Ico]
  tauto

/-- Nonemptiness of `measureBlockFinset B ε m` (`b_m ∈ B_m`). -/
theorem nonempty_measureBlockFinset {B : Set ℕ} (hτ : 0 < exponentOfConvergence B)
    {ε : ℝ} (hε0 : 0 < ε) (hε : ε < exponentOfConvergence B / 2) (m : ℕ) :
    (measureBlockFinset B ε m).Nonempty := by
  refine ⟨blockBoundarySeq B ε m, mem_measureBlockFinset_iff.mpr ⟨le_rfl, ?_, ?_⟩⟩
  · exact strictMono_blockBoundarySeq hτ hε0 hε (Nat.lt_succ_self m)
  · exact (blockBoundarySeq_mem hτ hε0 hε m).1

/-- Every element `k ∈ measureBlockFinset B ε m` satisfies `1 ≤ k`. -/
theorem one_le_of_mem_measureBlockFinset {B : Set ℕ} (hτ : 0 < exponentOfConvergence B)
    {ε : ℝ} (hε0 : 0 < ε) (hε : ε < exponentOfConvergence B / 2) {m k : ℕ}
    (hk : k ∈ measureBlockFinset B ε m) : 1 ≤ k :=
  (one_le_blockBoundarySeq hτ hε0 hε m).trans (mem_measureBlockFinset_iff.mp hk).1

/-- Normalization lower bound `1 ≤ ∑ k ∈ measureBlockFinset B ε m, k ^ (-(τ(B) - ε))`
(Eq. (3.1)). -/
theorem one_le_sum_measureBlockFinset_rpow {B : Set ℕ} (hτ : 0 < exponentOfConvergence B)
    {ε : ℝ} (hε0 : 0 < ε) (hε : ε < exponentOfConvergence B / 2) (m : ℕ) :
    (1 : ℝ) ≤ ∑ k ∈ measureBlockFinset B ε m, (k : ℝ) ^ (-(exponentOfConvergence B - ε)) := by
  obtain ⟨_, _, _, h3⟩ := nextBlockBoundary_spec hτ hε0 hε (blockBoundarySeq B ε m)
  convert h3 using 2
  ext x
  simp only [mem_measureBlockFinset_iff, Finset.mem_filter, Finset.mem_Ico]
  tauto

end BlockSequence

/-! ### Normalized Bernoulli Measures on Finite Blocks -/

section BlockBernoulli

/-- Normalization sum $Z_m^{-1} = \sum_{k \in B_m} k^{-(\tau(B) - \varepsilon)}$. -/
noncomputable def blockNormSum (B : Set ℕ) (ε : ℝ) (m : ℕ) : ℝ :=
  ∑ k ∈ measureBlockFinset B ε m, (k : ℝ) ^ (-(exponentOfConvergence B - ε))

/-- Definitional unfolding of `blockNormSum`. -/
theorem blockNormSum_def (B : Set ℕ) (ε : ℝ) (m : ℕ) :
    blockNormSum B ε m =
      ∑ k ∈ measureBlockFinset B ε m, (k : ℝ) ^ (-(exponentOfConvergence B - ε)) := by
  rfl

private lemma one_le_blockNormSum {B : Set ℕ} (hτ : 0 < exponentOfConvergence B)
    {ε : ℝ} (hε0 : 0 < ε) (hε : ε < exponentOfConvergence B / 2) (m : ℕ) :
    1 ≤ blockNormSum B ε m :=
  one_le_sum_measureBlockFinset_rpow hτ hε0 hε m

private lemma blockNormSum_pos {B : Set ℕ} (hτ : 0 < exponentOfConvergence B)
    {ε : ℝ} (hε0 : 0 < ε) (hε : ε < exponentOfConvergence B / 2) (m : ℕ) :
    0 < blockNormSum B ε m :=
  lt_of_lt_of_le zero_lt_one (one_le_blockNormSum hτ hε0 hε m)

/-- The single-letter probability measure $p_m$ on $B_m$ assigning weight
$Z_m k^{-(\tau(B) - \varepsilon)}$ to each $k \in B_m$. -/
noncomputable def blockBernoulliWeightMeasure (B : Set ℕ) (ε : ℝ) (m : ℕ) :
    Measure (measureBlockFinset B ε m) :=
  ∑ k : measureBlockFinset B ε m,
    ENNReal.ofReal ((blockNormSum B ε m)⁻¹ * (k.1 : ℝ) ^ (-(exponentOfConvergence B - ε))) •
      Measure.dirac k

private lemma finset_sum_measure_apply {ι α : Type*} [MeasurableSpace α]
    (s : Finset ι) (μ : ι → Measure α) (S : Set α) :
    (∑ k ∈ s, μ k) S = ∑ k ∈ s, μ k S := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih => simp [Finset.sum_insert ha, ih]

/-- `blockBernoulliWeightMeasure B ε m` is a probability measure on `measureBlockFinset B ε m`. -/
theorem isProbabilityMeasure_blockBernoulliWeightMeasure {B : Set ℕ}
    (hτ : 0 < exponentOfConvergence B) {ε : ℝ} (hε0 : 0 < ε)
    (hε : ε < exponentOfConvergence B / 2) (m : ℕ) :
    IsProbabilityMeasure (blockBernoulliWeightMeasure B ε m) := by
  refine ⟨?_⟩
  simp only [blockBernoulliWeightMeasure, finset_sum_measure_apply, FunLike.coe_smul,
    Pi.smul_apply, Measure.dirac_apply_of_mem (Set.mem_univ _), smul_eq_mul, mul_one]
  have hnn : ∀ k ∈ (Finset.univ : Finset (measureBlockFinset B ε m)),
      0 ≤ (blockNormSum B ε m)⁻¹ * (k.1 : ℝ) ^ (-(exponentOfConvergence B - ε)) := fun k _ ↦
    mul_nonneg (inv_nonneg.mpr (blockNormSum_pos hτ hε0 hε m).le)
      (Real.rpow_nonneg (Nat.cast_nonneg _) _)
  rw [← ENNReal.ofReal_sum_of_nonneg hnn]
  have hsum : (∑ k : measureBlockFinset B ε m,
      (blockNormSum B ε m)⁻¹ * (k.1 : ℝ) ^ (-(exponentOfConvergence B - ε))) = 1 := by
    rw [← Finset.mul_sum, Finset.sum_coe_sort (measureBlockFinset B ε m)
      (fun k : ℕ ↦ (k : ℝ) ^ (-(exponentOfConvergence B - ε))),
      ← blockNormSum_def, inv_mul_cancel₀ (blockNormSum_pos hτ hε0 hε m).ne']
  rw [hsum, ENNReal.ofReal_one]

/-- Exact singleton weight
`(blockBernoulliWeightMeasure B ε m).real {k} = Z_m * k ^ (-(τ(B) - ε))`. -/
theorem blockBernoulliWeightMeasure_real_singleton {B : Set ℕ}
    (hτ : 0 < exponentOfConvergence B) {ε : ℝ} (hε0 : 0 < ε)
    (hε : ε < exponentOfConvergence B / 2) (m : ℕ) (k : measureBlockFinset B ε m) :
    (blockBernoulliWeightMeasure B ε m).real {k} =
      (blockNormSum B ε m)⁻¹ * (k.1 : ℝ) ^ (-(exponentOfConvergence B - ε)) := by
  classical
  have hnn : 0 ≤ (blockNormSum B ε m)⁻¹ * (k.1 : ℝ) ^ (-(exponentOfConvergence B - ε)) :=
    mul_nonneg (inv_nonneg.mpr (blockNormSum_pos hτ hε0 hε m).le)
      (Real.rpow_nonneg (Nat.cast_nonneg _) _)
  simp only [Measure.real, blockBernoulliWeightMeasure, finset_sum_measure_apply,
    FunLike.coe_smul, Pi.smul_apply, smul_eq_mul]
  rw [Finset.sum_eq_single k]
  · rw [Measure.dirac_apply_of_mem (Set.mem_singleton k), mul_one, ENNReal.toReal_ofReal hnn]
  · intro j _ hjk
    simp [Measure.dirac_apply' _ (measurableSet_singleton k), hjk.symm]
  · intro hk; exact absurd (Finset.mem_univ k) hk

/-- The `m`-th continued-fraction Bernoulli measure $\mu_m = \pi_*(p_m^{\mathbb{N}})$ on
$\mathbb{R}$ supported on the `1`-cylinders indexed by `measureBlockFinset B ε m`. -/
noncomputable def blockBernoulliMeasure (B : Set ℕ) (ε : ℝ) (m : ℕ) : Measure ℝ :=
  cfBernoulliMeasure (measureBlockFinset B ε m) (blockBernoulliWeightMeasure B ε m)

/-- Definitional unfolding of `blockBernoulliMeasure`. -/
theorem blockBernoulliMeasure_def (B : Set ℕ) (ε : ℝ) (m : ℕ) :
    blockBernoulliMeasure B ε m =
      cfBernoulliMeasure (measureBlockFinset B ε m) (blockBernoulliWeightMeasure B ε m) := by
  rfl

/-- `blockBernoulliMeasure B ε m` is a Borel probability measure on `ℝ`. -/
theorem isProbabilityMeasure_blockBernoulliMeasure {B : Set ℕ}
    (hτ : 0 < exponentOfConvergence B) {ε : ℝ} (hε0 : 0 < ε)
    (hε : ε < exponentOfConvergence B / 2) (m : ℕ) :
    IsProbabilityMeasure (blockBernoulliMeasure B ε m) := by
  have := isProbabilityMeasure_blockBernoulliWeightMeasure hτ hε0 hε m
  exact isProbabilityMeasure_cfBernoulliMeasure
    (fun _ hk ↦ one_le_of_mem_measureBlockFinset hτ hε0 hε hk) _

/-- `blockBernoulliMeasure B ε m` is `gaussMap`-invariant and ergodic. -/
theorem ergodic_blockBernoulliMeasure {B : Set ℕ}
    (hτ : 0 < exponentOfConvergence B) {ε : ℝ} (hε0 : 0 < ε)
    (hε : ε < exponentOfConvergence B / 2) (m : ℕ) :
    Ergodic gaussMap (blockBernoulliMeasure B ε m) := by
  have := isProbabilityMeasure_blockBernoulliWeightMeasure hτ hε0 hε m
  exact ergodic_gaussMap_cfBernoulliMeasure
    (fun _ hk ↦ one_le_of_mem_measureBlockFinset hτ hε0 hε hk) _

/-- `blockBernoulliMeasure B ε m` is supported on
`⋃ k ∈ measureBlockFinset B ε m, cylinder (fun _ ↦ k) 1 ∩ irrationalUnitInterval`. -/
theorem blockBernoulliMeasure_supp_eq_one {B : Set ℕ}
    (hτ : 0 < exponentOfConvergence B) {ε : ℝ} (hε0 : 0 < ε)
    (hε : ε < exponentOfConvergence B / 2) (m : ℕ) :
    blockBernoulliMeasure B ε m
      (⋃ k ∈ measureBlockFinset B ε m, cylinder (fun _ ↦ k) 1 ∩ irrationalUnitInterval) = 1 := by
  have := isProbabilityMeasure_blockBernoulliWeightMeasure hτ hε0 hε m
  exact cfBernoulliMeasure_union_cylinders_eq_one
    (fun _ hk ↦ one_le_of_mem_measureBlockFinset hτ hε0 hε hk) _

/-- Exact `1`-cylinder measure
`(blockBernoulliMeasure B ε m).real (cylinder (fun _ ↦ k) 1) = Z_m * k ^ (-(τ(B) - ε))`. -/
theorem blockBernoulliMeasure_real_cylinder_one {B : Set ℕ}
    (hτ : 0 < exponentOfConvergence B) {ε : ℝ} (hε0 : 0 < ε)
    (hε : ε < exponentOfConvergence B / 2) (m : ℕ) {k : ℕ}
    (hk : k ∈ measureBlockFinset B ε m) :
    (blockBernoulliMeasure B ε m).real (cylinder (fun _ ↦ k) 1) =
      (blockNormSum B ε m)⁻¹ * (k : ℝ) ^ (-(exponentOfConvergence B - ε)) := by
  have := isProbabilityMeasure_blockBernoulliWeightMeasure hτ hε0 hε m
  rw [Measure.real, blockBernoulliMeasure_def,
    cfBernoulliMeasure_cylinder_one
      (fun _ hj ↦ one_le_of_mem_measureBlockFinset hτ hε0 hε hj) _ ⟨k, hk⟩,
    ← Measure.real, blockBernoulliWeightMeasure_real_singleton hτ hε0 hε m ⟨k, hk⟩]

/-- Entropy lower bound (Eq. (3.2)):
`(τ(B) - ε) * Z_m * ∑ k ∈ B_m, k ^ (-(τ(B) - ε)) * Real.log k ≤ h(μ_m)`. -/
theorem entropy_blockBernoulliMeasure_ge {B : Set ℕ}
    (hτ : 0 < exponentOfConvergence B) {ε : ℝ} (hε0 : 0 < ε)
    (hε : ε < exponentOfConvergence B / 2) (m : ℕ) :
    (exponentOfConvergence B - ε) * (blockNormSum B ε m)⁻¹ *
      ∑ k ∈ measureBlockFinset B ε m,
        (k : ℝ) ^ (-(exponentOfConvergence B - ε)) * Real.log (k : ℝ) ≤
      (kolmogorovSinaiEntropy gaussMap (blockBernoulliMeasure B ε m)).toReal := by
  have := isProbabilityMeasure_blockBernoulliWeightMeasure hτ hε0 hε m
  have : Nonempty (measureBlockFinset B ε m) :=
    Finset.Nonempty.coe_sort (nonempty_measureBlockFinset hτ hε0 hε m)
  rw [blockBernoulliMeasure_def, toReal_kolmogorovSinaiEntropy_gaussMap_cfBernoulliMeasure
    (fun _ hk ↦ one_le_of_mem_measureBlockFinset hτ hε0 hε hk)]
  let Z : ℝ := (blockNormSum B ε m)⁻¹
  let s : ℝ := exponentOfConvergence B - ε
  have hZ_pos : 0 < Z := inv_pos.mpr (blockNormSum_pos hτ hε0 hε m)
  have hZ_le_one : Z ≤ 1 := inv_le_one_of_one_le₀ (one_le_blockNormSum hτ hε0 hε m)
  have hlogZ_nonpos : Real.log Z ≤ 0 := Real.log_nonpos hZ_pos.le hZ_le_one
  have hterm : ∀ k : measureBlockFinset B ε m,
      Real.negMulLog ((blockBernoulliWeightMeasure B ε m).real {k}) =
        -(Z * (k.1 : ℝ) ^ (-s)) * Real.log Z +
          s * Z * ((k.1 : ℝ) ^ (-s) * Real.log (k.1 : ℝ)) := by
    intro k
    rw [blockBernoulliWeightMeasure_real_singleton hτ hε0 hε m k, Real.negMulLog]
    have hk_pos : (0 : ℝ) < (k.1 : ℝ) :=
      Nat.cast_pos.mpr (one_le_of_mem_measureBlockFinset hτ hε0 hε k.2)
    have hrpow_pos : 0 < (k.1 : ℝ) ^ (-s) := Real.rpow_pos_of_pos hk_pos (-s)
    rw [Real.log_mul hZ_pos.ne' hrpow_pos.ne', Real.log_rpow hk_pos]
    ring
  simp_rw [hterm, Finset.sum_add_distrib]
  simp only [← Finset.sum_mul, Finset.sum_neg_distrib, ← Finset.mul_sum]
  have hsum_Z : (Z * ∑ k : measureBlockFinset B ε m, (k.1 : ℝ) ^ (-s)) = 1 := by
    rw [Finset.sum_coe_sort (measureBlockFinset B ε m)
      (fun k : ℕ ↦ (k : ℝ) ^ (-s)), ← blockNormSum_def,
      inv_mul_cancel₀ (blockNormSum_pos hτ hε0 hε m).ne']
  rw [hsum_Z, neg_one_mul, Finset.sum_coe_sort (measureBlockFinset B ε m)
    (fun k : ℕ ↦ (k : ℝ) ^ (-s) * Real.log (k : ℝ))]
  linarith

/-- Lyapunov exponent upper bound (Eq. (3.3)):
`χ(μ_m) ≤ 2 * Z_m * ∑ k ∈ B_m, k ^ (-(τ(B) - ε)) * Real.log (k + 1)`. -/
theorem lyapunov_blockBernoulliMeasure_le {B : Set ℕ}
    (hτ : 0 < exponentOfConvergence B) {ε : ℝ} (hε0 : 0 < ε)
    (hε : ε < exponentOfConvergence B / 2) (m : ℕ) :
    (gaussLyapunovExponent (blockBernoulliMeasure B ε m)).toReal ≤
      2 * (blockNormSum B ε m)⁻¹ *
        ∑ k ∈ measureBlockFinset B ε m,
          (k : ℝ) ^ (-(exponentOfConvergence B - ε)) * Real.log ((k : ℝ) + 1) := by
  have := isProbabilityMeasure_blockBernoulliMeasure hτ hε0 hε m
  have hsupp := blockBernoulliMeasure_supp_eq_one hτ hε0 hε m
  have hhi := gaussLyapunovExponent_le_two_mul_sum_log_add_one
    (fun _ hk ↦ one_le_of_mem_measureBlockFinset hτ hε0 hε hk) hsupp
  calc (gaussLyapunovExponent (blockBernoulliMeasure B ε m)).toReal
      ≤ 2 * ∑ k ∈ measureBlockFinset B ε m,
          (blockBernoulliMeasure B ε m).real (cylinder (fun _ ↦ k) 1) *
            Real.log ((k : ℝ) + 1) := hhi
    _ = 2 * ∑ k ∈ measureBlockFinset B ε m,
          ((blockNormSum B ε m)⁻¹ * (k : ℝ) ^ (-(exponentOfConvergence B - ε))) *
            Real.log ((k : ℝ) + 1) := by
          congr 1
          exact Finset.sum_congr rfl fun k hk ↦ by
            rw [blockBernoulliMeasure_real_cylinder_one hτ hε0 hε m hk]
    _ = 2 * (blockNormSum B ε m)⁻¹ *
          ∑ k ∈ measureBlockFinset B ε m,
            (k : ℝ) ^ (-(exponentOfConvergence B - ε)) * Real.log ((k : ℝ) + 1) := by
          rw [Finset.mul_sum, Finset.mul_sum]
          refine Finset.sum_congr rfl fun k _ ↦ by ring

/-- **Lemma 2 (Takahasi, `arXiv:2111.02694v1`)**: for any infinite subset $B \subseteq \mathbb{N}$
with $\tau(B) > 0$ and any $\varepsilon \in (0, \tau(B)/2)$, there exist a strictly increasing
sequence $\{b_m\}_{m \in \mathbb{N}}$ in $B \cap \mathbb{N}_+$ and a sequence
$\{\mu_m\}_{m \in \mathbb{N}}$ of $T$-invariant ergodic Borel probability measures on $\mathbb{R}$
such that for every $m$, $\sum_{b_m \le k < b_{m+1},\, k \in B} \mu_m(I(k)) = 1$, both $h(\mu_m)$
and $\chi(\mu_m)$ are finite, and
$\liminf_{m \to \infty} h(\mu_m) / \chi(\mu_m) \ge \tau(B)/2 - \varepsilon$. -/
theorem exists_ergodic_block_bernoulli_measures {B : Set ℕ} (hB : B.Infinite)
    (hτ : 0 < exponentOfConvergence B) {ε : ℝ} (hε0 : 0 < ε)
    (hε : ε < exponentOfConvergence B / 2) :
    ∃ (b : ℕ → ℕ) (μ : ℕ → Measure ℝ),
      StrictMono b ∧
      (∀ m : ℕ, b m ∈ B ∧ 1 ≤ b m) ∧
      (∀ m : ℕ, IsProbabilityMeasure (μ m)) ∧
      (∀ m : ℕ, Ergodic gaussMap (μ m)) ∧
      (∀ m : ℕ, (μ m) (⋃ (k : ℕ) (_ : b m ≤ k ∧ k < b (m + 1) ∧ k ∈ B),
        cylinder (fun _ ↦ k) 1 ∩ irrationalUnitInterval) = 1) ∧
      (∀ m : ℕ, kolmogorovSinaiEntropy gaussMap (μ m) < ⊤ ∧
        gaussLyapunovExponent (μ m) < ⊤) ∧
      exponentOfConvergence B / 2 - ε ≤
        Filter.liminf (fun m : ℕ ↦
          (kolmogorovSinaiEntropy gaussMap (μ m)).toReal /
            (gaussLyapunovExponent (μ m)).toReal) atTop := by
  classical
  have _ := hB.nonempty
  let b : ℕ → ℕ := blockBoundarySeq B ε
  let μ : ℕ → Measure ℝ := blockBernoulliMeasure B ε
  have hb_mem : ∀ m : ℕ, b m ∈ B ∧ 1 ≤ b m := fun m ↦
    ⟨(blockBoundarySeq_mem hτ hε0 hε m).1, one_le_blockBoundarySeq hτ hε0 hε m⟩
  have hμ_prob : ∀ m : ℕ, IsProbabilityMeasure (μ m) := fun m ↦
    isProbabilityMeasure_blockBernoulliMeasure hτ hε0 hε m
  have hμ_erg : ∀ m : ℕ, Ergodic gaussMap (μ m) := fun m ↦
    ergodic_blockBernoulliMeasure hτ hε0 hε m
  have hμ_supp : ∀ m : ℕ, (μ m) (⋃ (k : ℕ) (_ : b m ≤ k ∧ k < b (m + 1) ∧ k ∈ B),
      cylinder (fun _ ↦ k) 1 ∩ irrationalUnitInterval) = 1 := by
    intro m
    convert blockBernoulliMeasure_supp_eq_one hτ hε0 hε m using 2
    ext x
    simp only [Set.mem_iUnion, mem_measureBlockFinset_iff]
    tauto
  have hμ_fin : ∀ m : ℕ, kolmogorovSinaiEntropy gaussMap (μ m) < ⊤ ∧
      gaussLyapunovExponent (μ m) < ⊤ := by
    intro m
    have := isProbabilityMeasure_blockBernoulliWeightMeasure hτ hε0 hε m
    have := hμ_prob m
    have : Nonempty (measureBlockFinset B ε m) :=
      Finset.Nonempty.coe_sort (nonempty_measureBlockFinset hτ hε0 hε m)
    have hsupp_m := blockBernoulliMeasure_supp_eq_one hτ hε0 hε m
    refine ⟨?_, gaussLyapunovExponent_lt_top
      (fun _ hk ↦ one_le_of_mem_measureBlockFinset hτ hε0 hε hk) hsupp_m⟩
    dsimp only [μ]
    rw [blockBernoulliMeasure_def, kolmogorovSinaiEntropy_gaussMap_cfBernoulliMeasure
      (fun _ hk ↦ one_le_of_mem_measureBlockFinset hτ hε0 hε hk)]
    exact ENNReal.ofReal_lt_top
  refine ⟨b, μ, strictMono_blockBoundarySeq hτ hε0 hε, hb_mem, hμ_prob, hμ_erg, hμ_supp,
    hμ_fin, ?_⟩
  -- Asymptotic ratio bound `τ(B)/2 - ε ≤ liminf h(μ_m) / χ(μ_m)`:
  let s : ℝ := exponentOfConvergence B - ε
  have hs_pos : 0 < s := by linarith
  let c : ℝ := (exponentOfConvergence B - 2 * ε) / (exponentOfConvergence B - ε)
  have hc_lt_one : c < 1 := by
    rw [div_lt_one hs_pos]; linarith
  have hlog_ratio_tendsto : Tendsto (fun k : ℕ ↦ Real.log (k : ℝ) / Real.log ((k : ℝ) + 1))
      atTop (𝓝 1) := by
    have hlog2_pos : 0 < Real.log 2 := Real.log_pos (by norm_num)
    have hzero_ub : Tendsto (fun k : ℕ ↦ (Real.log 2)⁻¹ * (1 / (k : ℝ))) atTop (𝓝 0) := by
      simpa using tendsto_one_div_atTop_nhds_zero_nat.const_mul (Real.log 2)⁻¹
    have h1 : Tendsto (fun k : ℕ ↦ 1 - Real.log (1 + (k : ℝ)⁻¹) / Real.log ((k : ℝ) + 1))
        atTop (𝓝 (1 - 0)) := by
      refine tendsto_const_nhds.sub (tendsto_of_tendsto_of_tendsto_of_le_of_le'
        tendsto_const_nhds hzero_ub
        ((eventually_ge_atTop 2).mono fun k hk ↦ ?_)
        ((eventually_ge_atTop 2).mono fun k hk ↦ ?_))
      · have hk_pos : (0 : ℝ) < k := Nat.cast_pos.mpr (by omega)
        have hlog1_pos : 0 < Real.log ((k : ℝ) + 1) :=
          Real.log_pos (by exact_mod_cast (by omega : 1 < k + 1))
        exact div_nonneg (Real.log_nonneg (by linarith [inv_nonneg.mpr hk_pos.le])) hlog1_pos.le
      · have hk_pos : (0 : ℝ) < k := Nat.cast_pos.mpr (by omega)
        have hlog1_ge : Real.log 2 ≤ Real.log ((k : ℝ) + 1) :=
          Real.log_le_log (by norm_num) (by exact_mod_cast (by omega : 2 ≤ k + 1))
        have hlog_inv : Real.log (1 + (k : ℝ)⁻¹) ≤ (k : ℝ)⁻¹ := by
          have := Real.log_le_sub_one_of_pos (by positivity : (0 : ℝ) < 1 + (k : ℝ)⁻¹)
          linarith
        calc Real.log (1 + (k : ℝ)⁻¹) / Real.log ((k : ℝ) + 1)
            ≤ Real.log (1 + (k : ℝ)⁻¹) / Real.log 2 :=
              div_le_div_of_nonneg_left
                (Real.log_nonneg (by linarith [inv_nonneg.mpr hk_pos.le])) hlog2_pos hlog1_ge
          _ ≤ (k : ℝ)⁻¹ / Real.log 2 := div_le_div_of_nonneg_right hlog_inv hlog2_pos.le
          _ = (Real.log 2)⁻¹ * (1 / (k : ℝ)) := by ring
    rw [sub_zero] at h1
    refine h1.congr' ((eventually_ge_atTop 2).mono fun k hk ↦ ?_)
    have hk_pos : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.mpr (by omega)
    have hlog1_ne : Real.log ((k : ℝ) + 1) ≠ 0 :=
      (Real.log_pos (by exact_mod_cast (by omega : 1 < k + 1))).ne'
    have hadd_eq : (k : ℝ) + 1 = (k : ℝ) * (1 + (k : ℝ)⁻¹) := by
      rw [mul_add, mul_one, mul_inv_cancel₀ hk_pos.ne']
    have hlog_eq : Real.log ((k : ℝ) + 1) = Real.log (k : ℝ) + Real.log (1 + (k : ℝ)⁻¹) := by
      rw [hadd_eq, Real.log_mul hk_pos.ne' (by positivity)]
    dsimp only
    rw [one_sub_div hlog1_ne, hlog_eq, add_sub_cancel_right]
  obtain ⟨K₀, hK₀⟩ := eventually_atTop.mp (hlog_ratio_tendsto.eventually (Ioi_mem_nhds hc_lt_one))
  obtain ⟨M₀, hM₀⟩ := eventually_atTop.mp
    ((tendsto_blockBoundarySeq hτ hε0 hε).eventually_ge_atTop (max K₀ 2))
  have hχ_ge_two_log : ∀ m : ℕ, 2 * Real.log (b m : ℝ) ≤ (gaussLyapunovExponent (μ m)).toReal := by
    intro m
    have := hμ_prob m
    have hsupp_m := blockBernoulliMeasure_supp_eq_one hτ hε0 hε m
    have hlo := two_mul_sum_log_le_gaussLyapunovExponent
      (fun _ hk ↦ one_le_of_mem_measureBlockFinset hτ hε0 hε hk) hsupp_m
    have hbm_ge1 : (1 : ℝ) ≤ b m := by exact_mod_cast (hb_mem m).2
    have hlog_bm_nn : 0 ≤ Real.log (b m : ℝ) := Real.log_nonneg hbm_ge1
    have hsum_ge : Real.log (b m : ℝ) ≤
        ∑ k ∈ measureBlockFinset B ε m, (μ m).real (cylinder (fun _ ↦ k) 1) * Real.log (k : ℝ) := by
      calc Real.log (b m : ℝ)
          = (∑ k ∈ measureBlockFinset B ε m, (μ m).real (cylinder (fun _ ↦ k) 1)) *
              Real.log (b m : ℝ) := by
            have htot :
                (∑ k ∈ measureBlockFinset B ε m, (μ m).real (cylinder (fun _ ↦ k) 1)) = 1 := by
              rw [Finset.sum_congr rfl fun k hk ↦
                blockBernoulliMeasure_real_cylinder_one hτ hε0 hε m hk,
                ← Finset.mul_sum, ← blockNormSum_def,
                inv_mul_cancel₀ (blockNormSum_pos hτ hε0 hε m).ne']
            rw [htot, one_mul]
        _ = ∑ k ∈ measureBlockFinset B ε m,
              (μ m).real (cylinder (fun _ ↦ k) 1) * Real.log (b m : ℝ) := Finset.sum_mul _ _ _
        _ ≤ ∑ k ∈ measureBlockFinset B ε m,
              (μ m).real (cylinder (fun _ ↦ k) 1) * Real.log (k : ℝ) := by
            refine Finset.sum_le_sum fun k hk ↦ mul_le_mul_of_nonneg_left ?_ measureReal_nonneg
            exact Real.log_le_log (by positivity)
              (by exact_mod_cast (mem_measureBlockFinset_iff.mp hk).1)
    linarith
  have hev_ratio : ∀ᶠ m : ℕ in atTop,
      exponentOfConvergence B / 2 - ε ≤
        (kolmogorovSinaiEntropy gaussMap (μ m)).toReal /
          (gaussLyapunovExponent (μ m)).toReal := by
    refine (eventually_ge_atTop (max M₀ 1)).mono fun m hm ↦ ?_
    have hm_M₀ : M₀ ≤ m := le_trans (le_max_left M₀ 1) hm
    have hm_1 : 1 ≤ m := le_trans (le_max_right M₀ 1) hm
    have hbm_ge : max K₀ 2 ≤ b m := hM₀ m hm_M₀
    have hbm2 : 2 ≤ b m := le_trans (le_max_right K₀ 2) hbm_ge
    let Bₘ := measureBlockFinset B ε m
    let Z : ℝ := (blockNormSum B ε m)⁻¹
    have hZ_pos : 0 < Z := inv_pos.mpr (blockNormSum_pos hτ hε0 hε m)
    have hterm_le : ∀ k ∈ Bₘ,
        c * ((k : ℝ) ^ (-s) * Real.log ((k : ℝ) + 1)) ≤ (k : ℝ) ^ (-s) * Real.log (k : ℝ) := by
      intro k hk
      have hk_ge_bm : b m ≤ k := (mem_measureBlockFinset_iff.mp hk).1
      have hk_ge_K₀ : K₀ ≤ k := (le_max_left K₀ 2).trans (hbm_ge.trans hk_ge_bm)
      have hk_ge_2 : 2 ≤ k := hbm2.trans hk_ge_bm
      have hk_pos : (0 : ℝ) < k := Nat.cast_pos.mpr (by omega)
      have hlog_k1_pos : 0 < Real.log ((k : ℝ) + 1) :=
        Real.log_pos (by exact_mod_cast (by omega : 1 < k + 1))
      have hrat := (hK₀ k hk_ge_K₀).le
      rw [le_div_iff₀ hlog_k1_pos] at hrat
      have hrpow_nn : 0 ≤ (k : ℝ) ^ (-s) := Real.rpow_nonneg hk_pos.le (-s)
      calc c * ((k : ℝ) ^ (-s) * Real.log ((k : ℝ) + 1))
          = (k : ℝ) ^ (-s) * (c * Real.log ((k : ℝ) + 1)) := by ring
        _ ≤ (k : ℝ) ^ (-s) * Real.log (k : ℝ) := mul_le_mul_of_nonneg_left hrat hrpow_nn
    have hsum_ineq : c * (∑ k ∈ Bₘ, (k : ℝ) ^ (-s) * Real.log ((k : ℝ) + 1)) ≤
        ∑ k ∈ Bₘ, (k : ℝ) ^ (-s) * Real.log (k : ℝ) := by
      rw [Finset.mul_sum]
      exact Finset.sum_le_sum hterm_le
    have hχ_pos : 0 < (gaussLyapunovExponent (μ m)).toReal := by
      have hlog_bm_pos : 0 < Real.log (b m : ℝ) :=
        Real.log_pos (by exact_mod_cast (by omega : 1 < b m))
      linarith [hχ_ge_two_log m]
    have hh_ge : (exponentOfConvergence B / 2 - ε) * (gaussLyapunovExponent (μ m)).toReal ≤
        (kolmogorovSinaiEntropy gaussMap (μ m)).toReal := by
      have h1 := entropy_blockBernoulliMeasure_ge hτ hε0 hε m
      have h2 := lyapunov_blockBernoulliMeasure_le hτ hε0 hε m
      have hc_id : (exponentOfConvergence B / 2 - ε) * 2 = s * c := by
        dsimp only [s, c]
        rw [mul_div_cancel₀ _ hs_pos.ne']
        ring
      calc (exponentOfConvergence B / 2 - ε) * (gaussLyapunovExponent (μ m)).toReal
          ≤ (exponentOfConvergence B / 2 - ε) *
              (2 * Z * ∑ k ∈ Bₘ, (k : ℝ) ^ (-s) * Real.log ((k : ℝ) + 1)) :=
                mul_le_mul_of_nonneg_left h2 (by linarith)
        _ = (s * c) * (Z * ∑ k ∈ Bₘ, (k : ℝ) ^ (-s) * Real.log ((k : ℝ) + 1)) := by
              rw [← hc_id]; ring
        _ = s * Z * (c * ∑ k ∈ Bₘ, (k : ℝ) ^ (-s) * Real.log ((k : ℝ) + 1)) := by ring
        _ ≤ s * Z * ∑ k ∈ Bₘ, (k : ℝ) ^ (-s) * Real.log (k : ℝ) :=
              mul_le_mul_of_nonneg_left hsum_ineq (mul_nonneg hs_pos.le hZ_pos.le)
        _ ≤ (kolmogorovSinaiEntropy gaussMap (μ m)).toReal := h1
    exact (le_div_iff₀ hχ_pos).mpr hh_ge
  have hnorm_le_two : ∀ m : ℕ, blockNormSum B ε m ≤ 2 := by
    intro m
    let cur := blockBoundarySeq B ε m
    let N := nextBlockBoundary B ε cur
    let Bₘ := measureBlockFinset B ε m
    let kmax := Bₘ.max' (nonempty_measureBlockFinset hτ hε0 hε m)
    have hkmax_mem : kmax ∈ Bₘ := Finset.max'_mem Bₘ _
    obtain ⟨hkmax_ge, hkmax_lt, hkmax_B⟩ := mem_measureBlockFinset_iff.mp hkmax_mem
    have hsub : Bₘ ⊆ insert kmax ((Finset.Ico cur kmax).filter (· ∈ B)) := by
      intro k hk
      obtain ⟨h1, _, h3⟩ := mem_measureBlockFinset_iff.mp hk
      have hle : k ≤ kmax := Finset.le_max' Bₘ k hk
      rw [Finset.mem_insert, Finset.mem_filter, Finset.mem_Ico]
      rcases eq_or_lt_of_le hle with rfl | hlt
      · exact Or.inl rfl
      · exact Or.inr ⟨⟨h1, hlt⟩, h3⟩
    have hrest_lt : ∑ k ∈ (Finset.Ico cur kmax).filter (· ∈ B), (k : ℝ) ^ (-s) < 1 := by
      rcases eq_or_lt_of_le hkmax_ge with hcur_eq | hcur_lt
      · have hemp : (Finset.Ico cur kmax).filter (· ∈ B) = ∅ := by
          ext k; simp only [Finset.mem_filter, Finset.mem_Ico, Finset.notMem_empty, iff_false]
          change ¬ ((cur ≤ k ∧ k < kmax) ∧ k ∈ B); omega
        rw [hemp, Finset.sum_empty]; exact zero_lt_one
      · have hkmax_Ici : kmax ∈ B ∩ Set.Ici 1 :=
          ⟨hkmax_B, le_trans (one_le_blockBoundarySeq hτ hε0 hε m) hkmax_ge⟩
        by_contra! hge1
        have hex : ∃ M : ℕ, M ∈ B ∩ Set.Ici 1 ∧ cur < M ∧
            (1 : ℝ) ≤ ∑ k ∈ (Finset.Ico cur M).filter (· ∈ B),
              (k : ℝ) ^ (-(exponentOfConvergence B - ε)) :=
          ⟨kmax, hkmax_Ici, hcur_lt, hge1⟩
        have hmin : N ≤ kmax := by
          dsimp only [N, nextBlockBoundary]
          rw [dite_eq_left hex]
          exact Nat.find_min' hex ⟨hkmax_Ici, hcur_lt, hge1⟩
        change kmax < N at hkmax_lt
        omega
    calc blockNormSum B ε m
        ≤ ∑ k ∈ insert kmax ((Finset.Ico cur kmax).filter (· ∈ B)), (k : ℝ) ^ (-s) :=
          Finset.sum_le_sum_of_subset_of_nonneg hsub
            (fun _ _ _ ↦ Real.rpow_nonneg (Nat.cast_nonneg _) _)
      _ = (kmax : ℝ) ^ (-s) +
            ∑ k ∈ (Finset.Ico cur kmax).filter (· ∈ B), (k : ℝ) ^ (-s) :=
          Finset.sum_insert (by simp)
      _ ≤ 1 + 1 := by
          have hlast : (kmax : ℝ) ^ (-s) ≤ 1 :=
            Real.rpow_le_one_of_one_le_of_nonpos
              (by exact_mod_cast one_le_of_mem_measureBlockFinset hτ hε0 hε hkmax_mem)
              (by linarith)
          linarith
      _ = 2 := by norm_num
  have hcobdd : Filter.IsCoboundedUnder (· ≥ ·) atTop
      (fun m : ℕ ↦ (kolmogorovSinaiEntropy gaussMap (μ m)).toReal /
        (gaussLyapunovExponent (μ m)).toReal) := by
    let g : ℕ → ℝ := fun m ↦ (kolmogorovSinaiEntropy gaussMap (μ m)).toReal /
      (gaussLyapunovExponent (μ m)).toReal
    refine Filter.isCoboundedUnder_ge_of_le (x := max (g 0) (1 / 2 + s / 2)) atTop fun m ↦ ?_
    rcases Nat.eq_zero_or_pos m with rfl | hm_pos
    · exact le_max_left _ _
    · refine le_trans ?_ (le_max_right _ _)
      have hbm_ge2 : 2 ≤ b m := by
        have h1 : 1 ≤ b 0 := one_le_blockBoundarySeq hτ hε0 hε 0
        have hlt : b 0 < b m := strictMono_blockBoundarySeq hτ hε0 hε hm_pos
        omega
      have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
      have hχ_ge : 2 * Real.log 2 ≤ (gaussLyapunovExponent (μ m)).toReal :=
        le_trans (mul_le_mul_of_nonneg_left
          (Real.log_le_log (by norm_num) (by exact_mod_cast hbm_ge2)) (by norm_num))
          (hχ_ge_two_log m)
      have hχ_pos : 0 < (gaussLyapunovExponent (μ m)).toReal := by linarith
      have hh_le : (kolmogorovSinaiEntropy gaussMap (μ m)).toReal ≤
          Real.log 2 + s * ((gaussLyapunovExponent (μ m)).toReal / 2) := by
        have := isProbabilityMeasure_blockBernoulliWeightMeasure hτ hε0 hε m
        have : Nonempty (measureBlockFinset B ε m) :=
          Finset.Nonempty.coe_sort (nonempty_measureBlockFinset hτ hε0 hε m)
        rw [show μ m = blockBernoulliMeasure B ε m from rfl, blockBernoulliMeasure_def,
          toReal_kolmogorovSinaiEntropy_gaussMap_cfBernoulliMeasure
            (fun _ hk ↦ one_le_of_mem_measureBlockFinset hτ hε0 hε hk)]
        let Z : ℝ := (blockNormSum B ε m)⁻¹
        have hZ_pos : 0 < Z := inv_pos.mpr (blockNormSum_pos hτ hε0 hε m)
        have hterm : ∀ k : measureBlockFinset B ε m,
            Real.negMulLog ((blockBernoulliWeightMeasure B ε m).real {k}) =
              -(Z * (k.1 : ℝ) ^ (-s)) * Real.log Z +
                s * Z * ((k.1 : ℝ) ^ (-s) * Real.log (k.1 : ℝ)) := by
          intro k
          rw [blockBernoulliWeightMeasure_real_singleton hτ hε0 hε m k, Real.negMulLog]
          have hk_pos : (0 : ℝ) < (k.1 : ℝ) :=
            Nat.cast_pos.mpr (one_le_of_mem_measureBlockFinset hτ hε0 hε k.2)
          have hrpow_pos : 0 < (k.1 : ℝ) ^ (-s) := Real.rpow_pos_of_pos hk_pos (-s)
          rw [Real.log_mul hZ_pos.ne' hrpow_pos.ne', Real.log_rpow hk_pos]
          ring
        simp_rw [hterm, Finset.sum_add_distrib]
        simp only [← Finset.sum_mul, Finset.sum_neg_distrib, ← Finset.mul_sum]
        have hsum_Z : (Z * ∑ k : measureBlockFinset B ε m, (k.1 : ℝ) ^ (-s)) = 1 := by
          rw [Finset.sum_coe_sort (measureBlockFinset B ε m)
            (fun k : ℕ ↦ (k : ℝ) ^ (-s)), ← blockNormSum_def,
            inv_mul_cancel₀ (blockNormSum_pos hτ hε0 hε m).ne']
        rw [hsum_Z, neg_one_mul, Finset.sum_coe_sort (measureBlockFinset B ε m)
          (fun k : ℕ ↦ (k : ℝ) ^ (-s) * Real.log (k : ℝ))]
        have hneg_logZ : -Real.log Z ≤ Real.log 2 := by
          have : Z⁻¹ = blockNormSum B ε m := inv_inv _
          rw [← Real.log_inv, this]
          exact Real.log_le_log (blockNormSum_pos hτ hε0 hε m) (hnorm_le_two m)
        have hsum_le_χ : Z * ∑ k ∈ measureBlockFinset B ε m, (k : ℝ) ^ (-s) * Real.log (k : ℝ) ≤
            (gaussLyapunovExponent (μ m)).toReal / 2 := by
          have := hμ_prob m
          have hsupp_m := blockBernoulliMeasure_supp_eq_one hτ hε0 hε m
          have hlo := two_mul_sum_log_le_gaussLyapunovExponent
            (fun _ hk ↦ one_le_of_mem_measureBlockFinset hτ hε0 hε hk) hsupp_m
          have hcyl_eq : ∑ k ∈ measureBlockFinset B ε m,
              (μ m).real (cylinder (fun _ ↦ k) 1) * Real.log (k : ℝ) =
              Z * ∑ k ∈ measureBlockFinset B ε m, (k : ℝ) ^ (-s) * Real.log (k : ℝ) := by
            rw [Finset.mul_sum]
            refine Finset.sum_congr rfl fun k hk ↦ ?_
            rw [show μ m = blockBernoulliMeasure B ε m from rfl,
              blockBernoulliMeasure_real_cylinder_one hτ hε0 hε m hk]
            ring
          linarith
        dsimp only [μ, blockBernoulliMeasure] at hsum_le_χ
        nlinarith
      rw [div_le_iff₀ hχ_pos]
      nlinarith
  exact le_liminf_of_le hcobdd hev_ratio

end BlockBernoulli

end Papers.arxiv_2111_02694
