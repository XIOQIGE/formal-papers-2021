module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Wanchun Liu, Daniel E. Quevedo, Karl H.
   Johansson, Branka Vucetic, Yonghui Li, "Stability Conditions for Remote State Estimation of
   Multiple Systems over Multiple Markov Fading Channels", arXiv:2104.04181 (v3),
   https://arxiv.org/abs/2104.04181. Original paper copyright (c) 2021 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Probability.MarkovChain.Unichain
public import Papers.arxiv_2104_04181.MarkovMarginals

import Papers.arxiv_2104_04181.MatrixPrelims

/-!
# Necessity of the Spectral Stability Condition and Estimation-Cycle Analysis

Section 3.2 estimation-cycle constructs $\mathbf{\Xi}(j)$ (`Eq. (31)`),
$\tilde{\mathbf{\Xi}}(j)$ (`Eq. (30)`), and the pre-cycle transition matrix $\mathbf{G}$
(`Lemma 2`), Type-I and Type-II policy classification (`Definition 2`), the sharp unichain
characterization of $\mathbf{G}$ and zero-column stationary support (`Lemma 2`, `Remark 2`),
the renewal-reward cycle cost equivalences (`Lemma 3`), and the unconditional necessity
of $\rho_{\max}^2 \lambda_\infty < 1$ for mean-square stability (`Theorem 1`).

## Main declarations

- `Papers.arxiv_2104_04181.xiMat`, `Papers.arxiv_2104_04181.tildeXiMat`: error-run matrix
  product $\mathbf{\Xi}(j)$ (`Eq. (31)`) and cycle-absorption matrix
  $\tilde{\mathbf{\Xi}}(j)$ (`Eq. (30)`).
- `Papers.arxiv_2104_04181.sum_range_tildeXiMat_add_xiMat`,
  `Papers.arxiv_2104_04181.preCycleMat`: probability conservation telescoping identity and
  pre-cycle state transition matrix $\mathbf{G}$ (`Lemma 2`).
- `Papers.arxiv_2104_04181.IsTypeIPolicy`, `Papers.arxiv_2104_04181.IsTypeIIPolicy`,
  `Papers.arxiv_2104_04181.isTypeIPolicy_or_isTypeIIPolicy`,
  `Papers.arxiv_2104_04181.IsTypeIIPolicy.isStochasticMatrix_preCycleMat`: classification of
  AoI-dependent channel-selection rules (`Definition 2`) and row-stochasticity of $\mathbf{G}$
  under Type-II policies.
- `Papers.arxiv_2104_04181.isStationaryMeasure_iff_sub_one_transpose_mulVec_eq_zero`,
  `Papers.arxiv_2104_04181.lemma_G_unichain_repaired`,
  `Papers.arxiv_2104_04181.remark_2_preCycleMat_zero_col`: sharp unichain repair of Lemma 2
  (`Lemma 2`) and compiled Remark 2 (`draft_v1.tex` L562–587).
- `Papers.arxiv_2104_04181.avgCycleLen`, `Papers.arxiv_2104_04181.avgCycleCost`,
  `Papers.arxiv_2104_04181.cycleRenewalRatio`,
  `Papers.arxiv_2104_04181.lemma_C_only`,
  `Papers.arxiv_2104_04181.lemma_C_only_of_one_le_perronRoot`,
  `Papers.arxiv_2104_04181.lemma_C_only_of_one_lt_perronRoot`: finite-mean-cycle and
  unconditional unstable-process renewal equivalences (`Lemma 3`).
- `Papers.arxiv_2104_04181.theorem_1_necessity`: unconditional necessity of
  $\rho_{\max}^2 \lambda_\infty < 1$ for `IsStableUnder` (`Theorem 1`).

## Source correspondence

- `Eq. (31)`, `Eq. (30)`, `Lemma 2`, `Remark 2` (`draft_v1.tex` L562–587):
  `xiMat`, `tildeXiMat`, `sum_range_tildeXiMat_add_xiMat`, `preCycleMat`,
  `preCycleMat_isRowSubstochastic`, `IsTypeIIPolicy.isStochasticMatrix_preCycleMat`,
  `isStationaryMeasure_iff_sub_one_transpose_mulVec_eq_zero`, `lemma_G_unichain_repaired`,
  `remark_2_preCycleMat_zero_col`.
- `Definition 2`: `IsTypeIPolicy`, `IsTypeIIPolicy`, `isTypeIPolicy_or_isTypeIIPolicy`.
- `Lemma 3` (`draft_v1.tex` L631–634): `avgCycleLen`, `avgCycleCost`,
  `avgCycleCost_eq_top_of_avgCycleLen_eq_top`, `cycleRenewalRatio`, `lemma_C_only`,
  `lemma_C_only_of_one_le_perronRoot`, `lemma_C_only_of_one_lt_perronRoot`.
- `Theorem 1` (necessity): `theorem_1_necessity`.

## Formalization notes

See `README.md#formalization-notes`: `lemma_G_unichain_repaired` sharpens `Lemma 2` under
`(preCycleMat ch v).IsUnichain`, `lemma_C_only` / `lemma_C_only_of_one_lt_perronRoot` sharpen
`Lemma 3`, and `theorem_1_necessity` bypasses the flawed `Lemma 5` (`Lemma 5`) and
`Lemma 2` ergodicity claims via `bellmanOp`, `primitive_exists_pow_pos`, and
`lemma_c_lower_sum`.
-/

public section

namespace Papers.arxiv_2104_04181

open Matrix MeasureTheory ProbabilityTheory Finset
open scoped ENNReal

section CycleMatricesAndPolicies

/-- Cumulative packet-error transition matrix $\mathbf{\Xi}(j) = \prod_{i=1}^j \mathbf{E}(v(i))$
after $j$ consecutive packet failures (`Eq. (31)`). -/
def xiMat {S : Type*} [Fintype S] [DecidableEq S] {M : ℕ}
    (ch : MarkovFadingChannel S M) (v : ℕ → (S → Fin M)) : ℕ → Matrix S S ℝ
  | 0 => 1
  | j + 1 => xiMat ch v j * errMatrix ch (v j)

@[simp]
lemma xiMat_zero {S : Type*} [Fintype S] [DecidableEq S] {M : ℕ}
    (ch : MarkovFadingChannel S M) (v : ℕ → (S → Fin M)) :
    xiMat ch v 0 = 1 := by rfl

@[simp]
lemma xiMat_succ {S : Type*} [Fintype S] [DecidableEq S] {M : ℕ}
    (ch : MarkovFadingChannel S M) (v : ℕ → (S → Fin M)) (j : ℕ) :
    xiMat ch v (j + 1) = xiMat ch v j * errMatrix ch (v j) := by rfl

/-- First-success cycle transition matrix
$\tilde{\mathbf{\Xi}}(j) = \mathbf{\Xi}(j)\tilde{\mathbf{E}}(v(j))$ (`Eq. (30)`). -/
def tildeXiMat {S : Type*} [Fintype S] [DecidableEq S] {M : ℕ}
    (ch : MarkovFadingChannel S M) (v : ℕ → (S → Fin M)) (j : ℕ) : Matrix S S ℝ :=
  xiMat ch v j * succMatrix ch (v j)

lemma tildeXiMat_def {S : Type*} [Fintype S] [DecidableEq S] {M : ℕ}
    (ch : MarkovFadingChannel S M) (v : ℕ → (S → Fin M)) (j : ℕ) :
    tildeXiMat ch v j = xiMat ch v j * succMatrix ch (v j) := by rfl

/-- `xiMat ch v j` coincides with the finite word product
`wordProduct ch (fun i : Fin j ↦ v i.1)`. -/
theorem xiMat_eq_wordProduct {S : Type*} [Fintype S] [DecidableEq S] {M : ℕ}
    (ch : MarkovFadingChannel S M) (v : ℕ → (S → Fin M)) (j : ℕ) :
    xiMat ch v j = wordProduct ch (fun i : Fin j ↦ v i.1) := by
  induction j with
  | zero => rw [xiMat_zero ch, wordProduct_zero ch]
  | succ j ih =>
    rw [xiMat_succ, ih, wordProduct_snoc]
    rfl

/-- All entries of `xiMat ch v j` are nonnegative. -/
theorem xiMat_nonneg {S : Type*} [Fintype S] [DecidableEq S] {M : ℕ}
    (ch : MarkovFadingChannel S M) (v : ℕ → (S → Fin M)) (j : ℕ) (i k : S) :
    0 ≤ xiMat ch v j i k := by
  rw [xiMat_eq_wordProduct]
  exact wordProduct_nonneg ch _ i k

/-- All entries of `tildeXiMat ch v j` are nonnegative. -/
theorem tildeXiMat_nonneg {S : Type*} [Fintype S] [DecidableEq S] {M : ℕ}
    (ch : MarkovFadingChannel S M) (v : ℕ → (S → Fin M)) (j : ℕ) (i k : S) :
    0 ≤ tildeXiMat ch v j i k := by
  rw [tildeXiMat_def, Matrix.mul_apply]
  exact Finset.sum_nonneg fun r _ ↦
    mul_nonneg (xiMat_nonneg ch v j i r) (succMatrix_nonneg ch _ r k)

/-- `xiMat ch v j` is row-substochastic for every `j`. -/
theorem xiMat_isRowSubstochastic {S : Type*} [Fintype S] [DecidableEq S] {M : ℕ}
    (ch : MarkovFadingChannel S M) (v : ℕ → (S → Fin M)) (j : ℕ) :
    (xiMat ch v j).IsRowSubstochastic := by
  rw [xiMat_eq_wordProduct]
  exact wordProduct_isRowSubstochastic ch _

/-- `tildeXiMat ch v j` is row-substochastic for every `j`. -/
theorem tildeXiMat_isRowSubstochastic {S : Type*} [Fintype S] [DecidableEq S] {M : ℕ}
    (ch : MarkovFadingChannel S M) (v : ℕ → (S → Fin M)) (j : ℕ) :
    (tildeXiMat ch v j).IsRowSubstochastic := by
  rw [tildeXiMat_def]
  exact (xiMat_isRowSubstochastic ch v j).mul (succMatrix_isRowSubstochastic ch (v j))

private lemma matSum_rowProjMat_mul_transMat {S : Type*} [Fintype S] [DecidableEq S] {M : ℕ}
    (ch : MarkovFadingChannel S M) (m : S) (A : Matrix S S ℝ) :
    matSum (rowProjMat m * (A * ch.transMat)) = matSum (rowProjMat m * A) := by
  rw [matSum_rowProjMat_mul, matSum_rowProjMat_mul]
  calc ∑ j : S, (A * ch.transMat) m j
      = ∑ j : S, ∑ k : S, A m k * ch.transMat k j := by simp [Matrix.mul_apply]
    _ = ∑ k : S, ∑ j : S, A m k * ch.transMat k j := Finset.sum_comm
    _ = ∑ k : S, A m k * ∑ j : S, ch.transMat k j := by
        refine Finset.sum_congr rfl fun k _ ↦ (Finset.mul_sum _ _ _).symm
    _ = ∑ k : S, A m k := by
        refine Finset.sum_congr rfl fun k _ ↦ by rw [ch.trans_stoch.row_sum k, mul_one]

/-- Exact probability conservation telescoping identity over `T` steps from state `m`:
the probability of succeeding within `T` steps plus the probability of failing all `T` steps
equals `1`. -/
theorem sum_range_tildeXiMat_add_xiMat {S : Type*} [Fintype S] [DecidableEq S] {M : ℕ}
    (ch : MarkovFadingChannel S M) (v : ℕ → (S → Fin M)) (m : S) (T : ℕ) :
    (∑ j ∈ Finset.range T, matSum (rowProjMat m * tildeXiMat ch v j)) +
      matSum (rowProjMat m * xiMat ch v T) = 1 := by
  induction T with
  | zero =>
    rw [Finset.range_zero, Finset.sum_empty, zero_add, xiMat_zero, matSum_rowProjMat_mul]
    simp [Matrix.one_apply]
  | succ T ih =>
    have hstep : matSum (rowProjMat m * tildeXiMat ch v T) +
        matSum (rowProjMat m * xiMat ch v (T + 1)) =
        matSum (rowProjMat m * xiMat ch v T) := by
      have hmat : rowProjMat m * tildeXiMat ch v T + rowProjMat m * xiMat ch v (T + 1) =
          rowProjMat m * (xiMat ch v T * ch.transMat) := by
        rw [tildeXiMat_def, xiMat_succ, ← Matrix.mul_add, ← Matrix.mul_add, add_comm,
          errMatrix_add_succMatrix]
      calc matSum (rowProjMat m * tildeXiMat ch v T) +
            matSum (rowProjMat m * xiMat ch v (T + 1))
          = matSum (rowProjMat m * tildeXiMat ch v T + rowProjMat m * xiMat ch v (T + 1)) := by
            simp [matSum_def, Finset.sum_add_distrib]
        _ = matSum (rowProjMat m * (xiMat ch v T * ch.transMat)) := by rw [hmat]
        _ = matSum (rowProjMat m * xiMat ch v T) :=
            matSum_rowProjMat_mul_transMat ch m (xiMat ch v T)
    rw [Finset.sum_range_succ, add_assoc, hstep, ih]

private lemma matSum_rowProjMat_mul_nonneg {S : Type*} [Fintype S] [DecidableEq S] (m : S)
    {A : Matrix S S ℝ} (hA : ∀ i j, 0 ≤ A i j) :
    0 ≤ matSum (rowProjMat m * A) := by
  rw [matSum_rowProjMat_mul]
  exact Finset.sum_nonneg fun j _ ↦ hA m j

/-- Summability of the step-`j` cycle absorption probabilities from state `m`. -/
theorem summable_matSum_tildeXiMat {S : Type*} [Fintype S] [DecidableEq S] {M : ℕ}
    (ch : MarkovFadingChannel S M) (v : ℕ → (S → Fin M)) (m : S) :
    Summable (fun j : ℕ ↦ matSum (rowProjMat m * tildeXiMat ch v j)) := by
  refine summable_of_sum_range_le (c := 1)
    (fun j ↦ matSum_rowProjMat_mul_nonneg m (tildeXiMat_nonneg ch v j)) fun T ↦ ?_
  have hnn : 0 ≤ matSum (rowProjMat m * xiMat ch v T) :=
    matSum_rowProjMat_mul_nonneg m (xiMat_nonneg ch v T)
  linarith [sum_range_tildeXiMat_add_xiMat ch v m T]

/-- Total absorption probability over all finite cycle lengths is at most `1`. -/
theorem tsum_matSum_tildeXiMat_le_one {S : Type*} [Fintype S] [DecidableEq S] {M : ℕ}
    (ch : MarkovFadingChannel S M) (v : ℕ → (S → Fin M)) (m : S) :
    (∑' j : ℕ, matSum (rowProjMat m * tildeXiMat ch v j)) ≤ 1 := by
  refine (summable_matSum_tildeXiMat ch v m).tsum_le_of_sum_range_le fun T ↦ ?_
  have hnn : 0 ≤ matSum (rowProjMat m * xiMat ch v T) :=
    matSum_rowProjMat_mul_nonneg m (xiMat_nonneg ch v T)
  linarith [sum_range_tildeXiMat_add_xiMat ch v m T]

/-- Pre-cycle channel state transition matrix
$\mathbf{G} = \sum_{k=0}^\infty \tilde{\mathbf{\Xi}}(k)$ (`Lemma 2`). -/
noncomputable def preCycleMat {S : Type*} [Fintype S] [DecidableEq S] {M : ℕ}
    (ch : MarkovFadingChannel S M) (v : ℕ → (S → Fin M)) : Matrix S S ℝ :=
  fun i j ↦ ∑' k : ℕ, tildeXiMat ch v k i j

lemma preCycleMat_apply {S : Type*} [Fintype S] [DecidableEq S] {M : ℕ}
    (ch : MarkovFadingChannel S M) (v : ℕ → (S → Fin M)) (i j : S) :
    preCycleMat ch v i j = ∑' k : ℕ, tildeXiMat ch v k i j := by rfl

private lemma summable_tildeXiMat_entry {S : Type*} [Fintype S] [DecidableEq S] {M : ℕ}
    (ch : MarkovFadingChannel S M) (v : ℕ → (S → Fin M)) (i j : S) :
    Summable (fun k : ℕ ↦ tildeXiMat ch v k i j) := by
  refine Summable.of_nonneg_of_le
    (fun k ↦ tildeXiMat_nonneg ch v k i j)
    (fun k ↦ ?_)
    (summable_matSum_tildeXiMat ch v i)
  rw [matSum_rowProjMat_mul]
  exact Finset.single_le_sum (fun r _ ↦ tildeXiMat_nonneg ch v k i r) (Finset.mem_univ j)

/-- All entries of `preCycleMat ch v` are nonnegative. -/
theorem preCycleMat_nonneg {S : Type*} [Fintype S] [DecidableEq S] {M : ℕ}
    (ch : MarkovFadingChannel S M) (v : ℕ → (S → Fin M)) (i j : S) :
    0 ≤ preCycleMat ch v i j :=
  tsum_nonneg fun k ↦ tildeXiMat_nonneg ch v k i j

/-- `preCycleMat ch v` is row-substochastic (`Lemma 2`). -/
theorem preCycleMat_isRowSubstochastic {S : Type*} [Fintype S] [DecidableEq S] {M : ℕ}
    (ch : MarkovFadingChannel S M) (v : ℕ → (S → Fin M)) :
    (preCycleMat ch v).IsRowSubstochastic := by
  rw [Matrix.isRowSubstochastic_iff]
  refine ⟨preCycleMat_nonneg ch v, fun i ↦ ?_⟩
  have hswap : ∑ j : S, preCycleMat ch v i j =
      ∑' k : ℕ, ∑ j : S, tildeXiMat ch v k i j := by
    simp only [preCycleMat_apply]
    exact (Summable.tsum_finsetSum fun j _ ↦ summable_tildeXiMat_entry ch v i j).symm
  rw [hswap]
  simpa only [matSum_rowProjMat_mul] using tsum_matSum_tildeXiMat_le_one ch v i

/-- Type-I channel-selection rule (`Definition 2`): beyond some finite AoI threshold $\bar{\phi}$,
all selected channels have identically zero packet-success matrix
$\tilde{\mathbf{E}}(v(\phi)) = 0$. -/
def IsTypeIPolicy {S : Type*} [Fintype S] [DecidableEq S] {M : ℕ}
    (ch : MarkovFadingChannel S M) (v : ℕ → (S → Fin M)) : Prop :=
  ∃ φbar : ℕ, ∀ φ : ℕ, φbar < φ → succMatrix ch (v φ) = 0

lemma isTypeIPolicy_iff {S : Type*} [Fintype S] [DecidableEq S] {M : ℕ}
    (ch : MarkovFadingChannel S M) (v : ℕ → (S → Fin M)) :
    IsTypeIPolicy ch v ↔ ∃ φbar : ℕ, ∀ φ : ℕ, φbar < φ → succMatrix ch (v φ) = 0 := by rfl

/-- Type-II channel-selection rule (`Definition 2`): for every AoI threshold $\phi$, there exists
a strictly larger AoI $\phi' > \phi$ with nonzero packet-success matrix
$\tilde{\mathbf{E}}(v(\phi')) \neq 0$. -/
def IsTypeIIPolicy {S : Type*} [Fintype S] [DecidableEq S] {M : ℕ}
    (ch : MarkovFadingChannel S M) (v : ℕ → (S → Fin M)) : Prop :=
  ∀ φ : ℕ, ∃ φ' : ℕ, φ < φ' ∧ succMatrix ch (v φ') ≠ 0

lemma isTypeIIPolicy_iff {S : Type*} [Fintype S] [DecidableEq S] {M : ℕ}
    (ch : MarkovFadingChannel S M) (v : ℕ → (S → Fin M)) :
    IsTypeIIPolicy ch v ↔ ∀ φ : ℕ, ∃ φ' : ℕ, φ < φ' ∧ succMatrix ch (v φ') ≠ 0 := by rfl

/-- Every AoI-dependent channel-selection sequence is either Type-I or Type-II (`Definition 2`). -/
theorem isTypeIPolicy_or_isTypeIIPolicy {S : Type*} [Fintype S] [DecidableEq S] {M : ℕ}
    (ch : MarkovFadingChannel S M) (v : ℕ → (S → Fin M)) :
    IsTypeIPolicy ch v ∨ IsTypeIIPolicy ch v := by
  by_cases hI : IsTypeIPolicy ch v
  · exact Or.inl hI
  · right
    rw [isTypeIPolicy_iff] at hI
    push Not at hI
    exact hI

private lemma xiMat_add {S : Type*} [Fintype S] [DecidableEq S] {M : ℕ}
    (ch : MarkovFadingChannel S M) (v : ℕ → (S → Fin M)) (t k : ℕ) :
    xiMat ch v (t + k) = xiMat ch v t * xiMat ch (fun i ↦ v (t + i)) k := by
  induction k with
  | zero => simp
  | succ k ih => rw [← Nat.add_assoc, xiMat_succ, xiMat_succ, ih, Matrix.mul_assoc]

private lemma tildeXiMat_add {S : Type*} [Fintype S] [DecidableEq S] {M : ℕ}
    (ch : MarkovFadingChannel S M) (v : ℕ → (S → Fin M)) (t k : ℕ) :
    tildeXiMat ch v (t + k) = xiMat ch v t * tildeXiMat ch (fun i ↦ v (t + i)) k := by
  rw [tildeXiMat_def, tildeXiMat_def, xiMat_add, Matrix.mul_assoc]

private lemma matSum_rowProjMat_tildeXiMat_add {S : Type*} [Fintype S] [DecidableEq S] {M : ℕ}
    (ch : MarkovFadingChannel S M) (v : ℕ → (S → Fin M)) (m : S) (t L : ℕ) :
    ∑ l ∈ Finset.range L, matSum (rowProjMat m * tildeXiMat ch v (t + l)) =
      ∑ r : S, xiMat ch v t m r *
        ∑ l ∈ Finset.range L, matSum (rowProjMat r * tildeXiMat ch (fun i ↦ v (t + i)) l) := by
  simp_rw [tildeXiMat_add, matSum_rowProjMat_mul, Matrix.mul_apply]
  have hswap1 : (∑ x ∈ Finset.range L, ∑ j : S, ∑ r : S,
        xiMat ch v t m r * tildeXiMat ch (fun i ↦ v (t + i)) x r j) =
      ∑ x ∈ Finset.range L, ∑ r : S, ∑ j : S,
        xiMat ch v t m r * tildeXiMat ch (fun i ↦ v (t + i)) x r j :=
    Finset.sum_congr rfl fun _ _ ↦ Finset.sum_comm
  rw [hswap1, Finset.sum_comm]
  refine Finset.sum_congr rfl fun r _ ↦ ?_
  rw [Finset.mul_sum]
  exact Finset.sum_congr rfl fun x _ ↦ (Finset.mul_sum _ _ _).symm

/-- Under any Type-II channel-selection rule (`Definition 2`), the pre-cycle state transition
matrix `preCycleMat ch v` is row-stochastic (`Lemma 2`). -/
theorem IsTypeIIPolicy.isStochasticMatrix_preCycleMat {S : Type*} [Fintype S] [DecidableEq S]
    [Nonempty S] {M : ℕ} (ch : MarkovFadingChannel S M) {v : ℕ → (S → Fin M)}
    (hv : IsTypeIIPolicy ch v) :
    ProbabilityTheory.IsStochasticMatrix (preCycleMat ch v) := by
  obtain ⟨φ₀, _, hφ₀⟩ := hv 0
  obtain ⟨L, hL, ξ, hξ_pos, hnec⟩ := lemma_nec_pos ch ⟨v φ₀, hφ₀⟩
  have hwin : ∀ (t₁ : ℕ), succMatrix ch (v (t₁ + (L - 1))) ≠ 0 → ∀ r : S,
      ξ ≤ ∑ x ∈ Finset.range L, matSum (rowProjMat r * tildeXiMat ch (fun i ↦ v (t₁ + i)) x) := by
    intro t₁ hlast r
    let v' : ℕ → (S → Fin M) := fun i ↦ v (t₁ + i)
    obtain ⟨l, hl⟩ := hnec (fun idx ↦ v' idx.1) (v' (L - 1)) hlast r
    have hvExt : ∀ idx : Fin L,
        (if h : idx.1 < L - 1 then v' idx.1 else v' (L - 1)) = v' idx.1 := fun idx ↦ by
      by_cases h : idx.1 < L - 1
      · simp [h]
      · have heq : idx.1 = L - 1 := by omega
        simp [heq]
    have hmat_eq : rowProjMat r *
        wordProduct ch (fun j : Fin l.1 ↦
          if h : j.1 < L - 1 then v' j.1 else v' (L - 1)) *
        succMatrix ch (if h : l.1 < L - 1 then v' l.1 else v' (L - 1)) =
        rowProjMat r * tildeXiMat ch v' l.1 := by
      have hw : (fun j : Fin l.1 ↦ if h : j.1 < L - 1 then v' j.1 else v' (L - 1)) =
          fun j : Fin l.1 ↦ v' j.1 := funext fun j ↦ hvExt ⟨j.1, by omega⟩
      rw [hw, hvExt l, ← xiMat_eq_wordProduct, Matrix.mul_assoc, tildeXiMat_def]
    have hl' : ξ ≤ matSum (rowProjMat r * tildeXiMat ch v' l.1) := hl.trans_eq (by rw [hmat_eq])
    exact hl'.trans (Finset.single_le_sum
      (fun x _ ↦ matSum_rowProjMat_mul_nonneg r (tildeXiMat_nonneg ch v' x))
      (Finset.mem_range.mpr l.2))
  have hξ_le_one : ξ ≤ 1 := by
    obtain ⟨φ₁, hφ₁_gt, hφ₁_ne⟩ := hv L
    obtain ⟨r₀⟩ := ‹Nonempty S›
    have hlast₁ : succMatrix ch (v ((φ₁ - (L - 1)) + (L - 1))) ≠ 0 := by
      rwa [show (φ₁ - (L - 1)) + (L - 1) = φ₁ by omega]
    have h1 := hwin (φ₁ - (L - 1)) hlast₁ r₀
    have h2 := sum_range_tildeXiMat_add_xiMat ch (fun i ↦ v ((φ₁ - (L - 1)) + i)) r₀ L
    have hnn := matSum_rowProjMat_mul_nonneg r₀
      (xiMat_nonneg ch (fun i ↦ v ((φ₁ - (L - 1)) + i)) L)
    linarith
  rw [ProbabilityTheory.isStochasticMatrix_iff]
  refine ⟨preCycleMat_nonneg ch v, fun m ↦ ?_⟩
  let s : ℕ → ℝ := fun T ↦ matSum (rowProjMat m * xiMat ch v T)
  let f : ℕ → ℝ := fun j ↦ matSum (rowProjMat m * tildeXiMat ch v j)
  have hs_nn : ∀ T, 0 ≤ s T := fun T ↦ matSum_rowProjMat_mul_nonneg m (xiMat_nonneg ch v T)
  have hf_nn : ∀ j, 0 ≤ f j := fun j ↦ matSum_rowProjMat_mul_nonneg m (tildeXiMat_nonneg ch v j)
  have hs_anti : Antitone s := antitone_nat_of_succ_le fun T ↦ by
    have hT := sum_range_tildeXiMat_add_xiMat ch v m T
    have hT1 := sum_range_tildeXiMat_add_xiMat ch v m (T + 1)
    rw [Finset.sum_range_succ] at hT1
    linarith [hf_nn T]
  have hcontract : ∀ t : ℕ, ∃ t' : ℕ, s t' ≤ (1 - ξ) * s t := by
    intro t
    obtain ⟨φ', hφ'_gt, hφ'_ne⟩ := hv (t + L)
    let t₁ : ℕ := φ' - (L - 1)
    have ht_le : t ≤ t₁ := by omega
    have hlast : succMatrix ch (v (t₁ + (L - 1))) ≠ 0 := by
      rwa [show t₁ + (L - 1) = φ' by omega]
    have htel : (∑ l ∈ Finset.range L, f (t₁ + l)) + s (t₁ + L) = s t₁ := by
      have h1 := sum_range_tildeXiMat_add_xiMat ch v m t₁
      have h2 := sum_range_tildeXiMat_add_xiMat ch v m (t₁ + L)
      rw [Finset.sum_range_add] at h2
      linarith
    have hdrop : ξ * s t₁ ≤ ∑ l ∈ Finset.range L, f (t₁ + l) := by
      dsimp only [f]
      rw [matSum_rowProjMat_tildeXiMat_add]
      calc ξ * s t₁
          = ∑ r : S, xiMat ch v t₁ m r * ξ := by
            dsimp only [s]
            rw [matSum_rowProjMat_mul, mul_comm, Finset.sum_mul]
        _ ≤ ∑ r : S, xiMat ch v t₁ m r *
              ∑ l ∈ Finset.range L,
                matSum (rowProjMat r * tildeXiMat ch (fun i ↦ v (t₁ + i)) l) :=
            Finset.sum_le_sum fun r _ ↦
              mul_le_mul_of_nonneg_left (hwin t₁ hlast r) (xiMat_nonneg ch v t₁ m r)
    refine ⟨t₁ + L, ?_⟩
    have hst₁ : s (t₁ + L) ≤ (1 - ξ) * s t₁ := by linarith
    exact hst₁.trans (mul_le_mul_of_nonneg_left (hs_anti ht_le) (by linarith))
  have hpow : ∀ k : ℕ, ∃ T_k : ℕ, s T_k ≤ (1 - ξ) ^ k := by
    intro k
    induction k with
    | zero =>
      refine ⟨0, ?_⟩
      have h0 := sum_range_tildeXiMat_add_xiMat ch v m 0
      simp only [Finset.range_zero, Finset.sum_empty, zero_add] at h0
      dsimp only [s]
      linarith
    | succ k ih =>
      obtain ⟨T_k, hTk⟩ := ih
      obtain ⟨T', hT'⟩ := hcontract T_k
      refine ⟨T', hT'.trans ?_⟩
      rw [pow_succ']
      exact mul_le_mul_of_nonneg_left hTk (by linarith)
  have hs_zero : Filter.Tendsto s Filter.atTop (nhds 0) := by
    rw [Metric.tendsto_atTop]
    intro ε hε
    have hgeom := tendsto_pow_atTop_nhds_zero_of_lt_one (r := 1 - ξ) (by linarith) (by linarith)
    obtain ⟨k, hk⟩ := (Metric.tendsto_atTop.mp hgeom) ε hε
    obtain ⟨T_k, hTk⟩ := hpow k
    refine ⟨T_k, fun n hn ↦ ?_⟩
    have hnk : s n ≤ (1 - ξ) ^ k := (hs_anti hn).trans hTk
    have hk' := hk k le_rfl
    rw [Real.dist_eq, sub_zero, abs_of_nonneg (pow_nonneg (by linarith) k)] at hk'
    rw [Real.dist_eq, sub_zero, abs_of_nonneg (hs_nn n)]
    exact hnk.trans_lt hk'
  have hsum_tendsto : Filter.Tendsto (fun T : ℕ ↦ ∑ j ∈ Finset.range T, f j)
      Filter.atTop (nhds 1) := by
    have hsub : Filter.Tendsto (fun T : ℕ ↦ 1 - s T) Filter.atTop (nhds (1 - 0)) :=
      tendsto_const_nhds.sub hs_zero
    rw [sub_zero] at hsub
    refine hsub.congr fun T ↦ ?_
    have hT := sum_range_tildeXiMat_add_xiMat ch v m T
    dsimp only [f, s]
    linarith
  have htsum : ∑' k : ℕ, f k = 1 :=
    ((hasSum_iff_tendsto_nat_of_nonneg hf_nn 1).mpr hsum_tendsto).tsum_eq
  have hswap : ∑ j : S, preCycleMat ch v m j = ∑' k : ℕ, f k := by
    simp only [preCycleMat_apply, f, matSum_rowProjMat_mul]
    exact (Summable.tsum_finsetSum fun j _ ↦ summable_tildeXiMat_entry ch v m j).symm
  rw [hswap, htsum]

/-- Null-space characterization of stationary measures (`Lemma 2`, `draft_v1.tex` L583):
`β` is stationary for `G` (`β ᵥ* G = β`) if and only if `(1 - G)ᵀ *ᵥ β = 0`. -/
theorem isStationaryMeasure_iff_sub_one_transpose_mulVec_eq_zero
    {S : Type*} [Fintype S] [DecidableEq S] (G : Matrix S S ℝ) (β : S → ℝ) :
    ProbabilityTheory.IsStationaryMeasure G β ↔ (1 - G)ᵀ *ᵥ β = 0 := by
  rw [ProbabilityTheory.isStationaryMeasure_iff]
  constructor
  · intro h
    ext j
    have hj := congrFun h j
    simp only [Matrix.mulVec, Matrix.vecMul, dotProduct, Matrix.transpose_apply,
      Matrix.sub_apply, Matrix.one_apply, Pi.zero_apply] at hj ⊢
    have h1 : ∑ i : S, (if i = j then (1 : ℝ) else 0) * β i = β j := by simp
    have h2 : ∑ i : S, ((if i = j then (1 : ℝ) else 0) - G i j) * β i =
        (∑ i : S, (if i = j then (1 : ℝ) else 0) * β i) - ∑ i : S, β i * G i j := by
      rw [← Finset.sum_sub_distrib]
      exact Finset.sum_congr rfl fun i _ ↦ by ring
    linarith
  · intro h
    ext j
    have hj := congrFun h j
    simp only [Matrix.mulVec, Matrix.vecMul, dotProduct, Matrix.transpose_apply,
      Matrix.sub_apply, Matrix.one_apply, Pi.zero_apply] at hj ⊢
    have h1 : ∑ i : S, (if i = j then (1 : ℝ) else 0) * β i = β j := by simp
    have h2 : ∑ i : S, ((if i = j then (1 : ℝ) else 0) - G i j) * β i =
        (∑ i : S, (if i = j then (1 : ℝ) else 0) * β i) - ∑ i : S, β i * G i j := by
      rw [← Finset.sum_sub_distrib]
      exact Finset.sum_congr rfl fun i _ ↦ by ring
    linarith

/-- Sharp unichain repair of **Lemma 2** ( `draft_v1.tex` L562–584)**: whenever the
pre-cycle transition matrix $\mathbf{G} = \mathtt{preCycleMat}\;\mathtt{ch}\;\mathtt{v}$ is
unichain (`hU`), its restriction $\mathbf{G}'$ to the unique closed communicating class
`hU.uniqueClosedClass` is irreducible and row-stochastic, $\mathbf{G}$ admits a unique stationary
probability distribution `hU.stationary` (equivalently in $\ker((\mathbf{I} - \mathbf{G})^\top)$),
and `hU.stationary` is strictly positive precisely on `hU.uniqueClosedClass`. -/
theorem lemma_G_unichain_repaired {S : Type*} [Fintype S] [DecidableEq S] {M : ℕ}
    (ch : MarkovFadingChannel S M) (v : ℕ → (S → Fin M))
    (hU : (preCycleMat ch v).IsUnichain) [Fintype hU.uniqueClosedClass] :
    (Matrix.submatrixClass (preCycleMat ch v) hU.uniqueClosedClass).IsIrreducible ∧
      ProbabilityTheory.IsStochasticMatrix
        (Matrix.submatrixClass (preCycleMat ch v) hU.uniqueClosedClass) ∧
      (∃! β : S → ℝ, ProbabilityTheory.IsProbDist β ∧
        ProbabilityTheory.IsStationaryMeasure (preCycleMat ch v) β) ∧
      (∀ j : S, 0 < hU.stationary j ↔ j ∈ hU.uniqueClosedClass) := by
  let G := preCycleMat ch v
  let C := hU.uniqueClosedClass
  obtain ⟨⟨y, hyC⟩, hclosed⟩ := hU.uniqueClosedClass_spec
  have hyC' : C = {z : S | (∃ m : ℕ, 0 < (G ^ m) y z) ∧ (∃ n : ℕ, 0 < (G ^ n) z y)} := hyC
  have hG_stoch : ProbabilityTheory.IsStochasticMatrix G := hU.isStochasticMatrix
  have hy_mem : y ∈ C := by
    rw [hyC']
    exact ⟨⟨0, by simp⟩, ⟨0, by simp⟩⟩
  have hex_step : ∃ z : S, 0 < G y z := by
    by_contra! hall
    have hzero : ∑ z : S, G y z = 0 :=
      Finset.sum_eq_zero fun z _ ↦ le_antisymm (hall z) (hG_stoch.nonneg y z)
    linarith [hG_stoch.row_sum y]
  obtain ⟨z, hyz⟩ := hex_step
  have hz_mem : z ∈ C := by
    by_contra hz
    exact hyz.ne' (hclosed y hy_mem z hz)
  have hz_spec := hz_mem
  rw [hyC'] at hz_spec
  obtain ⟨_, ⟨n, hzy⟩⟩ := hz_spec
  have hyy : Matrix.HasAccess G y y := by
    refine ⟨n + 1, by omega, ?_⟩
    rw [pow_succ', Matrix.mul_apply]
    exact lt_of_lt_of_le (mul_pos hyz hzy) (Finset.single_le_sum
      (fun w _ ↦ mul_nonneg (hG_stoch.nonneg y w) (pow_apply_nonneg hG_stoch.nonneg n w y))
      (Finset.mem_univ z))
  have hC_eq : C = Matrix.communicatingClass G y := by
    ext w
    rw [hyC', Set.mem_ofPred_eq, Matrix.mem_communicatingClass_iff]
    refine ⟨fun ⟨⟨m, hm⟩, ⟨k, hk⟩⟩ ↦ ⟨?_, ?_⟩,
      fun ⟨⟨m, _, hm⟩, ⟨k, _, hk⟩⟩ ↦ ⟨⟨m, hm⟩, ⟨k, hk⟩⟩⟩
    · rcases Nat.eq_zero_or_pos m with rfl | hm_pos
      · have hwy : y = w := by
          by_contra hne
          simp [hne] at hm
        exact hwy ▸ hyy
      · exact ⟨m, hm_pos, hm⟩
    · rcases Nat.eq_zero_or_pos k with rfl | hk_pos
      · have hwy : w = y := by
          by_contra hne
          simp [hne] at hk
        exact hwy ▸ hyy
      · exact ⟨k, hk_pos, hk⟩
  have hComm : Matrix.IsCommunicatingClass G C :=
    hC_eq ▸ Matrix.isCommunicatingClass_communicatingClass hG_stoch.nonneg hyy
  refine ⟨Matrix.isIrreducible_submatrixClass hG_stoch.nonneg hComm, ?_,
    (Matrix.isUnichain_iff_existsUnique_stationary hG_stoch).mp hU,
    hU.stationary_pos_iff_mem_uniqueClosedClass⟩
  rw [ProbabilityTheory.isStochasticMatrix_iff]
  refine ⟨fun x w ↦ hG_stoch.nonneg x.1 w.1, fun x ↦ ?_⟩
  have hmap : ∑ w : C, Matrix.submatrixClass G C x w =
      ∑ w ∈ (Finset.univ : Finset C).map ⟨Subtype.val, Subtype.coe_injective⟩, G x.1 w := by
    rw [Finset.sum_map]
    rfl
  rw [hmap, Finset.sum_subset (Finset.subset_univ _)]
  · exact hG_stoch.row_sum x.1
  · intro w _ hw
    exact hclosed x.1 x.2 w fun hwC ↦
      hw (Finset.mem_map.mpr ⟨⟨w, hwC⟩, Finset.mem_univ _, rfl⟩)

/-- **Remark 2 (`draft_v1.tex` L585–587)**: any channel state `j : S` whose column in
`preCycleMat ch v` vanishes (`∀ i, preCycleMat ch v i j = 0`, i.e., `j` cannot be entered as a
post-success pre-cycle state) carries zero weight under every stationary measure of
`preCycleMat ch v`, and when `(preCycleMat ch v).IsUnichain` holds, `j` lies outside
`hU.uniqueClosedClass` with `hU.stationary j = 0`. -/
theorem remark_2_preCycleMat_zero_col {S : Type*} [Fintype S] [DecidableEq S] {M : ℕ}
    (ch : MarkovFadingChannel S M) (v : ℕ → (S → Fin M)) {j : S}
    (hcol : ∀ i : S, preCycleMat ch v i j = 0) :
    (∀ β : S → ℝ, ProbabilityTheory.IsStationaryMeasure (preCycleMat ch v) β → β j = 0) ∧
      ∀ hU : (preCycleMat ch v).IsUnichain,
        j ∉ hU.uniqueClosedClass ∧ hU.stationary j = 0 := by
  have hstat_zero : ∀ β : S → ℝ,
      ProbabilityTheory.IsStationaryMeasure (preCycleMat ch v) β → β j = 0 := by
    intro β hβ
    have hj := congrFun ((ProbabilityTheory.isStationaryMeasure_iff _ _).mp hβ) j
    simp only [Matrix.vecMul, dotProduct, hcol, mul_zero, Finset.sum_const_zero] at hj
    exact hj.symm
  refine ⟨hstat_zero, fun hU ↦ ?_⟩
  have hj0 : hU.stationary j = 0 := hstat_zero hU.stationary hU.isStationaryMeasure_stationary
  refine ⟨fun hj_mem ↦ ?_, hj0⟩
  linarith [(hU.stationary_pos_iff_mem_uniqueClosedClass j).mpr hj_mem]

end CycleMatricesAndPolicies

section CycleRenewalCost

/-- Expected cycle length $\mathsf{E}[T] = \sum_{k=0}^\infty (k + 1)\,p(k)$ in `ℝ≥0∞` for a
distribution `pdist` on cycle lengths $T = k + 1 \ge 1$ (`Eq. (36)`). -/
noncomputable def avgCycleLen (pdist : ℕ → ℝ≥0∞) : ℝ≥0∞ :=
  ∑' k : ℕ, ((k + 1 : ℕ) : ℝ≥0∞) * pdist k

lemma avgCycleLen_def (pdist : ℕ → ℝ≥0∞) :
    avgCycleLen pdist = ∑' k : ℕ, ((k + 1 : ℕ) : ℝ≥0∞) * pdist k := by rfl

/-- Expected cumulative cycle MSE $\mathsf{E}[C] = \sum_{k=0}^\infty g(k + 1)\,p(k)$ in `ℝ≥0∞`
(`Eq. (37)`). -/
noncomputable def avgCycleCost {l r : Type*} [Fintype l]
    (p : DiscreteLTI l r) (pdist : ℕ → ℝ≥0∞) : ℝ≥0∞ :=
  ∑' k : ℕ, ENNReal.ofReal (cycleCost p (k + 1)) * pdist k

lemma avgCycleCost_def {l r : Type*} [Fintype l]
    (p : DiscreteLTI l r) (pdist : ℕ → ℝ≥0∞) :
    avgCycleCost p pdist = ∑' k : ℕ, ENNReal.ofReal (cycleCost p (k + 1)) * pdist k := by rfl

/-- Any probability distribution supported on positive cycle lengths $k + 1 \ge 1$ has expected
cycle length at least `1`. -/
theorem one_le_avgCycleLen {pdist : ℕ → ℝ≥0∞} (hsum : (∑' k : ℕ, pdist k) = 1) :
    1 ≤ avgCycleLen pdist := by
  rw [avgCycleLen_def, ← hsum]
  refine tsum_le_tsum fun k ↦ ?_
  have h1 : (1 : ℝ≥0∞) ≤ ((k + 1 : ℕ) : ℝ≥0∞) := by
    exact_mod_cast (by omega : 1 ≤ k + 1)
  simpa using mul_le_mul_left h1 (pdist k)

/-- Finiteness of the expected cycle cost implies finiteness of the expected cycle length
(`Lemma 3`). -/
theorem avgCycleLen_lt_top_of_avgCycleCost_lt_top {l r : Type*} [Fintype l] [Nonempty l]
    (p : DiscreteLTI l r) {pdist : ℕ → ℝ≥0∞} (hC : avgCycleCost p pdist < ⊤) :
    avgCycleLen pdist < ⊤ := by
  have hW_pos : 0 < p.covW.trace :=
    Finset.sum_pos (fun _ _ ↦ p.cov_w_pos_def.diag_pos) Finset.univ_nonempty
  have hcost_ge : ∀ k : ℕ,
      ENNReal.ofReal p.covW.trace * ((k + 1 : ℕ) : ℝ≥0∞) ≤
        ENNReal.ofReal (cycleCost p (k + 1)) := by
    intro k
    have hreal : p.covW.trace * ((k + 1 : ℕ) : ℝ) ≤ cycleCost p (k + 1) := by
      rw [cycleCost_def]
      calc p.covW.trace * ((k + 1 : ℕ) : ℝ)
          = ∑ _j ∈ Finset.Icc 1 (k + 1), p.covW.trace := by
            simp [Nat.card_Icc, mul_comm]
        _ ≤ ∑ j ∈ Finset.Icc 1 (k + 1), traceErr p j := by
            refine Finset.sum_le_sum fun j hj ↦ ?_
            exact trace_covW_le_traceErr p (Finset.mem_Icc.mp hj).1
    calc ENNReal.ofReal p.covW.trace * ((k + 1 : ℕ) : ℝ≥0∞)
        = ENNReal.ofReal (p.covW.trace * ((k + 1 : ℕ) : ℝ)) := by
          rw [ENNReal.ofReal_mul hW_pos.le, ENNReal.ofReal_natCast]
      _ ≤ ENNReal.ofReal (cycleCost p (k + 1)) := ENNReal.ofReal_le_ofReal hreal
  have hmul_le : ENNReal.ofReal p.covW.trace * avgCycleLen pdist ≤ avgCycleCost p pdist := by
    rw [avgCycleLen_def, avgCycleCost_def, ← ENNReal.tsum_mul_left]
    refine tsum_le_tsum fun k ↦ ?_
    calc ENNReal.ofReal p.covW.trace * (((k + 1 : ℕ) : ℝ≥0∞) * pdist k)
        = (ENNReal.ofReal p.covW.trace * ((k + 1 : ℕ) : ℝ≥0∞)) * pdist k := by ring
      _ ≤ ENNReal.ofReal (cycleCost p (k + 1)) * pdist k :=
          mul_le_mul_left (hcost_ge k) (pdist k)
  have hmul_lt : ENNReal.ofReal p.covW.trace * avgCycleLen pdist < ⊤ :=
    lt_of_le_of_lt hmul_le hC
  have hW_ne_zero : ENNReal.ofReal p.covW.trace ≠ 0 :=
    (ENNReal.ofReal_pos.mpr hW_pos).ne'
  rw [ENNReal.mul_lt_top_iff] at hmul_lt
  rcases hmul_lt with ⟨_, hT⟩ | hzero | hT
  · exact hT
  · exact absurd hzero hW_ne_zero
  · rw [hT]
    exact ENNReal.zero_lt_top

/-- Infinite expected cycle length forces infinite expected cycle cost (`Lemma 3`,
contrapositive of `avgCycleLen_lt_top_of_avgCycleCost_lt_top`). -/
theorem avgCycleCost_eq_top_of_avgCycleLen_eq_top {l r : Type*} [Fintype l] [Nonempty l]
    (p : DiscreteLTI l r) {pdist : ℕ → ℝ≥0∞} (hT : avgCycleLen pdist = ⊤) :
    avgCycleCost p pdist = ⊤ := by
  by_contra hne
  exact (avgCycleLen_lt_top_of_avgCycleCost_lt_top p (lt_top_iff_ne_top.mpr hne)).ne hT

/-- Renewal-reward cycle equivalence under finite mean cycle length (`Lemma 3`,
`draft_v1.tex` L631–634): for any cycle-length probability distribution `pdist` with finite
expected cycle length `hT : avgCycleLen pdist < ⊤`, the ensemble ratio
$\mathsf{E}[C]/\mathsf{E}[T]$ is finite if and only if $\mathsf{E}[C] < \infty$.
(When `avgCycleLen pdist = ⊤` and $\rho(\mathbf{A}) < 1$, `avgCycleCost p pdist = ⊤` while the
long-run renewal cost rate remains bounded; see `cycleRenewalRatio_lt_top_of_perronRoot_lt_one`
and `lemma_C_only_of_one_lt_perronRoot`.) -/
theorem lemma_C_only {l r : Type*} [Fintype l]
    (p : DiscreteLTI l r) {pdist : ℕ → ℝ≥0∞} (hsum : (∑' k : ℕ, pdist k) = 1)
    (hT : avgCycleLen pdist < ⊤) :
    avgCycleCost p pdist / avgCycleLen pdist < ⊤ ↔ avgCycleCost p pdist < ⊤ := by
  have hT_ge : 1 ≤ avgCycleLen pdist := one_le_avgCycleLen hsum
  have hT_ne_zero : avgCycleLen pdist ≠ 0 := (lt_of_lt_of_le zero_lt_one hT_ge).ne'
  constructor
  · intro hdiv
    have hmul : (avgCycleCost p pdist / avgCycleLen pdist) * avgCycleLen pdist < ⊤ :=
      ENNReal.mul_lt_top hdiv hT
    rwa [ENNReal.div_mul_cancel hT_ne_zero hT.ne] at hmul
  · intro hC
    exact ENNReal.div_lt_top hC.ne hT_ne_zero

/-- Truncated renewal-reward cost rate
$J_{\mathrm{ren}} = \limsup_{K \to \infty}
\frac{\sum_{k < K} g(k + 1)\,p(k)}{\sum_{k < K} (k + 1)\,p(k)}$ in `ℝ≥0∞`, coinciding with
`avgCycleCost p pdist / avgCycleLen pdist` whenever `avgCycleLen pdist < ⊤` while avoiding the
`⊤ / ⊤ = 0` division convention of `ℝ≥0∞` when `avgCycleLen pdist = ⊤` (`Eq. (32)`,
`Lemma 3`). -/
noncomputable def cycleRenewalRatio {l r : Type*} [Fintype l]
    (p : DiscreteLTI l r) (pdist : ℕ → ℝ≥0∞) : ℝ≥0∞ :=
  Filter.limsup
    (fun K : ℕ ↦
      (∑ k ∈ Finset.range K, ENNReal.ofReal (cycleCost p (k + 1)) * pdist k) /
        (∑ k ∈ Finset.range K, ((k + 1 : ℕ) : ℝ≥0∞) * pdist k))
    Filter.atTop

lemma cycleRenewalRatio_def {l r : Type*} [Fintype l]
    (p : DiscreteLTI l r) (pdist : ℕ → ℝ≥0∞) :
    cycleRenewalRatio p pdist = Filter.limsup
      (fun K : ℕ ↦
        (∑ k ∈ Finset.range K, ENNReal.ofReal (cycleCost p (k + 1)) * pdist k) /
          (∑ k ∈ Finset.range K, ((k + 1 : ℕ) : ℝ≥0∞) * pdist k))
      Filter.atTop := by rfl

/-- Whenever `avgCycleLen pdist < ⊤`, `cycleRenewalRatio p pdist` coincides with
`avgCycleCost p pdist / avgCycleLen pdist`. -/
theorem cycleRenewalRatio_eq_div_of_avgCycleLen_lt_top {l r : Type*} [Fintype l]
    (p : DiscreteLTI l r) {pdist : ℕ → ℝ≥0∞} (hsum : (∑' k : ℕ, pdist k) = 1)
    (hT : avgCycleLen pdist < ⊤) :
    cycleRenewalRatio p pdist = avgCycleCost p pdist / avgCycleLen pdist := by
  have hT_ne_zero : avgCycleLen pdist ≠ 0 :=
    (lt_of_lt_of_le zero_lt_one (one_le_avgCycleLen hsum)).ne'
  have hnum : Filter.Tendsto
      (fun K : ℕ ↦ ∑ k ∈ Finset.range K, ENNReal.ofReal (cycleCost p (k + 1)) * pdist k)
      Filter.atTop (nhds (avgCycleCost p pdist)) :=
    ENNReal.tendsto_nat_tsum _
  have hden : Filter.Tendsto
      (fun K : ℕ ↦ ∑ k ∈ Finset.range K, ((k + 1 : ℕ) : ℝ≥0∞) * pdist k)
      Filter.atTop (nhds (avgCycleLen pdist)) :=
    ENNReal.tendsto_nat_tsum _
  have hinv_ne_top : (avgCycleLen pdist)⁻¹ ≠ ⊤ := ENNReal.inv_ne_top.mpr hT_ne_zero
  have hinv_ne_zero : (avgCycleLen pdist)⁻¹ ≠ 0 := ENNReal.inv_ne_zero.mpr hT.ne
  have hlim : Filter.Tendsto
      (fun K : ℕ ↦
        (∑ k ∈ Finset.range K, ENNReal.ofReal (cycleCost p (k + 1)) * pdist k) /
          (∑ k ∈ Finset.range K, ((k + 1 : ℕ) : ℝ≥0∞) * pdist k))
      Filter.atTop (nhds (avgCycleCost p pdist / avgCycleLen pdist)) := by
    simp only [div_eq_mul_inv]
    exact ENNReal.Tendsto.mul hnum (Or.inr hinv_ne_top) hden.inv (Or.inl hinv_ne_zero)
  rw [cycleRenewalRatio_def]
  exact hlim.limsup_eq

/-- For a stable process ($\rho(\mathbf{A}) < 1$), `cycleRenewalRatio p pdist < ⊤` holds for every
probability distribution `pdist`, even when `avgCycleLen pdist = ⊤` (in which case
`avgCycleCost p pdist = ⊤`). -/
theorem cycleRenewalRatio_lt_top_of_perronRoot_lt_one {l r : Type*} [Fintype l]
    (p : DiscreteLTI l r) {pdist : ℕ → ℝ≥0∞} (hsum : (∑' k : ℕ, pdist k) = 1)
    (hlt : Matrix.perronRoot p.matA < 1) :
    cycleRenewalRatio p pdist < ⊤ := by
  obtain ⟨B, hB_nn, hB⟩ := traceErr_uniform_bound_of_perronRoot_lt_one p hlt
  have hp_lt_top : ∀ k : ℕ, pdist k < ⊤ := fun k ↦
    lt_of_le_of_lt (le_tsum pdist k) (hsum ▸ ENNReal.one_lt_top)
  have hstep : ∀ K : ℕ,
      (∑ k ∈ Finset.range K, ENNReal.ofReal (cycleCost p (k + 1)) * pdist k) /
        (∑ k ∈ Finset.range K, ((k + 1 : ℕ) : ℝ≥0∞) * pdist k) ≤ ENNReal.ofReal B := by
    intro K
    let D : ℝ≥0∞ := ∑ k ∈ Finset.range K, ((k + 1 : ℕ) : ℝ≥0∞) * pdist k
    have hD_lt_top : D < ⊤ := ENNReal.sum_lt_top.mpr fun k _ ↦
      ENNReal.mul_lt_top (ENNReal.natCast_ne_top (k + 1)).lt_top (hp_lt_top k)
    have hN_le : (∑ k ∈ Finset.range K, ENNReal.ofReal (cycleCost p (k + 1)) * pdist k) ≤
        ENNReal.ofReal B * D := by
      dsimp only [D]
      rw [Finset.mul_sum]
      refine Finset.sum_le_sum fun k _ ↦ ?_
      have hreal : cycleCost p (k + 1) ≤ B * ((k + 1 : ℕ) : ℝ) := by
        rw [cycleCost_def]
        calc ∑ j ∈ Finset.Icc 1 (k + 1), traceErr p j
            ≤ ∑ _j ∈ Finset.Icc 1 (k + 1), B := Finset.sum_le_sum fun j _ ↦ hB j
          _ = B * ((k + 1 : ℕ) : ℝ) := by simp [Nat.card_Icc, mul_comm]
      calc ENNReal.ofReal (cycleCost p (k + 1)) * pdist k
          ≤ ENNReal.ofReal (B * ((k + 1 : ℕ) : ℝ)) * pdist k :=
            mul_le_mul_left (ENNReal.ofReal_le_ofReal hreal) (pdist k)
        _ = ENNReal.ofReal B * (((k + 1 : ℕ) : ℝ≥0∞) * pdist k) := by
            rw [ENNReal.ofReal_mul hB_nn, ENNReal.ofReal_natCast, mul_assoc]
    by_cases hD0 : D = 0
    · have hN0 : (∑ k ∈ Finset.range K, ENNReal.ofReal (cycleCost p (k + 1)) * pdist k) = 0 :=
        le_antisymm (hN_le.trans_eq (by rw [hD0, mul_zero])) zero_le
      change (∑ k ∈ Finset.range K, ENNReal.ofReal (cycleCost p (k + 1)) * pdist k) / D ≤ _
      simp [hN0, hD0]
    · exact (ENNReal.div_le_iff_le_mul (Or.inl hD0) (Or.inl hD_lt_top.ne)).mpr hN_le
  rw [cycleRenewalRatio_def]
  have hle : Filter.limsup
      (fun K : ℕ ↦
        (∑ k ∈ Finset.range K, ENNReal.ofReal (cycleCost p (k + 1)) * pdist k) /
          (∑ k ∈ Finset.range K, ((k + 1 : ℕ) : ℝ≥0∞) * pdist k))
      Filter.atTop ≤ ENNReal.ofReal B := by
    calc _ ≤ Filter.limsup (fun _ : ℕ ↦ ENNReal.ofReal B) Filter.atTop :=
          Filter.limsup_le_limsup (Filter.Eventually.of_forall hstep)
      _ = ENNReal.ofReal B := Filter.limsup_const _
  exact lt_of_le_of_lt hle ENNReal.ofReal_lt_top

private lemma two_mul_sum_icc_cast (T : ℕ) :
    2 * ∑ j ∈ Finset.Icc 1 T, (j : ℝ) = (T : ℝ) * ((T : ℝ) + 1) := by
  induction T with
  | zero => simp
  | succ T ih =>
    have hsplit : Finset.Icc 1 (T + 1) = insert (T + 1) (Finset.Icc 1 T) := by
      ext x
      simp only [Finset.mem_Icc, Finset.mem_insert]
      omega
    have hnotmem : T + 1 ∉ Finset.Icc 1 T := by simp
    rw [hsplit, Finset.sum_insert hnotmem, mul_add, ih]
    push_cast
    ring

/-- Unconditional renewal-reward equivalence for marginally unstable or strictly unstable processes
($1 \le \rho(\mathbf{A})$, `Lemma 3`): without assuming `avgCycleLen pdist < ⊤`,
`cycleRenewalRatio p pdist < ⊤` holds if and only if `avgCycleCost p pdist < ⊤`. -/
theorem lemma_C_only_of_one_le_perronRoot {l r : Type*} [Fintype l] [Nonempty l]
    (p : DiscreteLTI l r) {pdist : ℕ → ℝ≥0∞} (hsum : (∑' k : ℕ, pdist k) = 1)
    (hρ : 1 ≤ Matrix.perronRoot p.matA) :
    cycleRenewalRatio p pdist < ⊤ ↔ avgCycleCost p pdist < ⊤ := by
  by_cases hT : avgCycleLen pdist < ⊤
  · rw [cycleRenewalRatio_eq_div_of_avgCycleLen_lt_top p hsum hT]
    exact lemma_C_only p hsum hT
  · have hT_top : avgCycleLen pdist = ⊤ := eq_top_iff.mpr (le_of_not_gt hT)
    have hC_top : avgCycleCost p pdist = ⊤ := avgCycleCost_eq_top_of_avgCycleLen_eq_top p hT_top
    suffices hJ_top : cycleRenewalRatio p pdist = ⊤ by simp [hJ_top, hC_top]
    obtain ⟨η, hη_pos, hη⟩ := lemma_c_lower_sum p
    have hcost_quad : ∀ k : ℕ, (η / 2) * ((k + 1 : ℕ) : ℝ) ^ 2 ≤ cycleCost p (k + 1) := by
      intro k
      have htr_lin : ∀ j : ℕ, η * (j : ℝ) ≤ traceErr p j := fun j ↦ by
        have h1 : (j : ℝ) ≤ ∑ m ∈ Finset.range j, Matrix.perronRoot p.matA ^ (2 * m) := by
          calc (j : ℝ) = ∑ _m ∈ Finset.range j, (1 : ℝ) := by simp
            _ ≤ ∑ m ∈ Finset.range j, Matrix.perronRoot p.matA ^ (2 * m) :=
                Finset.sum_le_sum fun m _ ↦ one_le_pow₀ hρ
        exact (mul_le_mul_of_nonneg_left h1 hη_pos.le).trans (hη j)
      rw [cycleCost_def]
      have hsum_ge : η * ∑ j ∈ Finset.Icc 1 (k + 1), (j : ℝ) ≤
          ∑ j ∈ Finset.Icc 1 (k + 1), traceErr p j := by
        rw [Finset.mul_sum]
        exact Finset.sum_le_sum fun j _ ↦ htr_lin j
      have hid := two_mul_sum_icc_cast (k + 1)
      nlinarith
    have hp_lt_top : ∀ k : ℕ, pdist k < ⊤ := fun k ↦
      lt_of_le_of_lt (le_tsum pdist k) (hsum ▸ ENNReal.one_lt_top)
    rw [cycleRenewalRatio_def, eq_top_iff]
    refine le_of_forall_lt fun a ha ↦ ?_
    obtain ⟨r, hr_lt⟩ := exists_gt a.toReal
    let C : ℝ := max r 0 + 1
    have hC_pos : 0 < C := by dsimp only [C]; positivity
    have ha_lt_C : a < ENNReal.ofReal C := by
      calc a = ENNReal.ofReal a.toReal := (ENNReal.ofReal_toReal (ne_top_of_lt ha)).symm
        _ < ENNReal.ofReal C :=
          (ENNReal.ofReal_lt_ofReal_iff hC_pos).mpr (by dsimp only [C]; linarith [le_max_left r 0])
    obtain ⟨K₀, hK₀⟩ := exists_nat_ge (4 * C / η)
    let S₀ : ℝ≥0∞ := ∑ k ∈ Finset.range K₀, ((k + 1 : ℕ) : ℝ≥0∞) * pdist k
    have hS₀_lt_top : S₀ < ⊤ := ENNReal.sum_lt_top.mpr fun k _ ↦
      ENNReal.mul_lt_top (ENNReal.natCast_ne_top (k + 1)).lt_top (hp_lt_top k)
    have hden_top : Filter.Tendsto
        (fun K : ℕ ↦ ∑ k ∈ Finset.range K, ((k + 1 : ℕ) : ℝ≥0∞) * pdist k)
        Filter.atTop (nhds ⊤) := by
      have hlim := ENNReal.tendsto_nat_tsum fun k : ℕ ↦ ((k + 1 : ℕ) : ℝ≥0∞) * pdist k
      rwa [← avgCycleLen_def, hT_top] at hlim
    have hev_den : ∀ᶠ K in Filter.atTop,
        2 * S₀ + 1 ≤ ∑ k ∈ Finset.range K, ((k + 1 : ℕ) : ℝ≥0∞) * pdist k := by
      have hlt_top : 2 * S₀ + 1 < ⊤ :=
        ENNReal.add_lt_top.mpr ⟨ENNReal.mul_lt_top (by norm_num) hS₀_lt_top, ENNReal.one_lt_top⟩
      exact (hden_top.eventually (Ioi_mem_nhds hlt_top)).mono fun _ h ↦ h.le
    obtain ⟨K₁, hK₁⟩ := Filter.eventually_atTop.mp hev_den
    have hev_ratio : ∀ᶠ K in Filter.atTop,
        ENNReal.ofReal C ≤
          (∑ k ∈ Finset.range K, ENNReal.ofReal (cycleCost p (k + 1)) * pdist k) /
            (∑ k ∈ Finset.range K, ((k + 1 : ℕ) : ℝ≥0∞) * pdist k) := by
      rw [Filter.eventually_atTop]
      refine ⟨max K₀ K₁, fun K hK ↦ ?_⟩
      have hK₀_le : K₀ ≤ K := (le_max_left K₀ K₁).trans hK
      let D : ℝ≥0∞ := ∑ k ∈ Finset.range K, ((k + 1 : ℕ) : ℝ≥0∞) * pdist k
      let tailD : ℝ≥0∞ := ∑ k ∈ Finset.Ico K₀ K, ((k + 1 : ℕ) : ℝ≥0∞) * pdist k
      have hD_ge : 2 * S₀ + 1 ≤ D := hK₁ K ((le_max_right K₀ K₁).trans hK)
      have hD_ne_zero : D ≠ 0 := by
        have h1 : (1 : ℝ≥0∞) ≤ D := (le_add_self).trans hD_ge
        exact (lt_of_lt_of_le zero_lt_one h1).ne'
      have hD_lt_top : D < ⊤ := ENNReal.sum_lt_top.mpr fun k _ ↦
        ENNReal.mul_lt_top (ENNReal.natCast_ne_top (k + 1)).lt_top (hp_lt_top k)
      have hD_split : D = S₀ + tailD := by
        dsimp only [D, S₀, tailD]
        exact (Finset.sum_range_add_sum_Ico _ hK₀_le).symm
      have htail_lt_top : tailD < ⊤ :=
        lt_of_le_of_lt (by rw [hD_split]; exact le_add_self) hD_lt_top
      have hD_le_two_tail : D ≤ 2 * tailD := by
        have htoReal : D.toReal ≤ 2 * tailD.toReal := by
          have h1 : (2 * S₀ + 1).toReal ≤ D.toReal :=
            ENNReal.toReal_mono hD_lt_top.ne hD_ge
          have hadd1 : (2 * S₀ + 1).toReal = 2 * S₀.toReal + 1 := by
            rw [ENNReal.toReal_add (ENNReal.mul_ne_top (by norm_num) hS₀_lt_top.ne)
              ENNReal.one_ne_top, ENNReal.toReal_mul, ENNReal.toReal_ofNat, ENNReal.toReal_one]
          have hadd2 : D.toReal = S₀.toReal + tailD.toReal := by
            rw [hD_split, ENNReal.toReal_add hS₀_lt_top.ne htail_lt_top.ne]
          linarith
        have h2t_ne_top : 2 * tailD ≠ ⊤ := ENNReal.mul_ne_top (by norm_num) htail_lt_top.ne
        rw [← ENNReal.ofReal_toReal hD_lt_top.ne, ← ENNReal.ofReal_toReal h2t_ne_top,
          ENNReal.toReal_mul, ENNReal.toReal_ofNat]
        exact ENNReal.ofReal_le_ofReal htoReal
      have hN_ge : ENNReal.ofReal (2 * C) * tailD ≤
          ∑ k ∈ Finset.range K, ENNReal.ofReal (cycleCost p (k + 1)) * pdist k := by
        calc ENNReal.ofReal (2 * C) * tailD
            = ∑ k ∈ Finset.Ico K₀ K,
                ENNReal.ofReal (2 * C) * (((k + 1 : ℕ) : ℝ≥0∞) * pdist k) := by
              dsimp only [tailD]; rw [Finset.mul_sum]
          _ ≤ ∑ k ∈ Finset.Ico K₀ K, ENNReal.ofReal (cycleCost p (k + 1)) * pdist k := by
              refine Finset.sum_le_sum fun k hk ↦ ?_
              have hk_ge : K₀ ≤ k := (Finset.mem_Ico.mp hk).1
              have hreal : (2 * C) * ((k + 1 : ℕ) : ℝ) ≤ cycleCost p (k + 1) := by
                have hk_cast : (K₀ : ℝ) ≤ ((k + 1 : ℕ) : ℝ) := by exact_mod_cast (by omega)
                have h4C : 4 * C ≤ (K₀ : ℝ) * η := (div_le_iff₀ hη_pos).mp hK₀
                have h4Ck : 2 * C ≤ (η / 2) * ((k + 1 : ℕ) : ℝ) := by nlinarith
                have hpos_k : (0 : ℝ) ≤ ((k + 1 : ℕ) : ℝ) := Nat.cast_nonneg _
                have hmul := mul_le_mul_of_nonneg_right h4Ck hpos_k
                nlinarith [hcost_quad k]
              calc ENNReal.ofReal (2 * C) * (((k + 1 : ℕ) : ℝ≥0∞) * pdist k)
                  = ENNReal.ofReal ((2 * C) * ((k + 1 : ℕ) : ℝ)) * pdist k := by
                    rw [← mul_assoc, ← ENNReal.ofReal_natCast (k + 1),
                      ← ENNReal.ofReal_mul (by positivity)]
                _ ≤ ENNReal.ofReal (cycleCost p (k + 1)) * pdist k :=
                    mul_le_mul_left (ENNReal.ofReal_le_ofReal hreal) (pdist k)
          _ ≤ ∑ k ∈ Finset.range K, ENNReal.ofReal (cycleCost p (k + 1)) * pdist k :=
              Finset.sum_le_sum_of_subset fun k hk ↦
                Finset.mem_range.mpr (Finset.mem_Ico.mp hk).2
      rw [ENNReal.le_div_iff_mul_le (Or.inl hD_ne_zero) (Or.inl hD_lt_top.ne)]
      calc ENNReal.ofReal C * D
          ≤ ENNReal.ofReal C * (2 * tailD) := mul_le_mul_right hD_le_two_tail _
        _ = ENNReal.ofReal (2 * C) * tailD := by
            rw [ENNReal.ofReal_mul (by norm_num), ENNReal.ofReal_ofNat]
            ring
        _ ≤ ∑ k ∈ Finset.range K, ENNReal.ofReal (cycleCost p (k + 1)) * pdist k := hN_ge
    exact ha_lt_C.trans_le (Filter.le_limsup_of_frequently_le hev_ratio.frequently)

/-- Unconditional renewal-reward equivalence for strictly unstable processes
($1 < \rho(\mathbf{A})$, `Lemma 3`): without assuming `avgCycleLen pdist < ⊤`,
`cycleRenewalRatio p pdist < ⊤` holds if and only if `avgCycleCost p pdist < ⊤`. -/
theorem lemma_C_only_of_one_lt_perronRoot {l r : Type*} [Fintype l] [Nonempty l]
    (p : DiscreteLTI l r) {pdist : ℕ → ℝ≥0∞} (hsum : (∑' k : ℕ, pdist k) = 1)
    (hρ : 1 < Matrix.perronRoot p.matA) :
    cycleRenewalRatio p pdist < ⊤ ↔ avgCycleCost p pdist < ⊤ :=
  lemma_C_only_of_one_le_perronRoot p hsum hρ.le

end CycleRenewalCost

section BellmanNecessityProof

private lemma bellman_aoi_tail_bound {S : Type*} [Fintype S] [DecidableEq S]
    [MeasurableSpace S] [MeasurableSingletonClass S] {N M : ℕ} [NeZero M]
    (ch : MarkovFadingChannel S M) (π : Policy N M S) (n₀ : Fin N) :
    ∀ (k m : ℕ), 1 ≤ m → ∀ (φ : Fin N → ℕ) (s : S), m ≤ φ n₀ →
      ENNReal.ofReal ((bellmanOp ch)^[k] (1 : S → ℝ) s) ≤
        ∫⁻ st', (if m + k ≤ st'.1 n₀ then (1 : ℝ≥0∞) else 0)
          ∂(closedLoopDist ch π (PMF.pure (φ, s)) k).toMeasure := by
  intro k
  induction k with
  | zero =>
    intro m _ φ s hφ
    rw [Function.iterate_zero, id_eq, Pi.one_apply, ENNReal.ofReal_one, closedLoopDist_zero,
      PMF.toMeasure_pure, lintegral_dirac]
    simp [hφ]
  | succ k ih =>
    intro m hm φ s hφ
    rw [closedLoopDist_succ_pure, lintegral_toMeasure_bind]
    have hinner : ∀ st₁ : (Fin N → ℕ) × S,
        (if m + 1 ≤ st₁.1 n₀ then ENNReal.ofReal ((bellmanOp ch)^[k] (1 : S → ℝ) st₁.2) else 0) ≤
          ∫⁻ st', (if m + (k + 1) ≤ st'.1 n₀ then (1 : ℝ≥0∞) else 0)
            ∂(closedLoopDist ch π (PMF.pure st₁) k).toMeasure := by
      intro st₁
      by_cases hst₁ : m + 1 ≤ st₁.1 n₀
      · simp only [hst₁, ↓reduceIte]
        have hrew : (fun st' : (Fin N → ℕ) × S ↦
            if m + (k + 1) ≤ st'.1 n₀ then (1 : ℝ≥0∞) else 0) =
            fun st' ↦ if (m + 1) + k ≤ st'.1 n₀ then (1 : ℝ≥0∞) else 0 := by
          ext st'
          congr 1
          exact propext (by omega)
        rw [hrew]
        exact ih (m + 1) (by omega) st₁.1 st₁.2 hst₁
      · simp [hst₁]
    have hstep1 : (∑' st₁ : (Fin N → ℕ) × S,
          closedLoopStepPMF ch π (φ, s) st₁ *
            (if m + 1 ≤ st₁.1 n₀ then
              ENNReal.ofReal ((bellmanOp ch)^[k] (1 : S → ℝ) st₁.2) else 0)) ≤
        ∑' st₁ : (Fin N → ℕ) × S,
          closedLoopStepPMF ch π (φ, s) st₁ *
            ∫⁻ st', (if m + (k + 1) ≤ st'.1 n₀ then (1 : ℝ≥0∞) else 0)
              ∂(closedLoopDist ch π (PMF.pure st₁) k).toMeasure := by
      refine tsum_le_tsum fun st₁ ↦ ?_
      exact mul_le_mul_right (hinner st₁) _
    have hstep2 : ∫⁻ st₁ : (Fin N → ℕ) × S,
          (if m + 1 ≤ st₁.1 n₀ then
            ENNReal.ofReal ((bellmanOp ch)^[k] (1 : S → ℝ) st₁.2) else 0)
            ∂(closedLoopStepPMF ch π (φ, s)).toMeasure =
        ∑' st₁ : (Fin N → ℕ) × S,
          closedLoopStepPMF ch π (φ, s) st₁ *
            (if m + 1 ≤ st₁.1 n₀ then
              ENNReal.ofReal ((bellmanOp ch)^[k] (1 : S → ℝ) st₁.2) else 0) :=
      lintegral_toMeasure_eq_tsum _ _
    let u : S → ℝ := (bellmanOp ch)^[k] (1 : S → ℝ)
    have hu_nonneg : ∀ j : S, 0 ≤ u j := by
      have hiter : ∀ r : ℕ, ∀ j : S, 0 ≤ (bellmanOp ch)^[r] (1 : S → ℝ) j := by
        intro r
        induction r with
        | zero => intro j; simp
        | succ r ihr =>
          intro j
          rw [Function.iterate_succ_apply']
          exact bellmanOp_nonneg ch ihr j
      exact hiter k
    have hsensor : ∫⁻ st₁ : (Fin N → ℕ) × S,
          (if m + 1 ≤ st₁.1 n₀ then ENNReal.ofReal (u st₁.2) else 0)
            ∂(closedLoopStepPMF ch π (φ, s)).toMeasure =
        ∑ s_cur : S, ch.channelPMF s s_cur *
          (sensorOutcomePMF ch s_cur ((π φ s).assign n₀) false *
            ENNReal.ofReal (u s_cur)) := by
      rw [lintegral_closedLoopStepPMF_sensor ch π (φ, s) n₀
        (fun a s' ↦ if m + 1 ≤ a then ENNReal.ofReal (u s') else 0)]
      refine Finset.sum_congr rfl fun s_cur _ ↦ ?_
      have hnot1 : ¬ (m + 1 ≤ 1) := by omega
      have hge1 : m + 1 ≤ φ n₀ + 1 := by omega
      simp [hnot1, hge1]
    let m₀ : Fin M := ((π φ s).assign n₀).getD (0 : Fin M)
    have hdrop_le : ∀ s_cur : S,
        ENNReal.ofReal (ch.dropProb s_cur m₀) ≤
          sensorOutcomePMF ch s_cur ((π φ s).assign n₀) false := by
      intro s_cur
      cases hopt : (π φ s).assign n₀ with
      | none =>
        rw [sensorOutcomePMF_none]
        exact ENNReal.ofReal_le_one.mpr (ch.drop_mem_icc s_cur m₀).2
      | some m' =>
        have hm₀ : m₀ = m' := by simp [m₀, hopt]
        rw [sensorOutcomePMF_some_false, hm₀]
    have hbell_le : ENNReal.ofReal ((bellmanOp ch)^[k + 1] (1 : S → ℝ) s) ≤
        ∑ s_cur : S, ch.channelPMF s s_cur *
          (sensorOutcomePMF ch s_cur ((π φ s).assign n₀) false *
            ENNReal.ofReal (u s_cur)) := by
      have hreal_le : (bellmanOp ch)^[k + 1] (1 : S → ℝ) s ≤
          ∑ s_cur : S, ch.transMat s s_cur * ch.dropProb s_cur m₀ * u s_cur := by
        rw [Function.iterate_succ_apply']
        exact bellmanOp_le_sum ch u s m₀
      calc ENNReal.ofReal ((bellmanOp ch)^[k + 1] (1 : S → ℝ) s)
          ≤ ENNReal.ofReal (∑ s_cur : S,
              ch.transMat s s_cur * ch.dropProb s_cur m₀ * u s_cur) :=
            ENNReal.ofReal_le_ofReal hreal_le
        _ = ∑ s_cur : S,
              ENNReal.ofReal (ch.transMat s s_cur * ch.dropProb s_cur m₀ * u s_cur) :=
            ENNReal.ofReal_sum_of_nonneg fun s_cur _ ↦ mul_nonneg
              (mul_nonneg (ch.trans_stoch.nonneg s s_cur) (ch.drop_mem_icc s_cur m₀).1)
              (hu_nonneg s_cur)
        _ ≤ ∑ s_cur : S, ch.channelPMF s s_cur *
              (sensorOutcomePMF ch s_cur ((π φ s).assign n₀) false *
                ENNReal.ofReal (u s_cur)) := by
            refine Finset.sum_le_sum fun s_cur _ ↦ ?_
            have hprod_ofReal :
                ENNReal.ofReal (ch.transMat s s_cur * ch.dropProb s_cur m₀ * u s_cur) =
                  ENNReal.ofReal (ch.transMat s s_cur) *
                    (ENNReal.ofReal (ch.dropProb s_cur m₀) * ENNReal.ofReal (u s_cur)) := by
              rw [mul_assoc, ENNReal.ofReal_mul (ch.trans_stoch.nonneg s s_cur),
                ENNReal.ofReal_mul (ch.drop_mem_icc s_cur m₀).1]
            rw [hprod_ofReal, MarkovFadingChannel.channelPMF_apply]
            exact mul_le_mul_right (mul_le_mul_left (hdrop_le s_cur) _) _
    exact hbell_le.trans (hsensor.symm.trans_le (hstep2.trans_le hstep1))

private lemma closedLoopStepPMF_map_snd {S : Type*} [Fintype S] [DecidableEq S] {N M : ℕ}
    (ch : MarkovFadingChannel S M) (π : Policy N M S) (st : (Fin N → ℕ) × S) :
    (closedLoopStepPMF ch π st).map Prod.snd = ch.channelPMF st.2 := by
  rw [closedLoopStepPMF_def, PMF.map_bind]
  have hinner : ∀ s_cur : S,
      ((jointOutcomePMF ch s_cur (π st.1 st.2)).map
        fun γ ↦ (fun n ↦ if γ n then 1 else st.1 n + 1, s_cur)).map Prod.snd =
        PMF.pure s_cur := by
    intro s_cur
    rw [PMF.map_comp]
    exact PMF.map_const _ s_cur
  simp_rw [hinner, PMF.bind_pure]

private lemma closedLoopDist_map_snd {S : Type*} [Fintype S] [DecidableEq S] {N M : ℕ}
    (ch : MarkovFadingChannel S M) (π : Policy N M S)
    (μ₀ : PMF ((Fin N → ℕ) × S)) (u : ℕ) :
    (closedLoopDist ch π μ₀ u).map Prod.snd =
      iteratedPMF ch.channelPMF (μ₀.map Prod.snd) u := by
  induction u with
  | zero => simp [closedLoopDist_zero, iteratedPMF_zero]
  | succ u ih =>
    rw [closedLoopDist_succ, PMF.map_bind, iteratedPMF_succ, ← ih, PMF.bind_map]
    congr 1
    ext st x
    exact DFunLike.congr_fun (closedLoopStepPMF_map_snd ch π st) x

private lemma iteratedChannelPMF_pure_apply {S : Type*} [Fintype S] [DecidableEq S] {M : ℕ}
    (ch : MarkovFadingChannel S M) (s₀ s₁ : S) (u : ℕ) :
    iteratedPMF ch.channelPMF (PMF.pure s₀) u s₁ = ENNReal.ofReal ((ch.transMat ^ u) s₀ s₁) := by
  induction u generalizing s₁ with
  | zero =>
    by_cases h : s₀ = s₁
    · subst h
      simp
    · simp [h, Ne.symm h]
  | succ u ih =>
    rw [iteratedPMF_succ, PMF.bind_apply, tsum_fintype]
    have hnn : ∀ r : S, 0 ≤ (ch.transMat ^ u) s₀ r * ch.transMat r s₁ := fun r ↦
      mul_nonneg (pow_apply_nonneg ch.trans_stoch.nonneg u s₀ r) (ch.trans_stoch.nonneg r s₁)
    calc ∑ r : S, iteratedPMF ch.channelPMF (PMF.pure s₀) u r * ch.channelPMF r s₁
        = ∑ r : S, ENNReal.ofReal ((ch.transMat ^ u) s₀ r) *
            ENNReal.ofReal (ch.transMat r s₁) := by
          refine Finset.sum_congr rfl fun r _ ↦ ?_
          rw [ih r, MarkovFadingChannel.channelPMF_apply]
      _ = ∑ r : S, ENNReal.ofReal ((ch.transMat ^ u) s₀ r * ch.transMat r s₁) := by
          refine Finset.sum_congr rfl fun r _ ↦ ?_
          exact (ENNReal.ofReal_mul (pow_apply_nonneg ch.trans_stoch.nonneg u s₀ r)).symm
      _ = ENNReal.ofReal (∑ r : S, (ch.transMat ^ u) s₀ r * ch.transMat r s₁) :=
          (ENNReal.ofReal_sum_of_nonneg fun r _ ↦ hnn r).symm
      _ = ENNReal.ofReal ((ch.transMat ^ (u + 1)) s₀ s₁) := by
          rw [pow_succ, Matrix.mul_apply]

private lemma closedLoopDist_aoi_ge_one {S : Type*} [Fintype S] [DecidableEq S] {N M : ℕ}
    (ch : MarkovFadingChannel S M) (π : Policy N M S)
    {φ₀ : Fin N → ℕ} (hφ₀ : ∀ n, 1 ≤ φ₀ n) (s₀ : S) (u : ℕ)
    {st : (Fin N → ℕ) × S} (hst : closedLoopDist ch π (PMF.pure (φ₀, s₀)) u st ≠ 0) :
    ∀ n : Fin N, 1 ≤ st.1 n := by
  induction u generalizing st with
  | zero =>
    rw [closedLoopDist_zero, PMF.pure_apply] at hst
    have heq : st = (φ₀, s₀) := by
      by_contra hne
      simp [hne] at hst
    subst heq
    exact hφ₀
  | succ u ih =>
    rw [closedLoopDist_succ, PMF.bind_apply] at hst
    obtain ⟨st₀, hne₀⟩ : ∃ st₀ : (Fin N → ℕ) × S,
        closedLoopDist ch π (PMF.pure (φ₀, s₀)) u st₀ *
          closedLoopStepPMF ch π st₀ st ≠ 0 := by
      by_contra! hall
      exact hst (tsum_eq_zero_iff.mpr hall)
    have hst₀_pos : closedLoopDist ch π (PMF.pure (φ₀, s₀)) u st₀ ≠ 0 := left_ne_zero_of_mul hne₀
    have hstep_pos : closedLoopStepPMF ch π st₀ st ≠ 0 := right_ne_zero_of_mul hne₀
    rw [closedLoopStepPMF_def, PMF.bind_apply] at hstep_pos
    obtain ⟨s_cur, hs_cur⟩ : ∃ s_cur : S,
        ch.channelPMF st₀.2 s_cur *
          ((jointOutcomePMF ch s_cur (π st₀.1 st₀.2)).map
            fun γ ↦ (fun n ↦ if γ n then 1 else st₀.1 n + 1, s_cur)) st ≠ 0 := by
      by_contra! hall
      exact hstep_pos (tsum_eq_zero_iff.mpr hall)
    have hmap_pos := right_ne_zero_of_mul hs_cur
    rw [PMF.map_apply] at hmap_pos
    obtain ⟨γ, hγ⟩ : ∃ γ : Fin N → Bool,
        (if st = (fun n ↦ if γ n then 1 else st₀.1 n + 1, s_cur) then
          jointOutcomePMF ch s_cur (π st₀.1 st₀.2) γ else 0) ≠ 0 := by
      by_contra! hall
      exact hmap_pos (tsum_eq_zero_iff.mpr fun γ ↦ by simpa using hall γ)
    have heq_st : st = (fun n ↦ if γ n then 1 else st₀.1 n + 1, s_cur) := by
      by_contra hne
      simp [hne] at hγ
    intro n
    have hst₀_n := ih hst₀_pos n
    rw [heq_st]
    dsimp only
    cases γ n <;> simp

private lemma exists_primitive_channel_floor {S : Type*} [Fintype S] [DecidableEq S]
    [Nonempty S] {M : ℕ} (ch : MarkovFadingChannel S M) :
    ∃ (K₀ : ℕ) (δ_min : ℝ), 0 < K₀ ∧ 0 < δ_min ∧
      ∀ (u : ℕ), K₀ ≤ u → ∀ (s₀ iStar : S), δ_min ≤ (ch.transMat ^ u) s₀ iStar := by
  obtain ⟨K₀, hK₀_pos, hK₀⟩ := primitive_exists_pow_pos ch.trans_irr ch.trans_ap
  let δ_min : ℝ := Finset.univ.inf' Finset.univ_nonempty
    fun p : S × S ↦ (ch.transMat ^ K₀) p.1 p.2
  have hδ_pos : 0 < δ_min := by
    rw [Finset.lt_inf'_iff]
    intro p _
    exact hK₀ p.1 p.2
  have hδ_le : ∀ i j : S, δ_min ≤ (ch.transMat ^ K₀) i j := fun i j ↦
    Finset.inf'_le (fun p : S × S ↦ (ch.transMat ^ K₀) p.1 p.2) (Finset.mem_univ (i, j))
  refine ⟨K₀, δ_min, hK₀_pos, hδ_pos, fun u hu s₀ iStar ↦ ?_⟩
  have hsplit : u = (u - K₀) + K₀ := by omega
  rw [hsplit, pow_add, Matrix.mul_apply]
  have hstoch : ProbabilityTheory.IsStochasticMatrix (ch.transMat ^ (u - K₀)) :=
    ch.trans_stoch.pow (u - K₀)
  calc δ_min = δ_min * 1 := (mul_one δ_min).symm
    _ = δ_min * ∑ r : S, (ch.transMat ^ (u - K₀)) s₀ r := by rw [hstoch.row_sum s₀]
    _ = ∑ r : S, (ch.transMat ^ (u - K₀)) s₀ r * δ_min := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun r _ ↦ mul_comm _ _
    _ ≤ ∑ r : S, (ch.transMat ^ (u - K₀)) s₀ r * (ch.transMat ^ K₀) r iStar := by
        refine Finset.sum_le_sum fun r _ ↦ ?_
        exact mul_le_mul_of_nonneg_left (hδ_le r iStar) (hstoch.nonneg s₀ r)

private lemma aoi_tail_lower_bound_of_primitive {S : Type*} [Fintype S] [DecidableEq S]
    [Nonempty S] [MeasurableSpace S] [MeasurableSingletonClass S] {N M : ℕ} [NeZero M]
    (ch : MarkovFadingChannel S M) (π : Policy N M S)
    {φ₀ : Fin N → ℕ} (hφ₀ : ∀ n, 1 ≤ φ₀ n) (s₀ : S) (n₀ : Fin N)
    {K₀ : ℕ} {δ_min : ℝ} (hδ_pos : 0 < δ_min)
    (hδ_bound : ∀ u : ℕ, K₀ ≤ u → ∀ s i : S, δ_min ≤ (ch.transMat ^ u) s i)
    {L t : ℕ} (hL : 1 ≤ L) (ht : K₀ + L ≤ t) :
    ENNReal.ofReal (δ_min * lambdaInf ch ^ L) ≤
      ∫⁻ st', (if 1 + L ≤ st'.1 n₀ then (1 : ℝ≥0∞) else 0)
        ∂(closedLoopDist ch π (PMF.pure (φ₀, s₀)) t).toMeasure := by
  obtain ⟨iStar, hiStar⟩ := exists_state_lambdaInf_pow_le_bellmanOp ch hL
  have htsplit : t = (t - L) + L := by omega
  rw [htsplit, closedLoopDist_add, lintegral_toMeasure_bind]
  have hbell_iStar : ENNReal.ofReal (lambdaInf ch ^ L) ≤
      ENNReal.ofReal ((bellmanOp ch)^[L] (1 : S → ℝ) iStar) :=
    ENNReal.ofReal_le_ofReal hiStar
  have hterm : ∀ st : (Fin N → ℕ) × S,
      (if st.2 = iStar then
        closedLoopDist ch π (PMF.pure (φ₀, s₀)) (t - L) st *
          ENNReal.ofReal (lambdaInf ch ^ L) else 0) ≤
        closedLoopDist ch π (PMF.pure (φ₀, s₀)) (t - L) st *
          ∫⁻ st', (if 1 + L ≤ st'.1 n₀ then (1 : ℝ≥0∞) else 0)
            ∂(closedLoopDist ch π (PMF.pure st) L).toMeasure := by
    intro st
    by_cases hst_eq : st.2 = iStar
    · simp only [hst_eq, ↓reduceIte]
      by_cases hprob : closedLoopDist ch π (PMF.pure (φ₀, s₀)) (t - L) st = 0
      · simp [hprob]
      · have haoi : 1 ≤ st.1 n₀ := closedLoopDist_aoi_ge_one ch π hφ₀ s₀ (t - L) hprob n₀
        have hbell := bellman_aoi_tail_bound ch π n₀ L 1 le_rfl st.1 st.2 haoi
        have hbell_iStar' : ENNReal.ofReal (lambdaInf ch ^ L) ≤
            ENNReal.ofReal ((bellmanOp ch)^[L] (1 : S → ℝ) st.2) := by
          simpa only [hst_eq] using hbell_iStar
        exact mul_le_mul_right (hbell_iStar'.trans hbell) _
    · simp [hst_eq]
  have hmarg : ENNReal.ofReal δ_min ≤
      ∑' st : (Fin N → ℕ) × S,
        if st.2 = iStar then closedLoopDist ch π (PMF.pure (φ₀, s₀)) (t - L) st else 0 := by
    have hmap_eq : ((closedLoopDist ch π (PMF.pure (φ₀, s₀)) (t - L)).map Prod.snd) iStar =
        ∑' st : (Fin N → ℕ) × S,
          if st.2 = iStar then closedLoopDist ch π (PMF.pure (φ₀, s₀)) (t - L) st else 0 := by
      rw [PMF.map_apply]
      refine tsum_congr fun st ↦ ?_
      by_cases h : iStar = st.2 <;> simp [h, eq_comm]
    rw [← hmap_eq, closedLoopDist_map_snd, PMF.pure_map, iteratedChannelPMF_pure_apply]
    exact ENNReal.ofReal_le_ofReal (hδ_bound (t - L) (by omega) s₀ iStar)
  calc ENNReal.ofReal (δ_min * lambdaInf ch ^ L)
      = ENNReal.ofReal δ_min * ENNReal.ofReal (lambdaInf ch ^ L) :=
        ENNReal.ofReal_mul hδ_pos.le
    _ ≤ (∑' st : (Fin N → ℕ) × S,
          if st.2 = iStar then closedLoopDist ch π (PMF.pure (φ₀, s₀)) (t - L) st else 0) *
          ENNReal.ofReal (lambdaInf ch ^ L) :=
        mul_le_mul_left hmarg _
    _ = ∑' st : (Fin N → ℕ) × S,
          (if st.2 = iStar then
            closedLoopDist ch π (PMF.pure (φ₀, s₀)) (t - L) st else 0) *
              ENNReal.ofReal (lambdaInf ch ^ L) :=
        ENNReal.tsum_mul_right.symm
    _ = ∑' st : (Fin N → ℕ) × S,
          (if st.2 = iStar then
            closedLoopDist ch π (PMF.pure (φ₀, s₀)) (t - L) st *
              ENNReal.ofReal (lambdaInf ch ^ L) else 0) := by
        refine tsum_congr fun st ↦ ?_
        by_cases h : st.2 = iStar <;> simp [h]
    _ ≤ ∑' st : (Fin N → ℕ) × S,
          closedLoopDist ch π (PMF.pure (φ₀, s₀)) (t - L) st *
            ∫⁻ st', (if 1 + L ≤ st'.1 n₀ then (1 : ℝ≥0∞) else 0)
              ∂(closedLoopDist ch π (PMF.pure st) L).toMeasure :=
        tsum_le_tsum hterm

private lemma subset_rho_pow_sum_le {rho : ℝ} (hrho_nn : 0 ≤ rho) (T X : ℕ) :
    (∑ L ∈ Finset.Ico 1 (T + 1), if 1 + L ≤ X then rho ^ (2 * L) else 0) ≤
      rho ^ 2 * ∑ k ∈ Finset.range X, rho ^ (2 * k) := by
  rw [Finset.mul_sum]
  let f : ℕ → ℕ := fun L ↦ L - 1
  let s : Finset ℕ := (Finset.Ico 1 (T + 1)).filter (fun L ↦ 1 + L ≤ X)
  have hinj : Set.InjOn f (s : Set ℕ) := by
    intro L₁ h₁ L₂ h₂ heq
    rw [Finset.mem_coe, Finset.mem_filter, Finset.mem_Ico] at h₁ h₂
    dsimp only [f] at heq
    omega
  have hmaps : Finset.image f s ⊆ Finset.range X := by
    rw [Finset.image_subset_iff]
    intro L hL
    rw [Finset.mem_filter, Finset.mem_Ico] at hL
    rw [Finset.mem_range]
    dsimp only [f]
    omega
  rw [← Finset.sum_filter]
  change (∑ L ∈ s, rho ^ (2 * L)) ≤ ∑ k ∈ Finset.range X, rho ^ 2 * rho ^ (2 * k)
  refine Finset.sum_le_sum_of_injOn f hinj hmaps
    (fun L hL ↦ ?_)
    (fun k _ _ ↦ mul_nonneg (sq_nonneg rho) (pow_nonneg hrho_nn (2 * k)))
  rw [Finset.mem_filter, Finset.mem_Ico] at hL
  have hexp : 2 * L = 2 + 2 * (L - 1) := by omega
  dsimp only [f]
  rw [hexp, pow_add]

private lemma lintegral_finset_sum_simple {α : Type*} [MeasurableSpace α] (μ : Measure α)
    (s : Finset ℕ) (f : ℕ → α → ℝ≥0∞) (hf : ∀ i ∈ s, Measurable (f i)) :
    (∫⁻ x, ∑ i ∈ s, f i x ∂μ) = ∑ i ∈ s, ∫⁻ x, f i x ∂μ := by
  classical
  revert hf
  refine Finset.induction_on s ?_ ?_
  · intro _
    simp
  · intro a s ha ih hf
    have hfa : Measurable (f a) := hf a (Finset.mem_insert_self a s)
    have hfs : ∀ i ∈ s, Measurable (f i) := fun i hi ↦ hf i (Finset.mem_insert_of_mem hi)
    simp_rw [Finset.sum_insert ha]
    rw [lintegral_add_left hfa, ih hfs]

/-- Unconditional necessity of $\rho_{\max}^2 \lambda_\infty < 1$ for average mean-square
stability (`Theorem 1`): for every deterministic stationary scheduling policy $\pi$ and every
valid initial AoI and channel state $(\phi_0, s_0)$, if $\rho_{\max}^2 \lambda_\infty \ge 1$,
then the closed-loop remote estimator is unstable (`¬ IsStableUnder`). -/
theorem theorem_1_necessity {S : Type*} [Fintype S] [DecidableEq S] [Nonempty S]
    [MeasurableSpace S] [MeasurableSingletonClass S]
    {N M : ℕ} [NeZero N] [NeZero M] {l r : Fin N → Type*} [∀ n, Fintype (l n)]
    [∀ n, Nonempty (l n)] (ch : MarkovFadingChannel S M)
    (proc : (n : Fin N) → DiscreteLTI (l n) (r n))
    (hnec : ¬ (rhoMax proc ^ 2 * lambdaInf ch < 1))
    (π : Policy N M S) (φ₀ : Fin N → ℕ) (hφ₀ : ∀ n, 1 ≤ φ₀ n) (s₀ : S) :
    ¬ IsStableUnder ch proc π (PMF.pure (φ₀, s₀)) := by
  classical
  obtain ⟨n₀, hn₀⟩ := exists_perronRoot_eq_rhoMax proc
  let rho : ℝ := Matrix.perronRoot (proc n₀).matA
  have hrho_eq : rho = rhoMax proc := hn₀
  have hrho_nn : 0 ≤ rho := perronRoot_nonneg _
  have hprod_ge : 1 ≤ rho ^ 2 * lambdaInf ch := by
    rw [hrho_eq]
    exact le_of_not_gt hnec
  have hrho_sq_ge : 1 ≤ rho ^ 2 := by
    have hlam_le : lambdaInf ch ≤ 1 := lambdaInf_le_one ch
    have hlam_nn : 0 ≤ lambdaInf ch := lambdaInf_nonneg ch
    nlinarith [sq_nonneg rho]
  have hrho_sq_pos : 0 < rho ^ 2 := lt_of_lt_of_le zero_lt_one hrho_sq_ge
  obtain ⟨K₀, δ_min, _, hδ_pos, hδ_bound⟩ := exists_primitive_channel_floor ch
  obtain ⟨η, hη_pos, hη_sum⟩ := lemma_c_lower_sum (proc n₀)
  have hdiv : ∀ C : ℝ, ∃ t₀ : ℕ, ∀ t, t₀ ≤ t →
      ENNReal.ofReal C ≤ stepTraceMSE ch π (PMF.pure (φ₀, s₀)) (proc n₀) n₀ t := by
    intro C
    obtain ⟨T, hT⟩ := exists_nat_ge (max C 0 * rho ^ 2 / (η * δ_min))
    refine ⟨K₀ + T, fun t ht ↦ ?_⟩
    have hpoint : ∀ st : (Fin N → ℕ) × S,
        ENNReal.ofReal (η * ∑ L ∈ Finset.Ico 1 (T + 1),
          if 1 + L ≤ st.1 n₀ then rho ^ (2 * L) else 0) ≤
        ENNReal.ofReal (rho ^ 2) * ENNReal.ofReal (traceErr (proc n₀) (st.1 n₀)) := by
      intro st
      have hreal : η * (∑ L ∈ Finset.Ico 1 (T + 1),
            if 1 + L ≤ st.1 n₀ then rho ^ (2 * L) else 0) ≤
          rho ^ 2 * traceErr (proc n₀) (st.1 n₀) := by
        calc η * (∑ L ∈ Finset.Ico 1 (T + 1),
              if 1 + L ≤ st.1 n₀ then rho ^ (2 * L) else 0)
            ≤ η * (rho ^ 2 * ∑ k ∈ Finset.range (st.1 n₀), rho ^ (2 * k)) :=
              mul_le_mul_of_nonneg_left (subset_rho_pow_sum_le hrho_nn T (st.1 n₀)) hη_pos.le
          _ = rho ^ 2 * (η * ∑ k ∈ Finset.range (st.1 n₀), rho ^ (2 * k)) := by ring
          _ ≤ rho ^ 2 * traceErr (proc n₀) (st.1 n₀) :=
              mul_le_mul_of_nonneg_left (hη_sum (st.1 n₀)) hrho_sq_pos.le
      rw [← ENNReal.ofReal_mul hrho_sq_pos.le]
      exact ENNReal.ofReal_le_ofReal hreal
    have hpoint_sum : ∀ st : (Fin N → ℕ) × S,
        (∑ L ∈ Finset.Ico 1 (T + 1),
          ENNReal.ofReal (η * (if 1 + L ≤ st.1 n₀ then rho ^ (2 * L) else 0))) ≤
        ENNReal.ofReal (rho ^ 2) * ENNReal.ofReal (traceErr (proc n₀) (st.1 n₀)) := by
      intro st
      have hsum_eq : (∑ L ∈ Finset.Ico 1 (T + 1),
            ENNReal.ofReal (η * (if 1 + L ≤ st.1 n₀ then rho ^ (2 * L) else 0))) =
          ENNReal.ofReal (η * ∑ L ∈ Finset.Ico 1 (T + 1),
            if 1 + L ≤ st.1 n₀ then rho ^ (2 * L) else 0) := by
        rw [Finset.mul_sum, ENNReal.ofReal_sum_of_nonneg]
        intro L _
        by_cases h : 1 + L ≤ st.1 n₀ <;> simp only [h, ↓reduceIte, mul_zero] <;> positivity
      rw [hsum_eq]
      exact hpoint st
    let μt : Measure ((Fin N → ℕ) × S) :=
      (closedLoopDist ch π (PMF.pure (φ₀, s₀)) t).toMeasure
    have hmeas : ∀ L : ℕ, Measurable (fun st : (Fin N → ℕ) × S ↦
        ENNReal.ofReal (η * (if 1 + L ≤ st.1 n₀ then rho ^ (2 * L) else 0))) := fun _ ↦
      measurable_of_countable _
    have hint_le : (∑ L ∈ Finset.Ico 1 (T + 1),
          ∫⁻ st, ENNReal.ofReal (η * (if 1 + L ≤ st.1 n₀ then rho ^ (2 * L) else 0)) ∂μt) ≤
        ENNReal.ofReal (rho ^ 2) * stepTraceMSE ch π (PMF.pure (φ₀, s₀)) (proc n₀) n₀ t := by
      rw [← lintegral_finset_sum_simple μt _ _ (fun L _ ↦ hmeas L),
        stepTraceMSE_eq_lintegral_dist, ← lintegral_const_mul _ (measurable_of_countable _)]
      exact lintegral_mono hpoint_sum
    have hterm_ge : ∀ L ∈ Finset.Ico 1 (T + 1),
        ENNReal.ofReal (η * δ_min) ≤
          ∫⁻ st, ENNReal.ofReal (η * (if 1 + L ≤ st.1 n₀ then rho ^ (2 * L) else 0)) ∂μt := by
      intro L hL
      have hL_ge : 1 ≤ L := (Finset.mem_Ico.mp hL).1
      have hL_le : L ≤ T := by
        have hlt := (Finset.mem_Ico.mp hL).2
        omega
      have hpow_ge : 1 ≤ rho ^ (2 * L) * lambdaInf ch ^ L := by
        calc (1 : ℝ) = 1 ^ L := (one_pow L).symm
          _ ≤ (rho ^ 2 * lambdaInf ch) ^ L := pow_le_pow_left₀ zero_le_one hprod_ge L
          _ = rho ^ (2 * L) * lambdaInf ch ^ L := by rw [mul_pow, ← pow_mul]
      have hscale : ∀ st : (Fin N → ℕ) × S,
          ENNReal.ofReal (η * rho ^ (2 * L)) *
              (if 1 + L ≤ st.1 n₀ then (1 : ℝ≥0∞) else 0) =
            ENNReal.ofReal (η * (if 1 + L ≤ st.1 n₀ then rho ^ (2 * L) else 0)) := by
        intro st
        by_cases h : 1 + L ≤ st.1 n₀ <;> simp [h]
      simp_rw [← hscale]
      rw [lintegral_const_mul _ (measurable_of_countable _)]
      have htail := aoi_tail_lower_bound_of_primitive ch π hφ₀ s₀ n₀ hδ_pos hδ_bound
        hL_ge (by omega : K₀ + L ≤ t)
      calc ENNReal.ofReal (η * δ_min)
          ≤ ENNReal.ofReal ((η * rho ^ (2 * L)) * (δ_min * lambdaInf ch ^ L)) := by
            refine ENNReal.ofReal_le_ofReal ?_
            calc η * δ_min = (η * δ_min) * 1 := (mul_one _).symm
              _ ≤ (η * δ_min) * (rho ^ (2 * L) * lambdaInf ch ^ L) :=
                  mul_le_mul_of_nonneg_left hpow_ge (by positivity)
              _ = (η * rho ^ (2 * L)) * (δ_min * lambdaInf ch ^ L) := by ring
        _ = ENNReal.ofReal (η * rho ^ (2 * L)) *
              ENNReal.ofReal (δ_min * lambdaInf ch ^ L) :=
            ENNReal.ofReal_mul (by positivity)
        _ ≤ ENNReal.ofReal (η * rho ^ (2 * L)) *
              ∫⁻ st, (if 1 + L ≤ st.1 n₀ then (1 : ℝ≥0∞) else 0) ∂μt :=
            mul_le_mul_right htail _
    have hT_bound : ENNReal.ofReal (C * rho ^ 2) ≤
        ENNReal.ofReal (rho ^ 2) * stepTraceMSE ch π (PMF.pure (φ₀, s₀)) (proc n₀) n₀ t := by
      have hreal_T : C * rho ^ 2 ≤ (T : ℝ) * (η * δ_min) := by
        have h1 : max C 0 * rho ^ 2 / (η * δ_min) ≤ (T : ℝ) := hT
        have h2 : max C 0 * rho ^ 2 ≤ (T : ℝ) * (η * δ_min) :=
          (div_le_iff₀ (by positivity)).mp h1
        nlinarith [le_max_left C 0, le_max_right C 0]
      calc ENNReal.ofReal (C * rho ^ 2)
          ≤ ENNReal.ofReal ((T : ℝ) * (η * δ_min)) := ENNReal.ofReal_le_ofReal hreal_T
        _ = ((T : ℕ) : ℝ≥0∞) * ENNReal.ofReal (η * δ_min) := by
            rw [ENNReal.ofReal_mul (Nat.cast_nonneg T), ENNReal.ofReal_natCast]
        _ = ∑ _L ∈ Finset.Ico 1 (T + 1), ENNReal.ofReal (η * δ_min) := by
            simp [Nat.card_Ico]
        _ ≤ ∑ L ∈ Finset.Ico 1 (T + 1),
              ∫⁻ st, ENNReal.ofReal (η * (if 1 + L ≤ st.1 n₀ then rho ^ (2 * L) else 0)) ∂μt :=
            Finset.sum_le_sum hterm_ge
        _ ≤ ENNReal.ofReal (rho ^ 2) *
              stepTraceMSE ch π (PMF.pure (φ₀, s₀)) (proc n₀) n₀ t := hint_le
    rw [ENNReal.ofReal_mul' hrho_sq_pos.le, mul_comm (ENNReal.ofReal C)] at hT_bound
    have hne0 : ENNReal.ofReal (rho ^ 2) ≠ 0 := (ENNReal.ofReal_pos.mpr hrho_sq_pos).ne'
    have hnetop : ENNReal.ofReal (rho ^ 2) ≠ ⊤ := ENNReal.ofReal_ne_top
    exact (ENNReal.mul_le_mul_iff_right hne0 hnetop).mp hT_bound
  have havg_top : avgMSE ch π (PMF.pure (φ₀, s₀)) (proc n₀) n₀ = ⊤ :=
    avgMSE_eq_top_of_tendsto_atTop ch π (PMF.pure (φ₀, s₀)) (proc n₀) n₀ hdiv
  rw [isStableUnder_iff]
  have hsum_top : (∑ n : Fin N, avgMSE ch π (PMF.pure (φ₀, s₀)) (proc n) n) = ⊤ :=
    eq_top_iff.mpr (havg_top ▸ Finset.single_le_sum
      (f := fun n : Fin N ↦ avgMSE ch π (PMF.pure (φ₀, s₀)) (proc n) n)
      (fun _ _ ↦ zero_le) (Finset.mem_univ n₀))
  simp [hsum_top]

end BellmanNecessityProof

attribute [nolint defsWithUnderscore]
  xiMat tildeXiMat preCycleMat IsTypeIPolicy IsTypeIIPolicy avgCycleLen avgCycleCost
  cycleRenewalRatio

end Papers.arxiv_2104_04181
