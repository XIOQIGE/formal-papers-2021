module
/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
   Shravas Rao, "The Fourier Transform of Restrictions of Functions on the Slice",
   arXiv:2111.03213 (v1), https://arxiv.org/abs/2111.03213. Original paper copyright (c) 2021
   Shravas Rao, licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original author is implied. See README.md. -/

public import Papers.arxiv_2111_03213.SamplingEstimator

import Mathlib.Algebra.Order.Floor.Ring
import Mathlib.Data.List.Dedup
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Goldreich–Levin Algorithm for Functions on the Slice

This module formalizes Section 5 Algorithm 1 and Theorem 1.2 for Shravas
Rao, *"The Fourier Transform of Restrictions of Functions on the Slice"* (`arXiv:2111.03213v1`,
`slicenew.tex` lines 165–171 and 691–724):

1. **Prefix tree extensions and disjoint suffix subtrees**:
   one-bit prefix extensions `extendZero` ($U \mapsto U$) and `extendOne`
   ($U \mapsto U \cup \{i+1\}$), prefix restrictions `restrictFinset`, and the Parseval
   cardinality bound `card_le_glListCap_of_weight_ge` showing that at most
   $\lfloor 4/\tau^2 \rfloor$ distinct prefixes $U \subseteq [i]$ can have normalized Fourier
   suffix weight at least $\tau^2/4$.
2. **Algorithm 1 (`glStep`, `glTracePMF`, `glRunPMF`)**:
   the Kushilevitz–Mansour divide-and-conquer algorithm on the slice maintaining a deduplicated
   candidate list $L_i \subseteq \mathcal{P}([i])$ of size at most `glListCap τ = ⌊4/τ²⌋₊`,
   testing both extensions $U$ and $U \cup \{i+1\}$ at step $i$ via the Section 5
   importance-sampling estimator with per-query accuracy $\varepsilon = \tau^2/4$, and using at most
   `glTotalQueries n τ δ = 2 * glQueryBudget n τ * sampleCount (τ^2 / 4) (δ / glQueryBudget n τ)`
   oracle queries to $f$ on every execution path (`glTotalQueries_le`).
3. **Main theorem (`goldreich_levin_slice`)**:
   for every $k \le n$, $f : \binom{[n]}{k} \to \{-1, 1\}$, $0 < \tau \le 1$, and
   $0 < \delta \le 1$, with probability at least $1 - \delta$ over the internal randomness of
   `glRunPMF`, the output list $L$ satisfies:
   - $|\widehat{f}(U)| \ge \tau \sqrt{\binom{n}{k}} \implies U \in L$, and
   - $U \in L \implies |\widehat{f}(U)| \ge (\tau / 2) \sqrt{\binom{n}{k}}$.
4. **Source erratum witness & concrete benchmark (`gl_errata_line723_counterexample`,
   `gl_concrete_n2_k1_benchmark`)**:
   explicit arithmetic proof that the informal estimation accuracy $(\tau^2/2)\binom{n}{k}$ in
   `slicenew.tex` line 723 does not exclude zero Fourier coefficients under the $w_1 \ge \tau^2/2$
   threshold (whereas $\varepsilon = \tau^2/4$ guarantees both directions), plus a non-vacuous
   evaluation on $n = 2, k = 1$.

## Main declarations

- `Papers.arxiv_2111_03213.glListCap`, `Papers.arxiv_2111_03213.glQueryBudget`,
  `Papers.arxiv_2111_03213.glSamplesPerQuery`, `Papers.arxiv_2111_03213.glTotalQueries`,
  `Papers.arxiv_2111_03213.glTotalQueries_le`: explicit
  $\mathrm{poly}(n, 1/\tau, \log(1/\delta))$ query-complexity bounds.
- `Papers.arxiv_2111_03213.extendZero`, `Papers.arxiv_2111_03213.extendOne`,
  `Papers.arxiv_2111_03213.restrictFinset`,
  `Papers.arxiv_2111_03213.card_le_glListCap_of_weight_ge`: prefix tree operations and Parseval
  branch-width bound.
- `Papers.arxiv_2111_03213.glStep`, `Papers.arxiv_2111_03213.glTracePMF`,
  `Papers.arxiv_2111_03213.glRunPMF`, `Papers.arxiv_2111_03213.goldreich_levin_slice`:
  Algorithm 1 and Theorem 1.2.
- `Papers.arxiv_2111_03213.gl_errata_line723_counterexample`,
  `Papers.arxiv_2111_03213.gl_errata_lines699_701_counterexample`,
  `Papers.arxiv_2111_03213.gl_concrete_n2_k1_benchmark`: erratum counterexamples and concrete
  non-vacuity verification.

## Source correspondence

From Shravas Rao, *"The Fourier Transform of Restrictions of Functions on the Slice"*,
`arXiv:2111.03213v1` (`slicenew.tex`):

- Section 1, Theorem 1.2 (`\label{thm:glslice}`, `slicenew.tex`, lines 165–171) & Section 5
  Algorithm 1 (`slicenew.tex`, lines 691–724), formalized in Section 5's randomized oracle-query
  and sample-complexity model (`PMF` over output lists with candidate-list cap `glListCap` and
  explicit query bound `glTotalQueries_le`): `glStep`, `glTracePMF`, `glRunPMF`,
  `goldreich_levin_slice`, `glTotalQueries_le`.

## Formalization Notes

- **`slicenew.tex`, line 723 (`gl_errata_line723_counterexample`)**: the informal text states that
  estimating each weight to error $(\tau^2/2)\binom{n}{k}$ suffices for Algorithm 1 (which keeps
  sets with $w_1, w_2 \ge \tau^2/2$). However, when $\widehat{f}(U) = 0$ and $\tau = 1$, an
  estimate $w_1 = 1/2$ lies within error $\tau^2/2 = 1/2$ of $0$ and passes $w_1 \ge \tau^2/2$,
  violating $U \in L \implies |\widehat{f}(U)| \ge (\tau/2)\sqrt{\binom{n}{k}}$. Using per-query
  accuracy $\varepsilon = \tau^2/4$ resolves both directions cleanly.
- **`slicenew.tex`, lines 699, 701, 723 (`gl_errata_lines699_701_counterexample`)**: at 0-indexed
  stage $i \in \{0, \ldots, n - 1\}$, lines 699 and 701 write $S \subseteq [n] \setminus [i]$
  instead of $S \subseteq [n] \setminus [i + 1]$ (and line 723 writes $U \cup \{i\} \cup S$ with
  $S \subseteq [n] \setminus [i]$), which includes $i + 1$ in $w_1$ and double-counts suffixes in
  $w_2$; formalized via `extendZero i U` and `extendOne i U : Finset (Fin (i + 1))` with suffixes in
  $[n] \setminus [i + 1]$.
-/

public section

namespace Papers.arxiv_2111_03213

open Finset MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal

/-! ### 1. Algorithm Parameters and Explicit Query-Complexity Bounds -/

/-- Maximum candidate list size `⌊4 / τ ^ 2⌋₊` maintained at each prefix-splitting stage. -/
noncomputable def glListCap (τ : ℝ) : ℕ :=
  ⌊4 / τ ^ 2⌋₊

/-- Upper bound `(glListCap τ : ℝ) ≤ 4 / τ ^ 2` for `0 < τ`. -/
theorem glListCap_cast_le {τ : ℝ} (hτ : 0 < τ) : (glListCap τ : ℝ) ≤ 4 / τ ^ 2 :=
  Nat.floor_le (by positivity)

/-- Upper bound on the total number of prefix-weight estimation calls across all `n`
prefix-splitting stages: `max 1 (2 * n * glListCap τ)`. -/
noncomputable def glQueryBudget (n : ℕ) (τ : ℝ) : ℕ :=
  max 1 (2 * n * glListCap τ)

/-- `1 ≤ glQueryBudget n τ` for all `n` and `τ`. -/
theorem one_le_glQueryBudget (n : ℕ) (τ : ℝ) : 1 ≤ glQueryBudget n τ :=
  Nat.le_max_left _ _

/-- `2 * n * glListCap τ ≤ glQueryBudget n τ`. -/
theorem two_mul_n_mul_glListCap_le_glQueryBudget (n : ℕ) (τ : ℝ) :
    2 * n * glListCap τ ≤ glQueryBudget n τ :=
  Nat.le_max_right _ _

/-- Number of two-query importance samples drawn per prefix-weight estimation call:
`sampleCount (τ ^ 2 / 4) (δ / glQueryBudget n τ)`. -/
noncomputable def glSamplesPerQuery (n : ℕ) (τ δ : ℝ) : ℕ :=
  sampleCount (τ ^ 2 / 4) (δ / glQueryBudget n τ)

/-- Total number of oracle evaluations of `f : BoolSlice n k → ℝ` performed across all `n`
prefix-splitting stages (`2` queries per importance sample, `glSamplesPerQuery n τ δ` samples per
estimation call, and at most `glQueryBudget n τ` estimation calls). -/
noncomputable def glTotalQueries (n : ℕ) (τ δ : ℝ) : ℕ :=
  2 * glQueryBudget n τ * glSamplesPerQuery n τ δ

/-- **Polynomial query-complexity bound**:
for `0 < τ` and `0 < δ ≤ 1`, the total number of oracle queries to `f` satisfies an explicit
$\mathrm{poly}(n, 1/\tau, \log(1/\delta))$ bound
`2 * (1 + 8 * n / τ ^ 2) * (1 + 32 * Real.log (2 * (1 + 8 * n / τ ^ 2) / δ) / τ ^ 4)`. -/
theorem glTotalQueries_le {n : ℕ} {τ δ : ℝ} (hτ : 0 < τ) (hδ0 : 0 < δ) (hδ1 : δ ≤ 1) :
    (glTotalQueries n τ δ : ℝ) ≤
      2 * (1 + 8 * (n : ℝ) / τ ^ 2) *
        (1 + 32 * Real.log (2 * (1 + 8 * (n : ℝ) / τ ^ 2) / δ) / τ ^ 4) := by
  have hQ_pos : (0 : ℝ) < glQueryBudget n τ :=
    Nat.cast_pos.mpr (lt_of_lt_of_le Nat.zero_lt_one (one_le_glQueryBudget n τ))
  have hQ_le : (glQueryBudget n τ : ℝ) ≤ 1 + 8 * (n : ℝ) / τ ^ 2 := by
    rw [glQueryBudget, Nat.cast_max, Nat.cast_one]
    have h8 : 0 ≤ 8 * (n : ℝ) / τ ^ 2 := by positivity
    refine max_le (by linarith) ?_
    push_cast
    calc 2 * (n : ℝ) * (glListCap τ : ℝ)
        ≤ 2 * (n : ℝ) * (4 / τ ^ 2) := by gcongr; exact glListCap_cast_le hτ
      _ = 8 * (n : ℝ) / τ ^ 2 := by ring
      _ ≤ 1 + 8 * (n : ℝ) / τ ^ 2 := by linarith
  have hε_pos : 0 < τ ^ 2 / 4 := by positivity
  have hδ'_pos : 0 < δ / glQueryBudget n τ := div_pos hδ0 hQ_pos
  have h1_le_Q : (1 : ℝ) ≤ glQueryBudget n τ :=
    Nat.one_le_cast.mpr (one_le_glQueryBudget n τ)
  have h2d : 1 < 2 / (δ / glQueryBudget n τ) := by
    rw [one_lt_div hδ'_pos]
    have hle : δ / glQueryBudget n τ ≤ 1 := (div_le_one hQ_pos).mpr (hδ1.trans h1_le_Q)
    linarith
  have hlog_nonneg : 0 ≤ Real.log (2 / (δ / glQueryBudget n τ)) := (Real.log_pos h2d).le
  have hm_le : (glSamplesPerQuery n τ δ : ℝ) ≤
      1 + 32 * Real.log (2 * (1 + 8 * (n : ℝ) / τ ^ 2) / δ) / τ ^ 4 := by
    rw [glSamplesPerQuery, sampleCount_def, Nat.cast_max, Nat.cast_one]
    have hrhs_pos : 0 ≤ 32 * Real.log (2 * (1 + 8 * (n : ℝ) / τ ^ 2) / δ) / τ ^ 4 := by
      have : 0 ≤ Real.log (2 * (1 + 8 * (n : ℝ) / τ ^ 2) / δ) :=
        hlog_nonneg.trans (Real.log_le_log (div_pos (by norm_num) hδ'_pos) (by
          have heq : 2 / (δ / (glQueryBudget n τ : ℝ)) = 2 * (glQueryBudget n τ : ℝ) / δ := by
            field_simp [hδ0.ne', hQ_pos.ne']
          rw [heq]; gcongr))
      positivity
    refine max_le (by linarith) ?_
    have hceil : (⌈2 * Real.log (2 / (δ / glQueryBudget n τ)) / (τ ^ 2 / 4) ^ 2⌉₊ : ℝ) ≤
        2 * Real.log (2 / (δ / glQueryBudget n τ)) / (τ ^ 2 / 4) ^ 2 + 1 :=
      (Nat.ceil_lt_add_one (by positivity)).le
    have hlog_le : Real.log (2 / (δ / glQueryBudget n τ)) ≤
        Real.log (2 * (1 + 8 * (n : ℝ) / τ ^ 2) / δ) := by
      refine Real.log_le_log (div_pos (by norm_num) hδ'_pos) ?_
      have heq : 2 / (δ / (glQueryBudget n τ : ℝ)) = 2 * (glQueryBudget n τ : ℝ) / δ := by
        field_simp [hδ0.ne', hQ_pos.ne']
      rw [heq]
      gcongr
    have hfrac : 2 * Real.log (2 / (δ / glQueryBudget n τ)) / (τ ^ 2 / 4) ^ 2 =
        32 * Real.log (2 / (δ / glQueryBudget n τ)) / τ ^ 4 := by
      field_simp [hτ.ne']
      ring
    calc (⌈2 * Real.log (2 / (δ / glQueryBudget n τ)) / (τ ^ 2 / 4) ^ 2⌉₊ : ℝ)
        ≤ 2 * Real.log (2 / (δ / glQueryBudget n τ)) / (τ ^ 2 / 4) ^ 2 + 1 := hceil
      _ = 1 + 32 * Real.log (2 / (δ / glQueryBudget n τ)) / τ ^ 4 := by linarith
      _ ≤ 1 + 32 * Real.log (2 * (1 + 8 * (n : ℝ) / τ ^ 2) / δ) / τ ^ 4 := by gcongr
  rw [glTotalQueries]
  push_cast
  have hm_nonneg : 0 ≤ (glSamplesPerQuery n τ δ : ℝ) := Nat.cast_nonneg _
  have hrhs_nonneg : 0 ≤ 1 + 32 * Real.log (2 * (1 + 8 * (n : ℝ) / τ ^ 2) / δ) / τ ^ 4 :=
    hm_nonneg.trans hm_le
  calc 2 * (glQueryBudget n τ : ℝ) * (glSamplesPerQuery n τ δ : ℝ)
      ≤ 2 * (1 + 8 * (n : ℝ) / τ ^ 2) *
          (1 + 32 * Real.log (2 * (1 + 8 * (n : ℝ) / τ ^ 2) / δ) / τ ^ 4) := by
        gcongr

/-! ### 2. Prefix Extensions, Prefix Restrictions, and Parseval Branch-Width Bound -/

/-- Zero-extension $U \mapsto U \subseteq [i+1]$ of a prefix subset `U : Finset (Fin i)`. -/
def extendZero (i : ℕ) (U : Finset (Fin i)) : Finset (Fin (i + 1)) :=
  liftFinset U

/-- One-extension $U \mapsto U \cup \{i+1\} \subseteq [i+1]$ of a prefix subset
`U : Finset (Fin i)`. -/
def extendOne (i : ℕ) (U : Finset (Fin i)) : Finset (Fin (i + 1)) :=
  insert (Fin.last i) (liftFinset U)

private theorem eraseLast_extendZero {i : ℕ} (U : Finset (Fin i)) :
    eraseLast (extendZero i U) = U :=
  eraseLast_liftFinset U

private theorem eraseLast_extendOne {i : ℕ} (U : Finset (Fin i)) :
    eraseLast (extendOne i U) = U := by
  ext x
  simp [extendOne]

private theorem last_notMem_extendZero {i : ℕ} (U : Finset (Fin i)) :
    Fin.last i ∉ extendZero i U :=
  last_notMem_liftFinset U

private theorem last_mem_extendOne {i : ℕ} (U : Finset (Fin i)) :
    Fin.last i ∈ extendOne i U :=
  mem_insert_self _ _

private theorem extendZero_ne_extendOne {i : ℕ} (U₁ U₂ : Finset (Fin i)) :
    extendZero i U₁ ≠ extendOne i U₂ := by
  intro h
  have hm := last_mem_extendOne U₂
  rw [← h] at hm
  exact last_notMem_extendZero U₁ hm

private theorem extendZero_injective (i : ℕ) : Function.Injective (extendZero i) :=
  fun U₁ U₂ h ↦ by rw [← eraseLast_extendZero U₁, h, eraseLast_extendZero U₂]

private theorem extendOne_injective (i : ℕ) : Function.Injective (extendOne i) :=
  fun U₁ U₂ h ↦ by rw [← eraseLast_extendOne U₁, h, eraseLast_extendOne U₂]

/-- Restriction $S \cap [i]$ of a subset `S : Finset (Fin n)` to the first `i` coordinates
(`hi : i ≤ n`). -/
def restrictFinset {n i : ℕ} (hi : i ≤ n) (S : Finset (Fin n)) : Finset (Fin i) :=
  univ.filter fun u : Fin i ↦ Fin.castLE hi u ∈ S

@[simp]
theorem restrictFinset_zero {n : ℕ} (S : Finset (Fin n)) :
    restrictFinset (Nat.zero_le n) S = ∅ := by
  ext u; exact Fin.elim0 u

@[simp]
theorem restrictFinset_self {n : ℕ} (S : Finset (Fin n)) :
    restrictFinset (le_refl n) S = S := by
  ext u; simp [restrictFinset]

/-- Step-by-step prefix update when `⟨i, hi⟩ ∉ S`. -/
theorem restrictFinset_succ_of_notMem {n i : ℕ} (hi : i < n) {S : Finset (Fin n)}
    (hmem : (⟨i, hi⟩ : Fin n) ∉ S) :
    restrictFinset hi S = extendZero i (restrictFinset hi.le S) := by
  ext x
  refine Fin.lastCases ?_ (fun u ↦ ?_) x
  · have hlast : Fin.castLE hi (Fin.last i) = ⟨i, hi⟩ := by ext; rfl
    simp [restrictFinset, hlast, hmem, last_notMem_extendZero]
  · have hcs : Fin.castLE hi u.castSucc = Fin.castLE hi.le u := by ext; rfl
    simp [restrictFinset, extendZero, mem_liftFinset, hcs]

/-- Step-by-step prefix update when `⟨i, hi⟩ ∈ S`. -/
theorem restrictFinset_succ_of_mem {n i : ℕ} (hi : i < n) {S : Finset (Fin n)}
    (hmem : (⟨i, hi⟩ : Fin n) ∈ S) :
    restrictFinset hi S = extendOne i (restrictFinset hi.le S) := by
  ext x
  refine Fin.lastCases ?_ (fun u ↦ ?_) x
  · have hlast : Fin.castLE hi (Fin.last i) = ⟨i, hi⟩ := by ext; rfl
    simp [restrictFinset, hlast, hmem, last_mem_extendOne]
  · have hcs : Fin.castLE hi u.castSucc = Fin.castLE hi.le u := by ext; rfl
    simp [restrictFinset, extendOne, mem_liftFinset, hcs]

/-- Every subset `S : Finset (Fin n)` lies in the suffix subtree above `restrictFinset hi S`,
so `boolSliceFourierCoeff f S ^ 2 / n.choose k ≤ prefixFourierWeight hi f (restrictFinset hi S)`. -/
theorem coeff_sq_div_choose_le_prefixFourierWeight {n k i : ℕ} (hi : i ≤ n)
    (f : BoolSlice n k → ℝ) (S : Finset (Fin n)) :
    boolSliceFourierCoeff f S ^ 2 / (n.choose k : ℝ) ≤
      prefixFourierWeight hi f (restrictFinset hi S) := by
  let T : Finset (Fin n) := S.filter fun a : Fin n ↦ i ≤ a.val
  have hT_mem : T ∈ (univ.filter fun a : Fin n ↦ i ≤ a.val).powerset := by
    rw [mem_powerset]
    intro a ha
    simp only [T, mem_filter] at ha ⊢
    exact ⟨mem_univ a, ha.2⟩
  have hS_eq : (restrictFinset hi S).map (Fin.castLEEmb hi) ∪ T = S := by
    ext a
    simp only [mem_union, mem_map, mem_filter, mem_univ, true_and, restrictFinset,
      Fin.coe_castLEEmb, T]
    constructor
    · rintro (⟨u, hu, rfl⟩ | ⟨haS, _⟩)
      · exact hu
      · exact haS
    · intro haS
      by_cases hlt : a.val < i
      · left
        refine ⟨⟨a.val, hlt⟩, ?_, by ext; rfl⟩
        have hcast : Fin.castLE hi ⟨a.val, hlt⟩ = a := by ext; rfl
        rwa [hcast]
      · right
        exact ⟨haS, by omega⟩
  rw [prefixFourierWeight_def, div_eq_inv_mul, one_div]
  gcongr
  calc boolSliceFourierCoeff f S ^ 2
      = boolSliceFourierCoeff f ((restrictFinset hi S).map (Fin.castLEEmb hi) ∪ T) ^ 2 := by
        rw [hS_eq]
    _ ≤ ∑ T' ∈ (univ.filter fun a : Fin n ↦ i ≤ a.val).powerset,
          boolSliceFourierCoeff f ((restrictFinset hi S).map (Fin.castLEEmb hi) ∪ T') ^ 2 :=
        single_le_sum
          (f := fun T' ↦
            boolSliceFourierCoeff f ((restrictFinset hi S).map (Fin.castLEEmb hi) ∪ T') ^ 2)
          (fun _ _ ↦ sq_nonneg _) hT_mem

/-- At `i = 0` and `k ≤ n`, for `f : BoolSlice n k → {-1, 1}`,
`prefixFourierWeight` at `∅` is `1`. -/
theorem prefixFourierWeight_zero {n k : ℕ} (hk : k ≤ n) {f : BoolSlice n k → ℝ}
    (hf : ∀ x, f x = 1 ∨ f x = -1) :
    prefixFourierWeight (Nat.zero_le n) f ∅ = 1 := by
  rw [prefixFourierWeight_def]
  have hsuf : (univ.filter fun a : Fin n ↦ 0 ≤ a.val).powerset = univ := by
    ext A; simp
  have hempty : ∀ T : Finset (Fin n),
      (∅ : Finset (Fin 0)).map (Fin.castLEEmb (Nat.zero_le n)) ∪ T = T := by
    intro T; simp
  simp_rw [hsuf, hempty]
  rw [sum_boolSliceFourierCoeff_sq_of_pm_one hf]
  have hpos : (n.choose k : ℝ) ≠ 0 := (Nat.cast_pos.mpr (Nat.choose_pos hk)).ne'
  field_simp [hpos]

/-- At `i = n`, `prefixFourierWeight (le_refl n) f U` collapses to the single Fourier energy
`boolSliceFourierCoeff f U ^ 2 / n.choose k`. -/
theorem prefixFourierWeight_self {n k : ℕ} (f : BoolSlice n k → ℝ) (U : Finset (Fin n)) :
    prefixFourierWeight (le_refl n) f U =
      boolSliceFourierCoeff f U ^ 2 / (n.choose k : ℝ) := by
  rw [prefixFourierWeight_def]
  have hsuf : (univ.filter fun a : Fin n ↦ n ≤ a.val) = ∅ := by
    ext a
    simp [not_le.mpr a.2]
  rw [hsuf, powerset_empty, sum_singleton]
  have hmap : U.map (Fin.castLEEmb (le_refl n)) ∪ ∅ = U := by
    ext a; simp
  rw [hmap, one_div, inv_mul_eq_div]

/-- **Parseval branch-width bound**: for `k ≤ n`, `i ≤ n`, `f : BoolSlice n k → {-1, 1}`, and
`0 < τ`, any finite set `ℱ` of prefix subsets `U : Finset (Fin i)` each having
`prefixFourierWeight hi f U ≥ τ ^ 2 / 4` has cardinality at most `glListCap τ`. -/
theorem card_le_glListCap_of_weight_ge {n k i : ℕ} (hk : k ≤ n) (hi : i ≤ n)
    {f : BoolSlice n k → ℝ} (hf : ∀ x, f x = 1 ∨ f x = -1) {τ : ℝ} (hτ : 0 < τ)
    (ℱ : Finset (Finset (Fin i)))
    (hℱ : ∀ U ∈ ℱ, τ ^ 2 / 4 ≤ prefixFourierWeight hi f U) :
    #ℱ ≤ glListCap τ := by
  let suf : Finset (Fin n) := univ.filter fun a : Fin n ↦ i ≤ a.val
  let sub : Finset (Fin i) → Finset (Finset (Fin n)) := fun U ↦
    suf.powerset.image (fun T ↦ U.map (Fin.castLEEmb hi) ∪ T)
  have hinj_T : ∀ U : Finset (Fin i),
      Set.InjOn (fun T ↦ U.map (Fin.castLEEmb hi) ∪ T) (suf.powerset : Set (Finset (Fin n))) := by
    intro U T₁ hT₁ T₂ hT₂ heq
    rw [Finset.mem_coe, mem_powerset] at hT₁ hT₂
    ext a
    have ha_iff := Finset.ext_iff.mp heq a
    simp only [mem_union, mem_map, Fin.coe_castLEEmb] at ha_iff
    by_cases hai : i ≤ a.val
    · have hnot1 : ¬ ∃ u : Fin i, Fin.castLE hi u = a := by
        rintro ⟨u, rfl⟩; exact absurd u.2 (not_lt.mpr hai)
      tauto
    · have hnotT1 : a ∉ T₁ := fun h ↦ hai (by simpa [suf] using hT₁ h)
      have hnotT2 : a ∉ T₂ := fun h ↦ hai (by simpa [suf] using hT₂ h)
      tauto
  have hdisj : (ℱ : Set (Finset (Fin i))).PairwiseDisjoint sub := by
    intro U₁ _ U₂ _ hne
    simp only [Function.onFun]
    rw [disjoint_left]
    intro A hA1 hA2
    simp only [sub, mem_image, mem_powerset] at hA1 hA2
    rcases hA1 with ⟨T₁, hT₁, rfl⟩
    rcases hA2 with ⟨T₂, hT₂, heq⟩
    apply hne
    ext u
    have hu_iff := Finset.ext_iff.mp heq (Fin.castLE hi u)
    simp only [mem_union, mem_map, Fin.coe_castLEEmb] at hu_iff
    have hnot1 : Fin.castLE hi u ∉ T₁ := fun h ↦ by
      have hm := hT₁ h
      simp only [suf, mem_filter, mem_univ, true_and] at hm
      exact absurd u.2 (not_lt.mpr hm)
    have hnot2 : Fin.castLE hi u ∉ T₂ := fun h ↦ by
      have hm := hT₂ h
      simp only [suf, mem_filter, mem_univ, true_and] at hm
      exact absurd u.2 (not_lt.mpr hm)
    constructor
    · intro hu1
      rcases (hu_iff.mpr (Or.inl ⟨u, hu1, rfl⟩)) with ⟨u', hu2, hcast⟩ | h2
      · exact (Fin.castLE_inj.mp hcast) ▸ hu2
      · exact absurd h2 hnot2
    · intro hu2
      rcases (hu_iff.mp (Or.inl ⟨u, hu2, rfl⟩)) with ⟨u', hu1, hcast⟩ | h1
      · exact (Fin.castLE_inj.mp hcast) ▸ hu1
      · exact absurd h1 hnot1
  have hsub_sum : ∀ U : Finset (Fin i),
      ∑ A ∈ sub U, boolSliceFourierCoeff f A ^ 2 =
        ∑ T ∈ suf.powerset, boolSliceFourierCoeff f (U.map (Fin.castLEEmb hi) ∪ T) ^ 2 :=
    fun U ↦ sum_image (hinj_T U)
  have hpos_nk : 0 < (n.choose k : ℝ) := Nat.cast_pos.mpr (Nat.choose_pos hk)
  have hsum_le : (#ℱ : ℝ) * (τ ^ 2 / 4) ≤ 1 := by
    calc (#ℱ : ℝ) * (τ ^ 2 / 4)
        = ∑ _U ∈ ℱ, (τ ^ 2 / 4) := by simp [nsmul_eq_mul]
      _ ≤ ∑ U ∈ ℱ, prefixFourierWeight hi f U := sum_le_sum hℱ
      _ = (1 / (n.choose k : ℝ)) *
            ∑ U ∈ ℱ, ∑ A ∈ sub U, boolSliceFourierCoeff f A ^ 2 := by
          dsimp only [suf] at hsub_sum
          simp_rw [prefixFourierWeight_def, hsub_sum, ← Finset.mul_sum]
      _ = (1 / (n.choose k : ℝ)) *
            ∑ A ∈ ℱ.biUnion sub, boolSliceFourierCoeff f A ^ 2 := by
          rw [sum_biUnion hdisj]
      _ ≤ (1 / (n.choose k : ℝ)) *
            ∑ A : Finset (Fin n), boolSliceFourierCoeff f A ^ 2 :=
          mul_le_mul_of_nonneg_left
            (sum_le_univ_sum_of_nonneg (s := ℱ.biUnion sub)
              (f := fun A ↦ boolSliceFourierCoeff f A ^ 2) (fun _ ↦ sq_nonneg _))
            (by positivity)
      _ = 1 := by
          rw [sum_boolSliceFourierCoeff_sq_of_pm_one hf]
          field_simp [hpos_nk.ne']
  have hτ2 : 0 < τ ^ 2 / 4 := by positivity
  have hcard_le : (#ℱ : ℝ) ≤ 4 / τ ^ 2 := by
    have hmul : (#ℱ : ℝ) * τ ^ 2 ≤ 4 := by linarith
    exact (le_div_iff₀ (sq_pos_of_pos hτ)).mpr hmul
  exact Nat.le_floor hcard_le

/-! ### 3. Prefix-Splitting Step, Probabilistic Trace, and Theorem 1.2 -/

/-- Candidate subset tested at slot `(j, b)` during prefix-splitting step `i`: returns
`some (extendZero i L[j])` when `b = false` and `j < L.length`, `some (extendOne i L[j])` when
`b = true` and `j < L.length`, and `none` when `j ≥ L.length`. -/
def glStepCand (B i : ℕ) (L : List (Finset (Fin i))) (j : Fin B) (b : Bool) :
    Option (Finset (Fin (i + 1))) :=
  if hj : j.1 < L.length then
    some (if b then extendOne i L[j.1] else extendZero i L[j.1])
  else
    none

/-- Single prefix-splitting stage: tests both extensions `extendZero i U` (`b = false`) and
`extendOne i U` (`b = true`) for each active element `U = L[j]` (`j < L.length`), retains those
whose estimated prefix Fourier weight `w j b` is at least `τ ^ 2 / 2`, deduplicates, and caps the
list length at `B`. -/
noncomputable def glStep (B : ℕ) (τ : ℝ) (i : ℕ) (w : Fin B → Bool → ℝ)
    (L : List (Finset (Fin i))) : List (Finset (Fin (i + 1))) :=
  (((List.finRange B).flatMap fun j ↦
      (if w j false ≥ τ ^ 2 / 2 then
        match glStepCand B i L j false with | some V => [V] | none => []
      else []) ++
      (if w j true ≥ τ ^ 2 / 2 then
        match glStepCand B i L j true with | some V => [V] | none => []
      else [])).dedup).take B

/-- Every output of `glStep B τ i w L` is duplicate-free on every execution path. -/
theorem glStep_nodup (B : ℕ) (τ : ℝ) (i : ℕ) (w : Fin B → Bool → ℝ)
    (L : List (Finset (Fin i))) :
    (glStep B τ i w L).Nodup :=
  (List.nodup_dedup _).take

/-- Every output of `glStep B τ i w L` has length at most `B` on every execution path. -/
theorem glStep_length_le (B : ℕ) (τ : ℝ) (i : ℕ) (w : Fin B → Bool → ℝ)
    (L : List (Finset (Fin i))) :
    (glStep B τ i w L).length ≤ B :=
  List.length_take_le _ _

private theorem mem_glStep_raw_iff {B : ℕ} {τ : ℝ} {i : ℕ} {w : Fin B → Bool → ℝ}
    {L : List (Finset (Fin i))} {V : Finset (Fin (i + 1))} :
    V ∈ ((List.finRange B).flatMap fun j ↦
      (if w j false ≥ τ ^ 2 / 2 then
        match glStepCand B i L j false with | some V => [V] | none => []
      else []) ++
      (if w j true ≥ τ ^ 2 / 2 then
        match glStepCand B i L j true with | some V => [V] | none => []
      else [])).dedup ↔
      ∃ (j : Fin B) (b : Bool),
        glStepCand B i L j b = some V ∧ w j b ≥ τ ^ 2 / 2 := by
  rw [List.mem_dedup, List.mem_flatMap]
  constructor
  · rintro ⟨j, _, hjmem⟩
    rw [List.mem_append] at hjmem
    rcases hjmem with h0 | h1
    · split_ifs at h0 with hw0
      · cases hcand : glStepCand B i L j false with
        | none => simp [hcand] at h0
        | some V₀ =>
          simp only [hcand, List.mem_singleton] at h0
          subst h0
          exact ⟨j, false, hcand, hw0⟩
      · simp at h0
    · split_ifs at h1 with hw1
      · cases hcand : glStepCand B i L j true with
        | none => simp [hcand] at h1
        | some V₁ =>
          simp only [hcand, List.mem_singleton] at h1
          subst h1
          exact ⟨j, true, hcand, hw1⟩
      · simp at h1
  · rintro ⟨j, b, hcand, hw⟩
    refine ⟨j, List.mem_finRange j, List.mem_append.mpr ?_⟩
    cases b
    · left
      rw [ite_eq_left_iff.mpr (fun h ↦ absurd hw h), hcand]
      simp
    · right
      rw [ite_eq_left_iff.mpr (fun h ↦ absurd hw h), hcand]
      simp

/-- Inductive step invariant for `glStep` when all estimates at stage `i` are within
`< τ ^ 2 / 4` of the true `prefixFourierWeight`. -/
theorem glStep_invariant {n k i : ℕ} (hk : k ≤ n) (hi : i < n)
    {f : BoolSlice n k → ℝ} (hf : ∀ x, f x = 1 ∨ f x = -1)
    {τ : ℝ} (hτ0 : 0 < τ)
    {L : List (Finset (Fin i))} (hL_len : L.length ≤ glListCap τ)
    (hL_heavy : ∀ S : Finset (Fin n),
      |boolSliceFourierCoeff f S| ≥ τ * Real.sqrt (n.choose k : ℝ) → restrictFinset hi.le S ∈ L)
    {w : Fin (glListCap τ) → Bool → ℝ}
    (hw_good : ∀ (j : Fin (glListCap τ)) (b : Bool) (V : Finset (Fin (i + 1))),
      glStepCand (glListCap τ) i L j b = some V →
        |w j b - prefixFourierWeight hi f V| < τ ^ 2 / 4) :
    (∀ V ∈ glStep (glListCap τ) τ i w L,
      τ ^ 2 / 4 ≤ prefixFourierWeight hi f V) ∧
    (∀ S : Finset (Fin n),
      |boolSliceFourierCoeff f S| ≥ τ * Real.sqrt (n.choose k : ℝ) →
        restrictFinset hi S ∈ glStep (glListCap τ) τ i w L) := by
  let B := glListCap τ
  set raw := ((List.finRange B).flatMap fun j ↦
      (if w j false ≥ τ ^ 2 / 2 then
        match glStepCand B i L j false with | some V => [V] | none => []
      else []) ++
      (if w j true ≥ τ ^ 2 / 2 then
        match glStepCand B i L j true with | some V => [V] | none => []
      else [])).dedup
  have hraw_nodup : raw.Nodup := List.nodup_dedup _
  have hraw_wt : ∀ V ∈ raw, τ ^ 2 / 4 ≤ prefixFourierWeight hi f V := by
    intro V hV
    rcases mem_glStep_raw_iff.mp hV with ⟨j, b, hcand, hge⟩
    have herr := hw_good j b V hcand
    rw [abs_lt] at herr
    linarith
  have hraw_len : raw.length ≤ B := by
    have hcard := card_le_glListCap_of_weight_ge hk hi hf hτ0 raw.toFinset
      (fun V hV ↦ hraw_wt V (List.mem_toFinset.mp hV))
    rwa [List.toFinset_card_of_nodup hraw_nodup] at hcard
  have hstep_eq : glStep B τ i w L = raw :=
    List.take_of_length_le hraw_len
  change (∀ V ∈ glStep B τ i w L, τ ^ 2 / 4 ≤ prefixFourierWeight hi f V) ∧
    (∀ S : Finset (Fin n),
      |boolSliceFourierCoeff f S| ≥ τ * Real.sqrt (n.choose k : ℝ) →
        restrictFinset hi S ∈ glStep B τ i w L)
  rw [hstep_eq]
  refine ⟨hraw_wt, fun S hS ↦ ?_⟩
  have hU_mem : restrictFinset hi.le S ∈ L := hL_heavy S hS
  rcases List.mem_iff_getElem.mp hU_mem with ⟨idx, hidx_lt, hU_eq⟩
  let j : Fin B := ⟨idx, lt_of_lt_of_le hidx_lt hL_len⟩
  have hnk_pos : 0 < (n.choose k : ℝ) := Nat.cast_pos.mpr (Nat.choose_pos hk)
  have hS_wt : τ ^ 2 ≤ prefixFourierWeight hi f (restrictFinset hi S) := by
    have hsq : τ ^ 2 * (n.choose k : ℝ) ≤ boolSliceFourierCoeff f S ^ 2 := by
      have habs : 0 ≤ τ * Real.sqrt (n.choose k : ℝ) := by positivity
      calc τ ^ 2 * (n.choose k : ℝ)
          = (τ * Real.sqrt (n.choose k : ℝ)) ^ 2 := by
            rw [mul_pow, Real.sq_sqrt hnk_pos.le]
        _ ≤ |boolSliceFourierCoeff f S| ^ 2 := pow_le_pow_left₀ habs hS 2
        _ = boolSliceFourierCoeff f S ^ 2 := sq_abs _
    have hdiv : τ ^ 2 ≤ boolSliceFourierCoeff f S ^ 2 / (n.choose k : ℝ) :=
      (le_div_iff₀ hnk_pos).mpr hsq
    exact hdiv.trans (coeff_sq_div_choose_le_prefixFourierWeight hi f S)
  rw [mem_glStep_raw_iff]
  by_cases hmem : (⟨i, hi⟩ : Fin n) ∈ S
  · refine ⟨j, true, ?_, ?_⟩
    · simp only [glStepCand, dite_eq_left_iff.mpr (fun h ↦ absurd hidx_lt h), ↓reduceIte, hU_eq, j]
      rw [restrictFinset_succ_of_mem hi hmem]
    · have hcand : glStepCand B i L j true = some (restrictFinset hi S) := by
        simp only [glStepCand, dite_eq_left_iff.mpr (fun h ↦ absurd hidx_lt h),
          ↓reduceIte, hU_eq, j]
        rw [restrictFinset_succ_of_mem hi hmem]
      have herr := hw_good j true (restrictFinset hi S) hcand
      rw [abs_lt] at herr
      linarith
  · refine ⟨j, false, ?_, ?_⟩
    · simp only [glStepCand, dite_eq_left_iff.mpr (fun h ↦ absurd hidx_lt h),
        Bool.false_eq_true, ↓reduceIte, hU_eq, j]
      rw [restrictFinset_succ_of_notMem hi hmem]
    · have hcand : glStepCand B i L j false = some (restrictFinset hi S) := by
        simp only [glStepCand, dite_eq_left_iff.mpr (fun h ↦ absurd hidx_lt h),
          Bool.false_eq_true, ↓reduceIte, hU_eq, j]
        rw [restrictFinset_succ_of_notMem hi hmem]
      have herr := hw_good j false (restrictFinset hi S) hcand
      rw [abs_lt] at herr
      linarith

/-- Product PMF generating all `2 * glListCap τ` empirical-mean estimates at prefix-splitting
stage `i` from independent blocks of `m` importance samples. -/
noncomputable def glStepOraclePMF {n k i : ℕ} (hk : k ≤ n) (hi : i < n)
    (τ : ℝ) (m : ℕ) (f : BoolSlice n k → ℝ) (L : List (Finset (Fin i))) :
    PMF (Fin (glListCap τ) × Bool → ℝ) :=
  let B := glListCap τ
  let target : Fin B × Bool → Finset (Fin (i + 1)) := fun jb ↦
    match glStepCand B i L jb.1 jb.2 with
    | some V => V
    | none => ∅
  (PMF.ofFintype (fun ω : Fin B × Bool → Fin m → SingleSample n k (i + 1) ↦
    ∏ jb : Fin B × Bool, ∏ r : Fin m,
      samplePMF n k (i + 1) hk hi (target jb) (ω jb r)) (by
    rw [← Fintype.prod_sum (fun jb (y : Fin m → SingleSample n k (i + 1)) ↦
      ∏ r : Fin m, samplePMF n k (i + 1) hk hi (target jb) (y r))]
    refine Finset.prod_eq_one fun jb _ ↦ ?_
    rw [← Fintype.prod_sum]
    refine Finset.prod_eq_one fun r _ ↦ ?_
    simpa using (samplePMF n k (i + 1) hk hi (target jb)).tsum_coe)).map
    (fun ω (jb : Fin B × Bool) ↦
      empiricalMean m (sampleVal hi f (target jb)) (ω jb))

/-- Failure probability bound for a single step `i` of `glStepOraclePMF`: the probability that
any active slot `(j, b)` has estimation error `≥ τ ^ 2 / 4` is at most
`(2 * glListCap τ : ℝ) * (2 * Real.exp (- (m : ℝ) * (τ ^ 2 / 4) ^ 2 / 2))`. -/
theorem glStepOraclePMF_bad_prob_le {n k i : ℕ} (hk : k ≤ n) (hi : i < n)
    {f : BoolSlice n k → ℝ} (hf : ∀ x, |f x| ≤ 1)
    {τ : ℝ} (hτ : 0 < τ) {m : ℕ} (hm : 1 ≤ m) (L : List (Finset (Fin i))) :
    let B := glListCap τ
    let : MeasurableSpace (Fin B × Bool → ℝ) := ⊤
    ((glStepOraclePMF hk hi τ m f L).toMeasure).real
      {w | ¬ ∀ (j : Fin B) (b : Bool) (V : Finset (Fin (i + 1))),
        glStepCand B i L j b = some V →
          |w (j, b) - prefixFourierWeight hi f V| < τ ^ 2 / 4} ≤
      (2 * B : ℝ) * (2 * Real.exp (- (m : ℝ) * (τ ^ 2 / 4) ^ 2 / 2)) := by
  let B := glListCap τ
  let _ : MeasurableSpace (Fin B × Bool → ℝ) := ⊤
  have _ : MeasurableSingletonClass (Fin B × Bool → ℝ) := ⟨fun _ ↦ trivial⟩
  let _ : MeasurableSpace (SingleSample n k (i + 1)) := ⊤
  have _ : MeasurableSingletonClass (SingleSample n k (i + 1)) := ⟨fun _ ↦ trivial⟩
  let target : Fin B × Bool → Finset (Fin (i + 1)) := fun jb ↦
    match glStepCand B i L jb.1 jb.2 with
    | some V => V
    | none => ∅
  let prodPMF : PMF (Fin B × Bool → Fin m → SingleSample n k (i + 1)) :=
    PMF.ofFintype (fun ω ↦ ∏ jb : Fin B × Bool, ∏ r : Fin m,
      samplePMF n k (i + 1) hk hi (target jb) (ω jb r)) (by
      rw [← Fintype.prod_sum (fun jb (y : Fin m → SingleSample n k (i + 1)) ↦
        ∏ r : Fin m, samplePMF n k (i + 1) hk hi (target jb) (y r))]
      refine Finset.prod_eq_one fun jb _ ↦ ?_
      rw [← Fintype.prod_sum]
      refine Finset.prod_eq_one fun r _ ↦ ?_
      simpa using (samplePMF n k (i + 1) hk hi (target jb)).tsum_coe)
  let eval : (Fin B × Bool → Fin m → SingleSample n k (i + 1)) → (Fin B × Bool → ℝ) :=
    fun ω jb ↦ empiricalMean m (sampleVal hi f (target jb)) (ω jb)
  let badSlot : Fin B × Bool → Set (Fin B × Bool → Fin m → SingleSample n k (i + 1)) :=
    fun jb ↦ {ω | τ ^ 2 / 4 ≤ |eval ω jb - prefixFourierWeight hi f (target jb)|}
  have hsub : eval ⁻¹'
      {w | ¬ ∀ (j : Fin B) (b : Bool) (V : Finset (Fin (i + 1))),
        glStepCand B i L j b = some V →
          |w (j, b) - prefixFourierWeight hi f V| < τ ^ 2 / 4} ⊆
      ⋃ jb : Fin B × Bool, badSlot jb := by
    intro ω hω
    simp only [Set.mem_preimage, Set.mem_ofPred_eq, not_forall, not_lt] at hω ⊢
    rcases hω with ⟨j, b, V, hcand, herr⟩
    rw [Set.mem_iUnion]
    refine ⟨(j, b), ?_⟩
    simp only [badSlot, Set.mem_ofPred_eq, target, hcand]
    exact herr
  have hmap_eq : ((glStepOraclePMF hk hi τ m f L).toMeasure).real
      {w | ¬ ∀ (j : Fin B) (b : Bool) (V : Finset (Fin (i + 1))),
        glStepCand B i L j b = some V →
          |w (j, b) - prefixFourierWeight hi f V| < τ ^ 2 / 4} =
      prodPMF.toMeasure.real (eval ⁻¹'
        {w | ¬ ∀ (j : Fin B) (b : Bool) (V : Finset (Fin (i + 1))),
          glStepCand B i L j b = some V →
            |w (j, b) - prefixFourierWeight hi f V| < τ ^ 2 / 4}) := by
    change ((prodPMF.map eval).toMeasure).real _ = _
    rw [Measure.real, Measure.real,
      PMF.toMeasure_map_apply _ _ _ (measurable_of_finite _) (MeasurableSet.of_discrete)]
  dsimp only
  rw [hmap_eq]
  have hslot_prob : ∀ jb : Fin B × Bool,
      prodPMF.toMeasure.real (badSlot jb) ≤
        2 * Real.exp (- (m : ℝ) * (τ ^ 2 / 4) ^ 2 / 2) := by
    intro jb
    let μ_jb : Measure (Fin m → SingleSample n k (i + 1)) :=
      Measure.pi (fun _ : Fin m ↦ (samplePMF n k (i + 1) hk hi (target jb)).toMeasure)
    have hmarg : prodPMF.toMeasure.real (badSlot jb) =
        μ_jb.real {τs | τ ^ 2 / 4 ≤
          |empiricalMean m (sampleVal hi f (target jb)) τs -
            prefixFourierWeight hi f (target jb)|} := by
      classical
      rw [Measure.real, Measure.real, PMF.toMeasure_apply]
      swap; · exact MeasurableSet.of_discrete
      have htsum : ∑' ω : Fin B × Bool → Fin m → SingleSample n k (i + 1),
          (badSlot jb).indicator prodPMF ω =
          ∑ ω ∈ univ.filter (fun ω ↦ ω jb ∈ {τs | τ ^ 2 / 4 ≤
            |empiricalMean m (sampleVal hi f (target jb)) τs -
              prefixFourierWeight hi f (target jb)|}),
            prodPMF ω := by
        rw [tsum_eq_sum (s := univ.filter fun ω ↦ ω jb ∈ {τs | τ ^ 2 / 4 ≤
          |empiricalMean m (sampleVal hi f (target jb)) τs -
            prefixFourierWeight hi f (target jb)|})]
        · refine sum_congr rfl fun ω hω ↦ ?_
          rw [Set.indicator_of_mem]
          simp only [mem_filter, mem_univ, true_and] at hω
          exact hω
        · intro ω hω
          rw [Set.indicator_of_notMem]
          simp only [mem_filter, mem_univ, true_and] at hω
          exact hω
      rw [htsum]
      let e : (Fin B × Bool → Fin m → SingleSample n k (i + 1)) ≃
          (Fin m → SingleSample n k (i + 1)) ×
            ({xy : Fin B × Bool // xy ≠ jb} → Fin m → SingleSample n k (i + 1)) :=
        Equiv.piSplitAt jb _
      let E : Finset (Fin m → SingleSample n k (i + 1)) :=
        univ.filter fun τs ↦ τ ^ 2 / 4 ≤
          |empiricalMean m (sampleVal hi f (target jb)) τs -
            prefixFourierWeight hi f (target jb)|
      have hsum_split :
          (∑ ω ∈ (univ : Finset (Fin B × Bool → Fin m → SingleSample n k (i + 1))).filter
            (fun ω ↦ ω jb ∈ E), prodPMF ω) =
          ∑ τs ∈ E,
            ∏ r : Fin m, samplePMF n k (i + 1) hk hi (target jb) (τs r) := by
        have hbij :
            (∑ ω ∈ (univ : Finset (Fin B × Bool → Fin m → SingleSample n k (i + 1))).filter
              (fun ω ↦ ω jb ∈ E), prodPMF ω) =
            ∑ q ∈ E ×ˢ (univ : Finset ({xy : Fin B × Bool // xy ≠ jb} →
              Fin m → SingleSample n k (i + 1))), prodPMF (e.symm q) := by
          refine sum_bij (fun ω _ ↦ e ω) ?_ (fun _ _ _ _ h ↦ e.injective h) ?_ ?_
          · intro ω hω
            simp only [mem_filter, mem_univ, true_and] at hω
            exact mem_product.mpr ⟨hω, mem_univ _⟩
          · intro q hq
            refine ⟨e.symm q, ?_, e.apply_symm_apply q⟩
            rw [mem_filter]
            refine ⟨mem_univ _, ?_⟩
            simp only [mem_product, mem_univ, and_true] at hq
            change (e (e.symm q)).1 ∈ E
            rw [congrArg Prod.fst (e.apply_symm_apply q)]
            exact hq
          · intro ω _; rw [e.symm_apply_apply]
        rw [hbij, sum_product]
        refine sum_congr rfl fun τs _ ↦ ?_
        have hprod_q :
            ∀ rest : {xy : Fin B × Bool // xy ≠ jb} → Fin m → SingleSample n k (i + 1),
            prodPMF (e.symm (τs, rest)) =
              (∏ r : Fin m, samplePMF n k (i + 1) hk hi (target jb) (τs r)) *
                ∏ xy : {xy : Fin B × Bool // xy ≠ jb},
                  ∏ r : Fin m, samplePMF n k (i + 1) hk hi (target xy.1) (rest xy r) := by
          intro rest
          dsimp only [prodPMF]
          rw [PMF.ofFintype_apply,
            Fintype.prod_eq_mul_prod_compl jb (fun jb_1 ↦
              ∏ r : Fin m, samplePMF n k (i + 1) hk hi (target jb_1)
                (e.symm (τs, rest) jb_1 r))]
          congr 1
          · have hev : e.symm (τs, rest) jb = τs :=
              congrArg Prod.fst (e.apply_symm_apply (τs, rest))
            simp_rw [hev]
          · refine Finset.prod_bij
              (fun (xy : Fin B × Bool) (hxy : xy ∈ ({jb}ᶜ : Finset (Fin B × Bool))) ↦
                (⟨xy, by simpa using hxy⟩ : {xy : Fin B × Bool // xy ≠ jb}))
              (fun _ _ ↦ Finset.mem_univ _)
              (fun _ _ _ _ h ↦ congrArg Subtype.val h)
              (fun q _ ↦ ⟨q.1, by simpa using q.2, Subtype.ext rfl⟩)
              (fun xy hxy ↦ ?_)
            have hev : e.symm (τs, rest) xy = rest ⟨xy, by simpa using hxy⟩ :=
              congrFun (congrArg Prod.snd (e.apply_symm_apply (τs, rest)))
                ⟨xy, by simpa using hxy⟩
            rw [hev]
        simp_rw [hprod_q, ← Finset.mul_sum]
        have hrest_one :
            (∑ rest : {xy : Fin B × Bool // xy ≠ jb} → Fin m → SingleSample n k (i + 1),
              ∏ xy : {xy : Fin B × Bool // xy ≠ jb},
                ∏ r : Fin m, samplePMF n k (i + 1) hk hi (target xy.1) (rest xy r)) = 1 := by
          rw [← Fintype.prod_sum (fun (xy : {xy : Fin B × Bool // xy ≠ jb})
            (y : Fin m → SingleSample n k (i + 1)) ↦
            ∏ r : Fin m, samplePMF n k (i + 1) hk hi (target xy.1) (y r))]
          refine Finset.prod_eq_one fun xy _ ↦ ?_
          rw [← Fintype.prod_sum]
          refine Finset.prod_eq_one fun r _ ↦ ?_
          simpa using (samplePMF n k (i + 1) hk hi (target xy.1)).tsum_coe
        rw [hrest_one, mul_one]
      have hμ_apply : μ_jb {τs | τ ^ 2 / 4 ≤
          |empiricalMean m (sampleVal hi f (target jb)) τs -
            prefixFourierWeight hi f (target jb)|} =
          ∑ τs ∈ E,
            ∏ r : Fin m, samplePMF n k (i + 1) hk hi (target jb) (τs r) := by
        have hset_eq : ({τs | τ ^ 2 / 4 ≤
            |empiricalMean m (sampleVal hi f (target jb)) τs -
              prefixFourierWeight hi f (target jb)|} :
            Set (Fin m → SingleSample n k (i + 1))) = (E : Set _) := by
          dsimp only [E]; ext τs; simp
        have hE_union : (E : Set (Fin m → SingleSample n k (i + 1))) =
            ⋃ τs ∈ E, ({τs} : Set (Fin m → SingleSample n k (i + 1))) := by
          ext τs; simp
        rw [hset_eq, hE_union,
          measure_biUnion_finset (fun a _ b _ hab ↦ Set.disjoint_singleton.mpr hab)
            (fun _ _ ↦ MeasurableSet.of_discrete)]
        refine sum_congr rfl fun τs _ ↦ ?_
        have hsingleton : ({τs} : Set (Fin m → SingleSample n k (i + 1))) =
            Set.pi Set.univ fun r ↦ {τs r} := by
          ext x; simp [funext_iff]
        rw [hsingleton, Measure.pi_pi]
        simp only [PMF.toMeasure_apply, MeasurableSet.of_discrete,
          Set.indicator_singleton, tsum_pi_single]
      have hE_eq : ((univ : Finset (Fin B × Bool → Fin m → SingleSample n k (i + 1))).filter
          fun ω ↦ ω jb ∈ {τs | τ ^ 2 / 4 ≤
            |empiricalMean m (sampleVal hi f (target jb)) τs -
              prefixFourierWeight hi f (target jb)|}) =
          (univ : Finset (Fin B × Bool → Fin m → SingleSample n k (i + 1))).filter
            (fun ω ↦ ω jb ∈ E) := by
        dsimp only [E]; ext ω; simp
      rw [hE_eq, hsum_split, hμ_apply]
    rw [hmarg]
    exact prob_abs_empiricalMean_sub_weight_ge_le hk hi hm hf (target jb) (by positivity)
  calc prodPMF.toMeasure.real (eval ⁻¹' _)
      ≤ prodPMF.toMeasure.real (⋃ jb : Fin B × Bool, badSlot jb) :=
        measureReal_mono hsub
    _ ≤ ∑ jb : Fin B × Bool, prodPMF.toMeasure.real (badSlot jb) :=
        measureReal_iUnion_fintype_le badSlot
    _ ≤ ∑ _jb : Fin B × Bool, 2 * Real.exp (- (m : ℝ) * (τ ^ 2 / 4) ^ 2 / 2) :=
        sum_le_sum fun jb _ ↦ hslot_prob jb
    _ = (2 * B : ℝ) * (2 * Real.exp (- (m : ℝ) * (τ ^ 2 / 4) ^ 2 / 2)) := by
        simp only [sum_const, Finset.card_univ, Fintype.card_prod, Fintype.card_fin,
          Fintype.card_bool, nsmul_eq_mul, Nat.cast_mul, Nat.cast_ofNat]
        ring

/-- Sequential probabilistic execution trace of the slice Goldreich–Levin learner up to stage
`s ≤ n`, returning `(L_s, ok_s)` where `ok_s = true` records that every active prefix-weight
estimate across stages `0, ..., s - 1` had additive error strictly less than `τ ^ 2 / 4`. -/
noncomputable def glTracePMF {n k : ℕ} (hk : k ≤ n) (τ : ℝ) (m : ℕ) (f : BoolSlice n k → ℝ) :
    (s : ℕ) → s ≤ n → PMF (List (Finset (Fin s)) × Bool)
  | 0, _ => PMF.pure ([∅], true)
  | s + 1, hs =>
    (glTracePMF hk τ m f s (Nat.le_of_lt hs)).bind fun p ↦
      (glStepOraclePMF hk hs τ m f p.1).map fun w ↦
        let goodStep := decide (∀ (j : Fin (glListCap τ)) (b : Bool) (V : Finset (Fin (s + 1))),
          glStepCand (glListCap τ) s p.1 j b = some V →
            |w (j, b) - prefixFourierWeight hs f V| < τ ^ 2 / 4)
        (glStep (glListCap τ) τ s (fun j b ↦ w (j, b)) p.1, p.2 && goodStep)

/-- Output distribution of the `n`-stage slice Goldreich–Levin heavy-Fourier-coefficient learner on
`f : BoolSlice n k → ℝ` with threshold parameter `τ` and `m` samples per estimation call. -/
noncomputable def glRunPMF {n k : ℕ} (hk : k ≤ n) (τ : ℝ) (m : ℕ) (f : BoolSlice n k → ℝ) :
    PMF (List (Finset (Fin n))) :=
  (glTracePMF hk τ m f n (le_refl n)).map Prod.fst

/-- Deterministic trace invariant across stages `s ≤ n`: every outcome `(L, ok)` in the support of
`glTracePMF hk τ m f s hs` satisfies `L.Nodup ∧ L.length ≤ glListCap τ`, and whenever `ok = true`,
every element of `L` has suffix weight `≥ τ ^ 2 / 4` and every heavy Fourier coefficient `S` has
`restrictFinset hs S ∈ L`. -/
theorem glTracePMF_support_invariant {n k : ℕ} (hk : k ≤ n)
    {f : BoolSlice n k → ℝ} (hf : ∀ x, f x = 1 ∨ f x = -1)
    {τ : ℝ} (hτ0 : 0 < τ) (hτ1 : τ ≤ 1) (m : ℕ) :
    ∀ (s : ℕ) (hs : s ≤ n) (p : List (Finset (Fin s)) × Bool),
      p ∈ (glTracePMF hk τ m f s hs).support →
      p.1.Nodup ∧ p.1.length ≤ glListCap τ ∧
        (p.2 = true →
          (∀ U ∈ p.1, τ ^ 2 / 4 ≤ prefixFourierWeight hs f U) ∧
          (∀ S : Finset (Fin n),
            |boolSliceFourierCoeff f S| ≥ τ * Real.sqrt (n.choose k : ℝ) →
              restrictFinset hs S ∈ p.1))
  | 0, hs, p, hp => by
    rw [glTracePMF, PMF.support_pure, Set.mem_singleton_iff] at hp
    subst hp
    refine ⟨List.nodup_singleton _, ?_, fun _ ↦ ⟨?_, ?_⟩⟩
    · simp only [List.length_singleton, glListCap]
      have h4 : ((1 : ℕ) : ℝ) ≤ 4 / τ ^ 2 := by
        rw [Nat.cast_one, one_le_div (sq_pos_of_pos hτ0)]
        nlinarith
      exact Nat.le_floor h4
    · intro U hU
      rw [List.mem_singleton] at hU
      subst hU
      rw [prefixFourierWeight_zero hk hf]
      nlinarith
    · intro S _
      simp
  | s + 1, hs, p, hp => by
    rw [glTracePMF, PMF.mem_support_bind_iff] at hp
    rcases hp with ⟨q, hq_supp, hp_map⟩
    rw [PMF.mem_support_map_iff] at hp_map
    rcases hp_map with ⟨w, _, rfl⟩
    rcases glTracePMF_support_invariant hk hf hτ0 hτ1 m s (Nat.le_of_lt hs) q hq_supp with
      ⟨_, hq_len, hq_ok⟩
    refine ⟨glStep_nodup (glListCap τ) τ s (fun j b ↦ w (j, b)) q.1,
      glStep_length_le (glListCap τ) τ s (fun j b ↦ w (j, b)) q.1, fun hok ↦ ?_⟩
    simp only [Bool.and_eq_true, decide_eq_true_eq] at hok
    exact glStep_invariant hk hs hf hτ0 hq_len (hq_ok hok.1).2 hok.2

private lemma pmf_summable_toReal {α : Type*} (p : PMF α) :
    Summable (fun a ↦ (p a).toReal) := by
  refine summable_of_sum_le (c := 1) (fun _ ↦ ENNReal.toReal_nonneg) (fun s ↦ ?_)
  rw [← ENNReal.toReal_sum (fun a _ ↦ PMF.apply_ne_top p a), ← ENNReal.toReal_one]
  exact ENNReal.toReal_mono ENNReal.one_ne_top
    ((sum_le_tsum s).trans_eq p.tsum_coe)

private lemma pmf_tsum_toReal {α : Type*} (p : PMF α) :
    (∑' a, (p a).toReal) = 1 := by
  rw [← ENNReal.tsum_toReal_eq (fun a ↦ PMF.apply_ne_top p a), p.tsum_coe, ENNReal.toReal_one]

/-- Total bad-trace probability bound across `s ≤ n` stages of `glTracePMF`. -/
theorem glTracePMF_bad_prob_le {n k : ℕ} (hk : k ≤ n)
    {f : BoolSlice n k → ℝ} (hf : ∀ x, |f x| ≤ 1)
    {τ : ℝ} (hτ : 0 < τ) {m : ℕ} (hm : 1 ≤ m) :
    ∀ (s : ℕ) (hs : s ≤ n),
      let : MeasurableSpace (List (Finset (Fin s)) × Bool) := ⊤
      ((glTracePMF hk τ m f s hs).toMeasure).real {p | p.2 = false} ≤
        (2 * s * glListCap τ : ℝ) * (2 * Real.exp (- (m : ℝ) * (τ ^ 2 / 4) ^ 2 / 2))
  | 0, hs => by
    let _ : MeasurableSpace (List (Finset (Fin 0)) × Bool) := ⊤
    dsimp only
    rw [glTracePMF, PMF.toMeasure_pure]
    have h0 : (Measure.dirac (([∅], true) : List (Finset (Fin 0)) × Bool)).real
        {p | p.2 = false} = 0 := by
      rw [Measure.real, Measure.dirac_apply' _ (MeasurableSet.of_discrete)]
      simp
    rw [h0]
    positivity
  | s + 1, hs => by
    let _ : MeasurableSpace (List (Finset (Fin (s + 1))) × Bool) := ⊤
    have _ : MeasurableSingletonClass (List (Finset (Fin (s + 1))) × Bool) := ⟨fun _ ↦ trivial⟩
    let _ : MeasurableSpace (List (Finset (Fin s)) × Bool) := ⊤
    have _ : MeasurableSingletonClass (List (Finset (Fin s)) × Bool) := ⟨fun _ ↦ trivial⟩
    let _ : MeasurableSpace (Fin (glListCap τ) × Bool → ℝ) := ⊤
    have _ : MeasurableSingletonClass (Fin (glListCap τ) × Bool → ℝ) := ⟨fun _ ↦ trivial⟩
    dsimp only
    let stepPMF : (List (Finset (Fin s)) × Bool) →
        PMF (List (Finset (Fin (s + 1))) × Bool) := fun q ↦
      (glStepOraclePMF hk hs τ m f q.1).map fun w ↦
        let goodStep := decide (∀ (j : Fin (glListCap τ)) (b : Bool) (V : Finset (Fin (s + 1))),
          glStepCand (glListCap τ) s q.1 j b = some V →
            |w (j, b) - prefixFourierWeight hs f V| < τ ^ 2 / 4)
        (glStep (glListCap τ) τ s (fun j b ↦ w (j, b)) q.1, q.2 && goodStep)
    have hbind : ((glTracePMF hk τ m f (s + 1) hs).toMeasure).real {p | p.2 = false} =
        ∑' q : List (Finset (Fin s)) × Bool,
          ((glTracePMF hk τ m f s (Nat.le_of_lt hs)) q).toReal *
            ((stepPMF q).toMeasure).real {p | p.2 = false} := by
      change (((glTracePMF hk τ m f s (Nat.le_of_lt hs)).bind stepPMF).toMeasure).real
        {p | p.2 = false} = _
      rw [Measure.real, PMF.toMeasure_bind_apply _ _ _ (MeasurableSet.of_discrete)]
      rw [ENNReal.tsum_toReal_eq (fun q ↦ ENNReal.mul_ne_top (PMF.apply_ne_top _ q)
        (measure_ne_top _ _))]
      refine tsum_congr fun q ↦ ?_
      rw [ENNReal.toReal_mul, Measure.real]
    rw [hbind]
    have hterm : ∀ q : List (Finset (Fin s)) × Bool,
        ((glTracePMF hk τ m f s (Nat.le_of_lt hs)) q).toReal *
          ((stepPMF q).toMeasure).real {p | p.2 = false} ≤
          ((glTracePMF hk τ m f s (Nat.le_of_lt hs)) q).toReal *
            ((if q.2 = false then 1 else 0) +
              (2 * glListCap τ : ℝ) * (2 * Real.exp (- (m : ℝ) * (τ ^ 2 / 4) ^ 2 / 2))) := by
      intro q
      gcongr
      cases hq2 : q.2
      · simp only [↓reduceIte]
        have hle1 : ((stepPMF q).toMeasure).real {p | p.2 = false} ≤ 1 := by
          rw [Measure.real, PMF.toMeasure_apply, ← ENNReal.toReal_one]
          · exact ENNReal.toReal_mono ENNReal.one_ne_top
              ((tsum_le_tsum fun x ↦ Set.indicator_le_self
                ({p : List (Finset (Fin (s + 1))) × Bool | p.2 = false}) (stepPMF q) x).trans_eq
                (stepPMF q).tsum_coe)
          · exact MeasurableSet.of_discrete
        have hnonneg : (0 : ℝ) ≤
            (2 * glListCap τ : ℝ) * (2 * Real.exp (- (m : ℝ) * (τ ^ 2 / 4) ^ 2 / 2)) := by
          positivity
        linarith
      · simp only [Bool.true_eq_false, ↓reduceIte, zero_add]
        have hstep_meas : ((stepPMF q).toMeasure).real {p | p.2 = false} =
            ((glStepOraclePMF hk hs τ m f q.1).toMeasure).real
              {w | ¬ ∀ (j : Fin (glListCap τ)) (b : Bool) (V : Finset (Fin (s + 1))),
                glStepCand (glListCap τ) s q.1 j b = some V →
                  |w (j, b) - prefixFourierWeight hs f V| < τ ^ 2 / 4} := by
          dsimp only [stepPMF]
          rw [Measure.real, Measure.real,
            PMF.toMeasure_map_apply _ _ _ measurable_from_top MeasurableSet.of_discrete]
          congr 2
          ext w
          simp [hq2]
        rw [hstep_meas]
        exact glStepOraclePMF_bad_prob_le hk hs hf hτ hm q.1
    have hsumm_le : Summable (fun q : List (Finset (Fin s)) × Bool ↦
        ((glTracePMF hk τ m f s (Nat.le_of_lt hs)) q).toReal *
          ((if q.2 = false then 1 else 0) +
            (2 * glListCap τ : ℝ) * (2 * Real.exp (- (m : ℝ) * (τ ^ 2 / 4) ^ 2 / 2)))) := by
      have hsumm_pmf : Summable (fun q : List (Finset (Fin s)) × Bool ↦
          ((glTracePMF hk τ m f s (Nat.le_of_lt hs)) q).toReal) :=
        pmf_summable_toReal _
      refine Summable.of_nonneg_of_le (fun _ ↦ by positivity) (fun q ↦ ?_)
        (hsumm_pmf.mul_right (1 + (2 * glListCap τ : ℝ) *
          (2 * Real.exp (- (m : ℝ) * (τ ^ 2 / 4) ^ 2 / 2))))
      have h1 : (if q.2 = false then (1 : ℝ) else 0) ≤ 1 := by split_ifs <;> norm_num
      gcongr
    have hsumm_lhs : Summable (fun q : List (Finset (Fin s)) × Bool ↦
        ((glTracePMF hk τ m f s (Nat.le_of_lt hs)) q).toReal *
          ((stepPMF q).toMeasure).real {p | p.2 = false}) :=
      Summable.of_nonneg_of_le (fun _ ↦ by positivity) hterm hsumm_le
    calc ∑' q : List (Finset (Fin s)) × Bool,
          ((glTracePMF hk τ m f s (Nat.le_of_lt hs)) q).toReal *
            ((stepPMF q).toMeasure).real {p | p.2 = false}
        ≤ ∑' q : List (Finset (Fin s)) × Bool,
            ((glTracePMF hk τ m f s (Nat.le_of_lt hs)) q).toReal *
              ((if q.2 = false then 1 else 0) +
                (2 * glListCap τ : ℝ) * (2 * Real.exp (- (m : ℝ) * (τ ^ 2 / 4) ^ 2 / 2))) :=
          Summable.tsum_le_tsum hterm hsumm_lhs hsumm_le
      _ = ((glTracePMF hk τ m f s (Nat.le_of_lt hs)).toMeasure).real {q | q.2 = false} +
            (2 * glListCap τ : ℝ) * (2 * Real.exp (- (m : ℝ) * (τ ^ 2 / 4) ^ 2 / 2)) := by
          simp_rw [mul_add]
          have hs1 : Summable (fun q : List (Finset (Fin s)) × Bool ↦
              ((glTracePMF hk τ m f s (Nat.le_of_lt hs)) q).toReal *
                if q.2 = false then (1 : ℝ) else 0) :=
            Summable.of_nonneg_of_le (fun _ ↦ by positivity)
              (fun q ↦ mul_le_of_le_one_right ENNReal.toReal_nonneg (by split_ifs <;> norm_num))
              (pmf_summable_toReal _)
          have hs2 : Summable (fun q : List (Finset (Fin s)) × Bool ↦
              ((glTracePMF hk τ m f s (Nat.le_of_lt hs)) q).toReal *
                ((2 * glListCap τ : ℝ) * (2 * Real.exp (- (m : ℝ) * (τ ^ 2 / 4) ^ 2 / 2)))) :=
            (pmf_summable_toReal _).mul_right _
          rw [Summable.tsum_add hs1 hs2, tsum_mul_right, pmf_tsum_toReal, one_mul]
          congr 1
          rw [Measure.real, PMF.toMeasure_apply]
          · rw [ENNReal.tsum_toReal_eq (fun q ↦ by
              by_cases hq : q.2 = false <;> simp [hq, PMF.apply_ne_top])]
            refine tsum_congr fun q ↦ ?_
            by_cases hq : q.2 = false
            · simp [hq]
            · simp [hq]
          · exact MeasurableSet.of_discrete
      _ ≤ (2 * s * glListCap τ : ℝ) * (2 * Real.exp (- (m : ℝ) * (τ ^ 2 / 4) ^ 2 / 2)) +
            (2 * glListCap τ : ℝ) * (2 * Real.exp (- (m : ℝ) * (τ ^ 2 / 4) ^ 2 / 2)) := by
          gcongr
          exact glTracePMF_bad_prob_le hk hf hτ hm s (Nat.le_of_lt hs)
      _ = (2 * (s + 1 : ℕ) * glListCap τ : ℝ) *
            (2 * Real.exp (- (m : ℝ) * (τ ^ 2 / 4) ^ 2 / 2)) := by
          push_cast
          ring

/-- **Goldreich–Levin heavy-Fourier-coefficient learning theorem on the Boolean slice**:
given query access to $f : \binom{[n]}{k} \to \{-1, 1\}$ (`k ≤ n`) and parameters $0 < \tau \le 1$,
$0 < \delta \le 1$, running `glRunPMF hk τ (glSamplesPerQuery n τ δ) f` uses at most
`glTotalQueries n τ δ` oracle queries to $f$ (`glTotalQueries_le`) and with probability at least
$1 - \delta$ outputs a duplicate-free list $L$ of subsets of $[n]$ of length at most `glListCap τ`
such that:
1. $|\widehat{f}(U)| \ge \tau \sqrt{\binom{n}{k}} \implies U \in L$, and
2. $U \in L \implies |\widehat{f}(U)| \ge (\tau / 2) \sqrt{\binom{n}{k}}$. -/
theorem goldreich_levin_slice {n k : ℕ} (hk : k ≤ n) {f : BoolSlice n k → ℝ}
    (hf : ∀ x, f x = 1 ∨ f x = -1) {τ δ : ℝ} (hτ0 : 0 < τ) (hτ1 : τ ≤ 1)
    (hδ0 : 0 < δ) (hδ1 : δ ≤ 1) :
    let : MeasurableSpace (List (Finset (Fin n))) := ⊤
    let μ := (glRunPMF hk τ (glSamplesPerQuery n τ δ) f).toMeasure
    1 - δ ≤ μ.real {L |
      L.Nodup ∧ L.length ≤ glListCap τ ∧
      (∀ U : Finset (Fin n),
        |boolSliceFourierCoeff f U| ≥ τ * Real.sqrt (n.choose k : ℝ) → U ∈ L) ∧
      (∀ U ∈ L,
        |boolSliceFourierCoeff f U| ≥ (τ / 2) * Real.sqrt (n.choose k : ℝ))} := by
  let _ : MeasurableSpace (List (Finset (Fin n))) := ⊤
  have _ : MeasurableSingletonClass (List (Finset (Fin n))) := ⟨fun _ ↦ trivial⟩
  let _ : MeasurableSpace (List (Finset (Fin n)) × Bool) := ⊤
  have _ : MeasurableSingletonClass (List (Finset (Fin n)) × Bool) := ⟨fun _ ↦ trivial⟩
  let m := glSamplesPerQuery n τ δ
  let trPMF := glTracePMF hk τ m f n (le_refl n)
  have hf_abs : ∀ x, |f x| ≤ 1 := fun x ↦ by rcases hf x with hx | hx <;> simp [hx]
  have hnk_pos : 0 < (n.choose k : ℝ) := Nat.cast_pos.mpr (Nat.choose_pos hk)
  have hgood_sub : trPMF.support ∩ {p : List (Finset (Fin n)) × Bool | p.2 = true} ⊆
      Prod.fst ⁻¹' {L |
        L.Nodup ∧ L.length ≤ glListCap τ ∧
        (∀ U : Finset (Fin n),
          |boolSliceFourierCoeff f U| ≥ τ * Real.sqrt (n.choose k : ℝ) → U ∈ L) ∧
        (∀ U ∈ L,
          |boolSliceFourierCoeff f U| ≥ (τ / 2) * Real.sqrt (n.choose k : ℝ))} := by
    rintro p ⟨hsupp, hp⟩
    simp only [Set.mem_ofPred_eq] at hp
    rcases glTracePMF_support_invariant hk hf hτ0 hτ1 m n (le_refl n) p hsupp with
      ⟨hnodup, hlen, hok⟩
    rcases hok hp with ⟨hwt, hheavy⟩
    refine ⟨hnodup, hlen, fun U hU ↦ ?_, fun U hU ↦ ?_⟩
    · simpa using hheavy U hU
    · have hwU := hwt U hU
      rw [prefixFourierWeight_self] at hwU
      have hsq : (τ / 2) ^ 2 * (n.choose k : ℝ) ≤ |boolSliceFourierCoeff f U| ^ 2 := by
        rw [sq_abs]
        have hmul : (τ ^ 2 / 4) * (n.choose k : ℝ) ≤ boolSliceFourierCoeff f U ^ 2 :=
          (le_div_iff₀ hnk_pos).mp hwU
        linarith
      have h1 : 0 ≤ (τ / 2) * Real.sqrt (n.choose k : ℝ) := by positivity
      have h2 : 0 ≤ |boolSliceFourierCoeff f U| := abs_nonneg _
      have hsq' : ((τ / 2) * Real.sqrt (n.choose k : ℝ)) ^ 2 ≤ |boolSliceFourierCoeff f U| ^ 2 := by
        calc ((τ / 2) * Real.sqrt (n.choose k : ℝ)) ^ 2
            = (τ / 2) ^ 2 * Real.sqrt (n.choose k : ℝ) ^ 2 := by ring
          _ = (τ / 2) ^ 2 * (n.choose k : ℝ) := by rw [Real.sq_sqrt hnk_pos.le]
          _ ≤ |boolSliceFourierCoeff f U| ^ 2 := hsq
      nlinarith [sq_nonneg (|boolSliceFourierCoeff f U| - (τ / 2) * Real.sqrt (n.choose k : ℝ))]
  have hbad_le : trPMF.toMeasure.real {p : List (Finset (Fin n)) × Bool | p.2 = false} ≤ δ := by
    have h1 : trPMF.toMeasure.real {p : List (Finset (Fin n)) × Bool | p.2 = false} ≤
        (2 * n * glListCap τ : ℝ) * (2 * Real.exp (- (m : ℝ) * (τ ^ 2 / 4) ^ 2 / 2)) :=
      glTracePMF_bad_prob_le hk hf_abs hτ0
        (one_le_sampleCount (τ ^ 2 / 4) (δ / glQueryBudget n τ)) n (le_refl n)
    have hQ_pos : (0 : ℝ) < glQueryBudget n τ :=
      Nat.cast_pos.mpr (lt_of_lt_of_le Nat.zero_lt_one (one_le_glQueryBudget n τ))
    have h1_le_Q : (1 : ℝ) ≤ glQueryBudget n τ :=
      Nat.one_le_cast.mpr (one_le_glQueryBudget n τ)
    have h2 : 2 * Real.exp (- (m : ℝ) * (τ ^ 2 / 4) ^ 2 / 2) ≤ δ / glQueryBudget n τ :=
      two_mul_exp_sampleCount_le (ε := τ ^ 2 / 4) (δ := δ / glQueryBudget n τ)
        (by positivity) (div_pos hδ0 hQ_pos) ((div_le_one hQ_pos).mpr (hδ1.trans h1_le_Q))
    have hQ_bound : (2 * n * glListCap τ : ℝ) ≤ (glQueryBudget n τ : ℝ) := by
      exact_mod_cast two_mul_n_mul_glListCap_le_glQueryBudget n τ
    calc trPMF.toMeasure.real {p : List (Finset (Fin n)) × Bool | p.2 = false}
        ≤ (2 * n * glListCap τ : ℝ) *
            (2 * Real.exp (- (m : ℝ) * (τ ^ 2 / 4) ^ 2 / 2)) := h1
      _ ≤ (glQueryBudget n τ : ℝ) * (δ / glQueryBudget n τ) := by gcongr
      _ = δ := by field_simp [hQ_pos.ne']
  have hcompl : {p : List (Finset (Fin n)) × Bool | p.2 = true}ᶜ =
      {p : List (Finset (Fin n)) × Bool | p.2 = false} := by
    ext p; simp
  have htrue_ge : 1 - δ ≤ trPMF.toMeasure.real {p : List (Finset (Fin n)) × Bool | p.2 = true} := by
    have hsum1 := probReal_add_probReal_compl (μ := trPMF.toMeasure)
      (s := {p : List (Finset (Fin n)) × Bool | p.2 = true}) (MeasurableSet.of_discrete)
    rw [hcompl] at hsum1
    linarith
  have hsupp_eq : trPMF.toMeasure.real (trPMF.support ∩ {p | p.2 = true}) =
      trPMF.toMeasure.real {p | p.2 = true} := by
    rw [Measure.real, Measure.real, PMF.toMeasure_apply, PMF.toMeasure_apply]
    · congr 1
      refine tsum_congr fun p ↦ ?_
      by_cases hsupp : p ∈ trPMF.support
      · by_cases hp : p.2 = true <;> simp [hsupp, hp]
      · have hp0 : trPMF p = 0 := by rwa [PMF.mem_support_iff, not_not] at hsupp
        by_cases hp : p.2 = true <;> simp [hp0, hp]
    · exact MeasurableSet.of_discrete
    · exact MeasurableSet.of_discrete
  have hmap_ge : trPMF.toMeasure.real (trPMF.support ∩ {p | p.2 = true}) ≤
      ((trPMF.map Prod.fst).toMeasure).real {L |
        L.Nodup ∧ L.length ≤ glListCap τ ∧
        (∀ U : Finset (Fin n),
          |boolSliceFourierCoeff f U| ≥ τ * Real.sqrt (n.choose k : ℝ) → U ∈ L) ∧
        (∀ U ∈ L,
          |boolSliceFourierCoeff f U| ≥ (τ / 2) * Real.sqrt (n.choose k : ℝ))} := by
    dsimp only [trPMF]
    rw [Measure.real, Measure.real,
      PMF.toMeasure_map_apply _ _ _ measurable_from_top MeasurableSet.of_discrete]
    exact ENNReal.toReal_mono (measure_ne_top _ _) (measure_mono hgood_sub)
  change 1 - δ ≤ ((trPMF.map Prod.fst).toMeasure).real _
  linarith

/-! ### 4. Concrete Non-Vacuity Witness and Errata Counterexamples -/

private def signCoordZeroSliceTwoOne (x : BoolSlice 2 1) : ℝ :=
  if x.1 0 then 1 else -1

private theorem signCoordZeroSliceTwoOne_pm_one (x : BoolSlice 2 1) :
    signCoordZeroSliceTwoOne x = 1 ∨ signCoordZeroSliceTwoOne x = -1 := by
  dsimp [signCoordZeroSliceTwoOne]
  split_ifs <;> simp

private theorem boolSliceFourierCoeff_signCoordZero_empty :
    boolSliceFourierCoeff signCoordZeroSliceTwoOne ∅ = 0 := by
  have hmem : (∅ : Finset (Fin 2)) ∈ ballotSubsets 2 (min 1 (2 - 1)) := by
    rw [mem_ballotSubsets]
    exact ⟨by decide, isBallotSet_empty 2⟩
  rw [boolSliceFourierCoeff_of_mem (by omega) _ hmem]
  have hinner :
      inner ℝ (toSliceSpace signCoordZeroSliceTwoOne) (unnormSliceBasisVec 2 1 ∅) = 0 := by
    rw [toSliceSpace_def, LinearIsometryEquiv.inner_map_eq_flip,
      EuclideanSpace.inner_eq_star_dotProduct]
    simp only [dotProduct, star_trivial, boolSliceSpaceEquiv_symm_apply]
    have hval : ∀ x : BoolSlice 2 1,
        unnormSliceBasisVec 2 1 ∅ (boolSliceEquivSlice 2 1 x) = 1 := by
      intro x
      rw [unnormSliceBasisVec_def, chiVec_empty, card_empty,
        iterUpOp_succ_of_le (Nat.zero_le 0), LinearMap.comp_apply, iterUpOp_self,
        LinearMap.id_apply, upOp_apply,
        Finset.sum_eq_single (⟨∅, by simp⟩ : Johnson.Slice (Fin 2) 0)
          (fun y _ hne ↦ absurd (Subtype.ext (Finset.card_eq_zero.mp y.2)) hne)
          (fun h ↦ absurd (Finset.mem_univ _) h)]
      rfl
    simp_rw [hval, one_mul]
    let x₀ : BoolSlice 2 1 := ⟨![true, false], by rw [hammingWeight_def]; decide⟩
    let x₁ : BoolSlice 2 1 := ⟨![false, true], by rw [hammingWeight_def]; decide⟩
    rw [Fintype.sum_eq_add x₀ x₁ (by
      intro h
      have h0 := congrFun (congrArg Subtype.val h) 0
      simp [x₀, x₁] at h0)]
    · simp [signCoordZeroSliceTwoOne, x₀, x₁]
    · rintro x ⟨hx0, hx1⟩
      exfalso
      rcases x with ⟨v, hv⟩
      rw [hammingWeight_def] at hv
      have hv0 : v 0 = false ∨ v 0 = true := by cases v 0 <;> simp
      have hv1 : v 1 = false ∨ v 1 = true := by cases v 1 <;> simp
      rcases hv0 with hv0 | hv0 <;> rcases hv1 with hv1 | hv1
      · have hemp : (univ.filter fun i : Fin 2 ↦ v i = true) = ∅ := by
          ext i; fin_cases i <;> simp [hv0, hv1]
        rw [hemp, card_empty] at hv; omega
      · apply hx1; ext i; fin_cases i <;> simp [x₁, hv0, hv1]
      · apply hx0; ext i; fin_cases i <;> simp [x₀, hv0, hv1]
      · have huniv2 : (univ.filter fun i : Fin 2 ↦ v i = true) = univ := by
          ext i; fin_cases i <;> simp [hv0, hv1]
        rw [huniv2, card_univ, Fintype.card_fin] at hv; omega
  rw [hinner, zero_div]

private theorem boolSliceFourierCoeff_signCoordZero_singleton_one_sq :
    boolSliceFourierCoeff signCoordZeroSliceTwoOne ({1} : Finset (Fin 2)) ^ 2 = 2 := by
  have hsum := sum_boolSliceFourierCoeff_sq_of_pm_one signCoordZeroSliceTwoOne_pm_one
  have huniv : (Finset.univ : Finset (Finset (Fin 2))) = {∅, {0}, {1}, {0, 1}} := by
    ext S
    simp only [mem_univ, mem_insert, mem_singleton, true_iff]
    by_cases h0 : (0 : Fin 2) ∈ S <;> by_cases h1 : (1 : Fin 2) ∈ S
    · right; right; right; ext x; fin_cases x <;> simp [h0, h1]
    · right; left; ext x; fin_cases x <;> simp [h0, h1]
    · right; right; left; ext x; fin_cases x <;> simp [h0, h1]
    · left; ext x; fin_cases x <;> simp [h0, h1]
  have h0_not : ({0} : Finset (Fin 2)) ∉ ballotSubsets 2 (min 1 (2 - 1)) := by
    rw [mem_ballotSubsets]
    rintro ⟨_, hbal⟩
    exact not_isBallotSet_of_zero_mem (by simp) hbal
  have h01_not : ({0, 1} : Finset (Fin 2)) ∉ ballotSubsets 2 (min 1 (2 - 1)) := by
    rw [mem_ballotSubsets]
    rintro ⟨_, hbal⟩
    exact not_isBallotSet_of_zero_mem (by simp) hbal
  rw [huniv] at hsum
  rw [sum_insert (by decide), sum_insert (by decide), sum_pair (by decide)] at hsum
  rw [boolSliceFourierCoeff_signCoordZero_empty,
    boolSliceFourierCoeff_of_notMem _ h0_not,
    boolSliceFourierCoeff_of_notMem _ h01_not] at hsum
  have hch : ((2 : ℕ).choose 1 : ℝ) = 2 := by norm_num
  rw [hch] at hsum
  linarith

/-- **Counterexample witness for the `τ ^ 2 / 2` estimation-accuracy threshold**:
for `n = 2, k = 1, τ = 1`, the balanced function `f(1,0) = 1, f(0,1) = -1` has
`boolSliceFourierCoeff f ∅ = 0` (so `prefixFourierWeight (le_refl 2) f ∅ = 0`), while the
estimate `w₁ = 1 / 2` satisfies both `|w₁ - prefixFourierWeight (le_refl 2) f ∅| ≤ τ ^ 2 / 2`
and `w₁ ≥ τ ^ 2 / 2`, violating `|boolSliceFourierCoeff f ∅| ≥ (τ / 2) * √(2.choose 1)`.
Under accuracy `< τ ^ 2 / 4`, no estimate `w₁` can pass `w₁ ≥ τ ^ 2 / 2`. -/
theorem gl_errata_line723_counterexample :
    ∃ (f : BoolSlice 2 1 → ℝ) (w₁ : ℝ),
      (∀ x, f x = 1 ∨ f x = -1) ∧
      |w₁ - prefixFourierWeight (le_refl 2) f ∅| ≤ (1 : ℝ) ^ 2 / 2 ∧
      w₁ ≥ (1 : ℝ) ^ 2 / 2 ∧
      ¬ (|boolSliceFourierCoeff f ∅| ≥ ((1 : ℝ) / 2) * Real.sqrt ((2 : ℕ).choose 1 : ℝ)) ∧
      ∀ w₁' : ℝ, |w₁' - prefixFourierWeight (le_refl 2) f ∅| < (1 : ℝ) ^ 2 / 4 →
        ¬ (w₁' ≥ (1 : ℝ) ^ 2 / 2) := by
  refine ⟨signCoordZeroSliceTwoOne, 1 / 2, signCoordZeroSliceTwoOne_pm_one, ?_, ?_, ?_, ?_⟩
  · rw [prefixFourierWeight_self, boolSliceFourierCoeff_signCoordZero_empty]
    norm_num
  · norm_num
  · rw [boolSliceFourierCoeff_signCoordZero_empty]
    have hch : ((2 : ℕ).choose 1 : ℝ) = 2 := by norm_num
    rw [hch, abs_zero, not_le]
    positivity
  · intro w₁' hw₁'
    rw [prefixFourierWeight_self, boolSliceFourierCoeff_signCoordZero_empty] at hw₁'
    simp only [ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, zero_div, sub_zero] at hw₁'
    rw [abs_lt] at hw₁'
    linarith

/-- **Counterexample witness for the `[n] \ [i]` vs `[n] \ [i + 1]` suffix-set indexing at stage
`i`**: on `BoolSlice 2 1` at the final 0-indexed stage `i = 1` (`τ = 1`) for the balanced function
`f(1,0) = 1, f(0,1) = -1` and prefix `U = ∅`:
1. Using the stage-`i` suffix `[2] \ [1] = {1}` (`prefixFourierWeight (by decide : 1 ≤ 2) f ∅`)
   gives normalized weight `1 ≥ τ ^ 2 / 2` even with zero estimation error, retaining `∅` in the
   final list despite `boolSliceFourierCoeff f ∅ = 0` (whereas the stage-`(i + 1)` suffix
   `[2] \ [2] = ∅` gives `prefixFourierWeight (le_refl 2) f (extendZero 1 ∅) = 0`).
2. Summing `boolSliceFourierCoeff f (extendOne 1 ∅ ∪ S) ^ 2` over `S ⊆ [2] \ [1]` evaluates to
   `4 = 2 * boolSliceFourierCoeff f {1} ^ 2`, double-counting the `[2] \ [2]` branch weight `2`. -/
theorem gl_errata_lines699_701_counterexample :
    ∃ f : BoolSlice 2 1 → ℝ,
      (∀ x, f x = 1 ∨ f x = -1) ∧
      prefixFourierWeight (by decide : 1 ≤ 2) f ∅ = 1 ∧
      prefixFourierWeight (le_refl 2) f (extendZero 1 ∅) = 0 ∧
      ¬ (|boolSliceFourierCoeff f (extendZero 1 ∅)| ≥
        ((1 : ℝ) / 2) * Real.sqrt ((2 : ℕ).choose 1 : ℝ)) ∧
      (∑ S ∈ ((univ : Finset (Fin 2)).filter fun a : Fin 2 ↦ 1 ≤ a.val).powerset,
        boolSliceFourierCoeff f (extendOne 1 ∅ ∪ S) ^ 2) =
        2 * (∑ S ∈ ((univ : Finset (Fin 2)).filter fun a : Fin 2 ↦ 2 ≤ a.val).powerset,
          boolSliceFourierCoeff f (extendOne 1 ∅ ∪ S) ^ 2) ∧
      0 < ∑ S ∈ ((univ : Finset (Fin 2)).filter fun a : Fin 2 ↦ 2 ≤ a.val).powerset,
        boolSliceFourierCoeff f (extendOne 1 ∅ ∪ S) ^ 2 := by
  refine ⟨signCoordZeroSliceTwoOne, signCoordZeroSliceTwoOne_pm_one, ?_, ?_, ?_, ?_, ?_⟩
  · rw [prefixFourierWeight_def]
    have hsuf1 : ((univ : Finset (Fin 2)).filter fun a : Fin 2 ↦ 1 ≤ a.val) = {1} := by decide
    have hp1 : ({1} : Finset (Fin 2)).powerset = {∅, {1}} := by decide
    have hempty_map : (∅ : Finset (Fin 1)).map (Fin.castLEEmb (by decide : 1 ≤ 2)) = ∅ := by simp
    rw [hsuf1, hp1, hempty_map, sum_pair (by decide)]
    simp only [empty_union]
    rw [boolSliceFourierCoeff_signCoordZero_empty,
      boolSliceFourierCoeff_signCoordZero_singleton_one_sq]
    have hch : ((2 : ℕ).choose 1 : ℝ) = 2 := by norm_num
    rw [hch]
    norm_num
  · have hext0 : extendZero 1 (∅ : Finset (Fin 1)) = ∅ := by ext x; simp [extendZero]
    rw [hext0, prefixFourierWeight_self, boolSliceFourierCoeff_signCoordZero_empty]
    norm_num
  · have hext0 : extendZero 1 (∅ : Finset (Fin 1)) = ∅ := by ext x; simp [extendZero]
    rw [hext0, boolSliceFourierCoeff_signCoordZero_empty]
    have hch : ((2 : ℕ).choose 1 : ℝ) = 2 := by norm_num
    rw [hch, abs_zero, not_le]
    positivity
  · have hsuf1 : ((univ : Finset (Fin 2)).filter fun a : Fin 2 ↦ 1 ≤ a.val) = {1} := by decide
    have hp1 : ({1} : Finset (Fin 2)).powerset = {∅, {1}} := by decide
    have hsuf2 : ((univ : Finset (Fin 2)).filter fun a : Fin 2 ↦ 2 ≤ a.val) = ∅ := by decide
    have hext1 : extendOne 1 (∅ : Finset (Fin 1)) = {1} := by
      ext x; fin_cases x <;> simp [extendOne, Fin.last]
    rw [hsuf1, hp1, hsuf2, hext1, powerset_empty, sum_pair (by decide), sum_singleton]
    have hu1 : ({1} : Finset (Fin 2)) ∪ ∅ = {1} := by decide
    have hu2 : ({1} : Finset (Fin 2)) ∪ {1} = {1} := by decide
    rw [hu1, hu2, boolSliceFourierCoeff_signCoordZero_singleton_one_sq]
    norm_num
  · have hsuf2 : ((univ : Finset (Fin 2)).filter fun a : Fin 2 ↦ 2 ≤ a.val) = ∅ := by decide
    have hext1 : extendOne 1 (∅ : Finset (Fin 1)) = {1} := by
      ext x; fin_cases x <;> simp [extendOne, Fin.last]
    rw [hsuf2, hext1, powerset_empty, sum_singleton]
    have hu1 : ({1} : Finset (Fin 2)) ∪ ∅ = {1} := by decide
    rw [hu1, boolSliceFourierCoeff_signCoordZero_singleton_one_sq]
    norm_num

/-- **Concrete non-vacuity benchmark on `n = 2, k = 1`**: for `f(1,0) = 1, f(0,1) = -1`,
`{1} : Finset (Fin 2)` carries the full Fourier weight `|boolSliceFourierCoeff f {1}| = √2`,
while `∅` has Fourier weight `0`. -/
theorem gl_concrete_n2_k1_benchmark :
    ∃ f : BoolSlice 2 1 → ℝ,
      (∀ x, f x = 1 ∨ f x = -1) ∧
      |boolSliceFourierCoeff f ({1} : Finset (Fin 2))| ≥
        (1 : ℝ) * Real.sqrt ((2 : ℕ).choose 1 : ℝ) ∧
      boolSliceFourierCoeff f ∅ = 0 := by
  refine ⟨signCoordZeroSliceTwoOne, signCoordZeroSliceTwoOne_pm_one, ?_,
    boolSliceFourierCoeff_signCoordZero_empty⟩
  have hsq := boolSliceFourierCoeff_signCoordZero_singleton_one_sq
  have hch : ((2 : ℕ).choose 1 : ℝ) = 2 := by norm_num
  rw [hch]
  have habs_sq : |boolSliceFourierCoeff signCoordZeroSliceTwoOne ({1} : Finset (Fin 2))| ^ 2 =
      (1 * Real.sqrt 2) ^ 2 := by
    rw [sq_abs, hsq, one_mul, Real.sq_sqrt (by norm_num)]
  nlinarith [abs_nonneg (boolSliceFourierCoeff signCoordZeroSliceTwoOne ({1} : Finset (Fin 2))),
    Real.sqrt_nonneg 2]

end Papers.arxiv_2111_03213
