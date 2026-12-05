module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: H. V. Dedania, J. G. Patel, "The Operator
   Norm on Weighted Discrete Semigroup Algebras $\ell^1(S, \omega)$", arXiv:2103.14478,
   https://arxiv.org/abs/2103.14478. Original paper copyright (c) 2021 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.BanachAlgebra.WeightedConvolution
public import Mathlib.Analysis.Normed.Module.Seminorm.Basic
public import Mathlib.Data.PNat.Basic

import Mathlib.Analysis.SpecialFunctions.Pow.Continuity
import Mathlib.Analysis.Subadditive

/-!
# Iterated Semigroup Weights and Their Properties

This module formalizes Definition 2.1 (the iterated weights $\widetilde{\omega}_k$ on a
multiplicative semigroup `S`) and proves all five parts of Proposition 2.2 of
Dedania and Patel (`arXiv:2103.14478`, Section 2).

## Main declarations

* `Papers.arxiv_2103_14478.nextWeight`, `Papers.arxiv_2103_14478.iterWeight`: the one-step
  weight transform $\widetilde{\omega}_{k+1}(s) = \sup_{t \in S} \widetilde{\omega}_k(st) /
  \widetilde{\omega}_k(t)$ and its $k$-fold iteration starting from $\widetilde{\omega}_0 = \omega$.
* `Papers.arxiv_2103_14478.iterWeight_isSemigroupWeight`: each $\widetilde{\omega}_k$ is a
  semigroup weight on `S`.
* `Papers.arxiv_2103_14478.iterWeight_succ_le`, `Papers.arxiv_2103_14478.iterWeight_antitone`:
  monotonicity $\widetilde{\omega}_{k+1} \le \widetilde{\omega}_k$.
* `Papers.arxiv_2103_14478.iterStepIncl`, `Papers.arxiv_2103_14478.iterIncl`,
  `Papers.arxiv_2103_14478.iterPrevIncl`: canonical continuous injective non-unital algebra
  homomorphisms with dense range $\ell^1(S, \widetilde{\omega}_k) \hookrightarrow
  \ell^1(S, \widetilde{\omega}_{k+1})$ and $\ell^1(S, \omega) \hookrightarrow
  \ell^1(S, \widetilde{\omega}_k)$.
* `Papers.arxiv_2103_14478.iterSeminorm`, `Papers.arxiv_2103_14478.iterSeminorm_eq_zero_iff`,
  `Papers.arxiv_2103_14478.iterSeminorm_mul_le`,
  `Papers.arxiv_2103_14478.iterSeminorm_le_norm`: $\|\cdot\|_{\widetilde{\omega}_k}$ is a
  submultiplicative algebra norm on $\ell^1(S, \omega)$ bounded by $\|\cdot\|_\omega$.
* `Papers.arxiv_2103_14478.semigroupPow`, `Papers.arxiv_2103_14478.spectralLimit`,
  `Papers.arxiv_2103_14478.tendsto_iterWeight_rpow_spectralLimit`,
  `Papers.arxiv_2103_14478.spectralLimit_iterWeight_succ_eq`,
  `Papers.arxiv_2103_14478.tendsto_iterWeight_succ_iff`: Fekete limit $\lim_{n \to \infty}
  \widetilde{\omega}_k(s^n)^{1/n} = \lim_{n \to \infty} \widetilde{\omega}_{k+1}(s^n)^{1/n}$.

## Source correspondence

* `Latest_Draft_HVD+JGP.tex`:
  * Definition 2.1 (lines 75–77): `nextWeight`, `iterWeight`.
  * Proposition 2.2 (`\label{14}`, lines 79–88):
    * `(i)`: `iterWeight_isSemigroupWeight`.
    * `(ii)`: `iterWeight_succ_le`, `iterWeight_antitone`.
    * `(iii)`: `iterStepIncl` ($\ell^1(S, \widetilde{\omega}_k) \hookrightarrow
      \ell^1(S, \widetilde{\omega}_{k+1})$ for all $k \in \mathbb{N}$), `iterPrevIncl`
      ($\ell^1(S, \widetilde{\omega}_{k-1}) \hookrightarrow \ell^1(S, \widetilde{\omega}_k)$ for
      $1 \le k$), `iterIncl`, `iterStepIncl_injective`, `iterPrevIncl_injective`,
      `denseRange_iterStepIncl`.
    * `(iv)`: `iterSeminorm`, `iterSeminorm_eq_zero_iff`, `iterSeminorm_mul_le`,
      `iterSeminorm_le_norm`.
    * `(v)`: `tendsto_iterWeight_rpow_spectralLimit`, `spectralLimit_iterWeight_succ_eq`,
      `tendsto_iterWeight_succ_iff`.

## Formalization Notes

None.
-/

public section

noncomputable section

open Filter Set Topology
open DiscreteConvolution

namespace Papers.arxiv_2103_14478

/-! ### Definition 2.1: One-step weight transform and iterated weights -/

section IteratedWeightDefs

variable {S : Type*} [Mul S]

/-- The one-step iterated weight transform on a multiplicative type `S`, defined by
$\widetilde{\omega}(s) = \sup_{t \in S} \omega(st) / \omega(t)$. -/
@[expose] def nextWeight (ω : S → ℝ) (s : S) : ℝ :=
  ⨆ t : S, ω (s * t) / ω t

/-- Definitional formula for `nextWeight`. -/
theorem nextWeight_def (ω : S → ℝ) (s : S) :
    nextWeight ω s = ⨆ t : S, ω (s * t) / ω t :=
  rfl

/-- Iterated weights $\widetilde{\omega}_k$ on `S` defined recursively by $\widetilde{\omega}_0 =
\omega$ and $\widetilde{\omega}_{k+1} = \widetilde{(\widetilde{\omega}_k)}$. -/
@[expose] def iterWeight (ω : S → ℝ) : ℕ → S → ℝ
  | 0 => ω
  | k + 1 => nextWeight (iterWeight ω k)

/-- The `0`-th iterated weight is `ω`. -/
theorem iterWeight_zero (ω : S → ℝ) : iterWeight ω 0 = ω :=
  rfl

/-- The `(k + 1)`-th iterated weight is `nextWeight (iterWeight ω k)`. -/
theorem iterWeight_succ (ω : S → ℝ) (k : ℕ) :
    iterWeight ω (k + 1) = nextWeight (iterWeight ω k) :=
  rfl

/-- The `1`-st iterated weight is `nextWeight ω`. -/
theorem iterWeight_one (ω : S → ℝ) : iterWeight ω 1 = nextWeight ω :=
  rfl

end IteratedWeightDefs

/-! ### Proposition 2.2(i)–(ii): Weight property and monotonicity -/

section WeightProperties

section Mul

variable {S : Type*} [Mul S] {ω : S → ℝ}

/-- For a semigroup weight `ω`, the ratios `t ↦ ω (s * t) / ω t` are bounded above by `ω s`. -/
theorem bddAbove_ratio_of_isSemigroupWeight (hω : IsSemigroupWeight ω) (s : S) :
    BddAbove (Set.range fun t : S ↦ ω (s * t) / ω t) := by
  refine ⟨ω s, ?_⟩
  rintro _ ⟨t, rfl⟩
  exact (div_le_iff₀ (hω.pos t)).mpr (hω.mul_le s t)

/-- Every ratio `ω (s * t) / ω t` is bounded above by `nextWeight ω s`. -/
theorem div_le_nextWeight (hω : IsSemigroupWeight ω) (s t : S) :
    ω (s * t) / ω t ≤ nextWeight ω s :=
  le_ciSup (bddAbove_ratio_of_isSemigroupWeight hω s) t

/-- Pointwise bound `nextWeight ω s ≤ ω s` for any semigroup weight `ω`. -/
theorem nextWeight_le (hω : IsSemigroupWeight ω) (s : S) : nextWeight ω s ≤ ω s := by
  let _ : Nonempty S := ⟨s⟩
  refine ciSup_le fun t ↦ (div_le_iff₀ (hω.pos t)).mpr (hω.mul_le s t)

/-- Strict positivity `0 < nextWeight ω s` for any semigroup weight `ω`. -/
theorem nextWeight_pos (hω : IsSemigroupWeight ω) (s : S) : 0 < nextWeight ω s :=
  lt_of_lt_of_le (div_pos (hω.pos (s * s)) (hω.pos s)) (div_le_nextWeight hω s s)

end Mul

section Semigroup

variable {S : Type*} [Semigroup S] {ω : S → ℝ}

/-- One-step preservation of semigroup weights: if `ω` is a semigroup weight on a semigroup `S`,
then so is `nextWeight ω`. -/
theorem nextWeight_isSemigroupWeight (hω : IsSemigroupWeight ω) :
    IsSemigroupWeight (nextWeight ω) := by
  refine ⟨nextWeight_pos hω, fun s t ↦ ?_⟩
  let _ : Nonempty S := ⟨s⟩
  refine ciSup_le fun u ↦ ?_
  have h1 : ω (s * (t * u)) / ω (t * u) ≤ nextWeight ω s := div_le_nextWeight hω s (t * u)
  have h2 : ω (t * u) / ω u ≤ nextWeight ω t := div_le_nextWeight hω t u
  have hnonneg2 : 0 ≤ ω (t * u) / ω u := div_nonneg (hω.pos _).le (hω.pos _).le
  have hnonneg_s : 0 ≤ nextWeight ω s := (nextWeight_pos hω s).le
  calc ω ((s * t) * u) / ω u
      = (ω (s * (t * u)) / ω (t * u)) * (ω (t * u) / ω u) := by
        rw [mul_assoc, div_mul_div_cancel₀ (hω.pos (t * u)).ne']
    _ ≤ nextWeight ω s * nextWeight ω t := mul_le_mul h1 h2 hnonneg2 hnonneg_s

/-- For every `k : ℕ`, `iterWeight ω k` is a semigroup weight on `S`. -/
theorem iterWeight_isSemigroupWeight (hω : IsSemigroupWeight ω) (k : ℕ) :
    IsSemigroupWeight (iterWeight ω k) := by
  induction k with
  | zero => exact hω
  | succ k ih => exact nextWeight_isSemigroupWeight ih

/-- One-step monotonicity: `iterWeight ω (k + 1) s ≤ iterWeight ω k s`. -/
theorem iterWeight_succ_le (hω : IsSemigroupWeight ω) (k : ℕ) (s : S) :
    iterWeight ω (k + 1) s ≤ iterWeight ω k s :=
  nextWeight_le (iterWeight_isSemigroupWeight hω k) s

/-- The sequence `k ↦ iterWeight ω k s` is antitone. -/
theorem iterWeight_antitone (hω : IsSemigroupWeight ω) (s : S) :
    Antitone (fun k ↦ iterWeight ω k s) :=
  antitone_nat_of_succ_le fun k ↦ iterWeight_succ_le hω k s

/-- Every iterated weight is bounded above by the original weight `ω`. -/
theorem iterWeight_le (hω : IsSemigroupWeight ω) (k : ℕ) (s : S) :
    iterWeight ω k s ≤ ω s :=
  iterWeight_antitone hω s (Nat.zero_le k)

end Semigroup

end WeightProperties

/-! ### Proposition 2.2(iii)–(iv): Algebra inclusions and algebra norms -/

section AlgebraInclusions

variable {𝕜 S : Type*} [NontriviallyNormedField 𝕜] [CompleteSpace 𝕜] [Semigroup S]
  {ω : S → ℝ}

/-- Canonical continuous non-unital algebra inclusion
$\ell^1(S, \widetilde{\omega}_k) \hookrightarrow \ell^1(S, \widetilde{\omega}_{k+1})$. -/
def iterStepIncl (hω : IsSemigroupWeight ω) (k : ℕ) :
    WeightedSemigroupAlgebra 𝕜 (iterWeight ω k) (iterWeight_isSemigroupWeight hω k) →ₙₐ[𝕜]
      WeightedSemigroupAlgebra 𝕜 (iterWeight ω (k + 1))
        (iterWeight_isSemigroupWeight hω (k + 1)) :=
  WeightedSemigroupAlgebra.incl
    (iterWeight_isSemigroupWeight hω k)
    (iterWeight_isSemigroupWeight hω (k + 1))
    zero_le_one
    fun s ↦ by simpa only [one_mul] using iterWeight_succ_le hω k s

/-- Coordinate evaluation of `iterStepIncl`. -/
@[simp]
theorem ofConv_iterStepIncl_apply (hω : IsSemigroupWeight ω) (k : ℕ)
    (a : WeightedSemigroupAlgebra 𝕜 (iterWeight ω k) (iterWeight_isSemigroupWeight hω k))
    (s : S) :
    (iterStepIncl (𝕜 := 𝕜) hω k a).ofConv s = a.ofConv s := by
  unfold iterStepIncl
  exact WeightedSemigroupAlgebra.ofConv_incl_apply _ _ zero_le_one _ a s

/-- `iterStepIncl` sends point masses to point masses. -/
@[simp]
theorem iterStepIncl_single (hω : IsSemigroupWeight ω) (k : ℕ) (s : S) (c : 𝕜) :
    iterStepIncl (𝕜 := 𝕜) hω k (WeightedSemigroupAlgebra.single s c) =
      WeightedSemigroupAlgebra.single s c := by
  unfold iterStepIncl
  exact WeightedSemigroupAlgebra.incl_single _ _ zero_le_one _ s c

/-- `iterStepIncl` is injective. -/
theorem iterStepIncl_injective (hω : IsSemigroupWeight ω) (k : ℕ) :
    Function.Injective (iterStepIncl (𝕜 := 𝕜) hω k) := by
  unfold iterStepIncl
  exact WeightedSemigroupAlgebra.incl_injective _ _ zero_le_one _

/-- Norm contraction `‖iterStepIncl hω k a‖ ≤ ‖a‖`. -/
theorem norm_iterStepIncl_le (hω : IsSemigroupWeight ω) (k : ℕ)
    (a : WeightedSemigroupAlgebra 𝕜 (iterWeight ω k) (iterWeight_isSemigroupWeight hω k)) :
    ‖iterStepIncl (𝕜 := 𝕜) hω k a‖ ≤ ‖a‖ := by
  unfold iterStepIncl
  simpa only [one_mul] using WeightedSemigroupAlgebra.norm_incl_le
    (iterWeight_isSemigroupWeight hω k) (iterWeight_isSemigroupWeight hω (k + 1))
    zero_le_one (fun s ↦ by simpa only [one_mul] using iterWeight_succ_le hω k s) a

/-- `iterStepIncl` is continuous. -/
theorem continuous_iterStepIncl (hω : IsSemigroupWeight ω) (k : ℕ) :
    Continuous (iterStepIncl (𝕜 := 𝕜) hω k) := by
  unfold iterStepIncl
  exact WeightedSemigroupAlgebra.continuous_incl _ _ zero_le_one _

/-- `iterStepIncl` has dense range in $\ell^1(S, \widetilde{\omega}_{k+1})$. -/
theorem denseRange_iterStepIncl (hω : IsSemigroupWeight ω) (k : ℕ) :
    DenseRange (iterStepIncl (𝕜 := 𝕜) hω k) := by
  unfold iterStepIncl
  exact WeightedSemigroupAlgebra.denseRange_incl _ _ zero_le_one _

/-- For `1 ≤ k`, canonical inclusion $\ell^1(S, \widetilde{\omega}_{k-1}) \hookrightarrow
\ell^1(S, \widetilde{\omega}_k)$ matching the source indexing for `k ≥ 1`. -/
def iterPrevIncl (hω : IsSemigroupWeight ω) {k : ℕ} (hk : 1 ≤ k) :
    WeightedSemigroupAlgebra 𝕜 (iterWeight ω (k - 1))
        (iterWeight_isSemigroupWeight hω (k - 1)) →ₙₐ[𝕜]
      WeightedSemigroupAlgebra 𝕜 (iterWeight ω k) (iterWeight_isSemigroupWeight hω k) :=
  WeightedSemigroupAlgebra.incl
    (iterWeight_isSemigroupWeight hω (k - 1))
    (iterWeight_isSemigroupWeight hω k)
    zero_le_one
    fun s ↦ by
      simpa only [one_mul, Nat.sub_add_cancel hk] using iterWeight_succ_le hω (k - 1) s

/-- Coordinate evaluation of `iterPrevIncl`. -/
@[simp]
theorem ofConv_iterPrevIncl_apply (hω : IsSemigroupWeight ω) {k : ℕ} (hk : 1 ≤ k)
    (a : WeightedSemigroupAlgebra 𝕜 (iterWeight ω (k - 1))
      (iterWeight_isSemigroupWeight hω (k - 1)))
    (s : S) :
    (iterPrevIncl (𝕜 := 𝕜) hω hk a).ofConv s = a.ofConv s := by
  unfold iterPrevIncl
  exact WeightedSemigroupAlgebra.ofConv_incl_apply _ _ zero_le_one _ a s

/-- `iterPrevIncl` is injective. -/
theorem iterPrevIncl_injective (hω : IsSemigroupWeight ω) {k : ℕ} (hk : 1 ≤ k) :
    Function.Injective (iterPrevIncl (𝕜 := 𝕜) hω hk) := by
  unfold iterPrevIncl
  exact WeightedSemigroupAlgebra.incl_injective _ _ zero_le_one _

/-- Canonical continuous non-unital algebra inclusion
$\ell^1(S, \omega) \hookrightarrow \ell^1(S, \widetilde{\omega}_k)$. -/
def iterIncl (hω : IsSemigroupWeight ω) (k : ℕ) :
    WeightedSemigroupAlgebra 𝕜 ω hω →ₙₐ[𝕜]
      WeightedSemigroupAlgebra 𝕜 (iterWeight ω k) (iterWeight_isSemigroupWeight hω k) :=
  WeightedSemigroupAlgebra.incl
    hω
    (iterWeight_isSemigroupWeight hω k)
    zero_le_one
    fun s ↦ by simpa only [one_mul] using iterWeight_le hω k s

/-- Coordinate evaluation of `iterIncl`. -/
@[simp]
theorem ofConv_iterIncl_apply (hω : IsSemigroupWeight ω) (k : ℕ)
    (a : WeightedSemigroupAlgebra 𝕜 ω hω) (s : S) :
    (iterIncl (𝕜 := 𝕜) hω k a).ofConv s = a.ofConv s := by
  unfold iterIncl
  exact WeightedSemigroupAlgebra.ofConv_incl_apply _ _ zero_le_one _ a s

/-- `iterIncl` sends point masses to point masses. -/
@[simp]
theorem iterIncl_single (hω : IsSemigroupWeight ω) (k : ℕ) (s : S) (c : 𝕜) :
    iterIncl (𝕜 := 𝕜) hω k (WeightedSemigroupAlgebra.single s c) =
      WeightedSemigroupAlgebra.single s c := by
  unfold iterIncl
  exact WeightedSemigroupAlgebra.incl_single _ _ zero_le_one _ s c

/-- At `k = 0`, `iterIncl hω 0` is the identity map. -/
@[simp]
theorem iterIncl_zero (hω : IsSemigroupWeight ω) (a : WeightedSemigroupAlgebra 𝕜 ω hω) :
    iterIncl (𝕜 := 𝕜) hω 0 a = a := by
  ext s
  exact ofConv_iterIncl_apply hω 0 a s

/-- `iterStepIncl` followed after `iterIncl` equals `iterIncl` at `k + 1`. -/
@[simp]
theorem iterStepIncl_apply_iterIncl (hω : IsSemigroupWeight ω) (k : ℕ)
    (a : WeightedSemigroupAlgebra 𝕜 ω hω) :
    iterStepIncl (𝕜 := 𝕜) hω k (iterIncl hω k a) = iterIncl hω (k + 1) a := by
  ext s
  rw [ofConv_iterStepIncl_apply, ofConv_iterIncl_apply, ofConv_iterIncl_apply]

/-- `iterIncl` is injective. -/
theorem iterIncl_injective (hω : IsSemigroupWeight ω) (k : ℕ) :
    Function.Injective (iterIncl (𝕜 := 𝕜) hω k) := by
  unfold iterIncl
  exact WeightedSemigroupAlgebra.incl_injective _ _ zero_le_one _

/-- Norm bound `‖iterIncl hω k a‖ ≤ ‖a‖`. -/
theorem norm_iterIncl_le (hω : IsSemigroupWeight ω) (k : ℕ)
    (a : WeightedSemigroupAlgebra 𝕜 ω hω) :
    ‖iterIncl (𝕜 := 𝕜) hω k a‖ ≤ ‖a‖ := by
  unfold iterIncl
  simpa only [one_mul] using WeightedSemigroupAlgebra.norm_incl_le
    hω (iterWeight_isSemigroupWeight hω k) zero_le_one
    (fun s ↦ by simpa only [one_mul] using iterWeight_le hω k s) a

/-- `iterIncl` is continuous. -/
theorem continuous_iterIncl (hω : IsSemigroupWeight ω) (k : ℕ) :
    Continuous (iterIncl (𝕜 := 𝕜) hω k) := by
  unfold iterIncl
  exact WeightedSemigroupAlgebra.continuous_incl _ _ zero_le_one _

/-- `iterIncl` has dense range in $\ell^1(S, \widetilde{\omega}_k)$. -/
theorem denseRange_iterIncl (hω : IsSemigroupWeight ω) (k : ℕ) :
    DenseRange (iterIncl (𝕜 := 𝕜) hω k) := by
  unfold iterIncl
  exact WeightedSemigroupAlgebra.denseRange_incl _ _ zero_le_one _

/-- The weighted norm $\|\cdot\|_{\widetilde{\omega}_k}$ pulled back to
$\ell^1(S, \omega)$, bundled as a `Seminorm` whose value at `a` is `‖iterIncl hω k a‖`. -/
def iterSeminorm (hω : IsSemigroupWeight ω) (k : ℕ) :
    Seminorm 𝕜 (WeightedSemigroupAlgebra 𝕜 ω hω) where
  toFun a := ‖iterIncl (𝕜 := 𝕜) hω k a‖
  map_zero' := by simp
  add_le' a b := by simpa only [map_add] using norm_add_le (iterIncl hω k a) (iterIncl hω k b)
  neg' a := by simp
  smul' c a := by simp [norm_smul]

/-- Evaluation formula for `iterSeminorm`. -/
@[simp]
theorem iterSeminorm_apply (hω : IsSemigroupWeight ω) (k : ℕ)
    (a : WeightedSemigroupAlgebra 𝕜 ω hω) :
    iterSeminorm (𝕜 := 𝕜) hω k a = ‖iterIncl hω k a‖ := by
  unfold iterSeminorm
  rfl

/-- `iterSeminorm hω k` is definite (a genuine norm on $\ell^1(S, \omega)$). -/
theorem iterSeminorm_eq_zero_iff (hω : IsSemigroupWeight ω) (k : ℕ)
    (a : WeightedSemigroupAlgebra 𝕜 ω hω) :
    iterSeminorm (𝕜 := 𝕜) hω k a = 0 ↔ a = 0 := by
  rw [iterSeminorm_apply, norm_eq_zero, ← map_zero (iterIncl (𝕜 := 𝕜) hω k),
    (iterIncl_injective hω k).eq_iff]

/-- Submultiplicativity: `iterSeminorm hω k` is an algebra norm on $\ell^1(S, \omega)$. -/
theorem iterSeminorm_mul_le (hω : IsSemigroupWeight ω) (k : ℕ)
    (a b : WeightedSemigroupAlgebra 𝕜 ω hω) :
    iterSeminorm (𝕜 := 𝕜) hω k (a * b) ≤
      iterSeminorm (𝕜 := 𝕜) hω k a * iterSeminorm (𝕜 := 𝕜) hω k b := by
  rw [iterSeminorm_apply, iterSeminorm_apply, iterSeminorm_apply, map_mul]
  exact norm_mul_le _ _

/-- The algebra norm `iterSeminorm hω k` is dominated by the ambient norm `‖·‖` on
$\ell^1(S, \omega)$. -/
theorem iterSeminorm_le_norm (hω : IsSemigroupWeight ω) (k : ℕ)
    (a : WeightedSemigroupAlgebra 𝕜 ω hω) :
    iterSeminorm (𝕜 := 𝕜) hω k a ≤ ‖a‖ := by
  rw [iterSeminorm_apply]
  exact norm_iterIncl_le hω k a

/-- Value of `iterSeminorm hω k` on a point mass `single s c`. -/
theorem iterSeminorm_single (hω : IsSemigroupWeight ω) (k : ℕ) (s : S) (c : 𝕜) :
    iterSeminorm (𝕜 := 𝕜) hω k (WeightedSemigroupAlgebra.single s c) =
      iterWeight ω k s * ‖c‖ := by
  rw [iterSeminorm_apply, iterIncl_single, WeightedSemigroupAlgebra.norm_single]

end AlgebraInclusions

/-! ### Proposition 2.2(v): Equality of spectral limits -/

section SpectralLimit

/-- Positive integer powers $s^n$ ($n \in \mathbb{N}_+$) in an arbitrary multiplicative type `S`.
-/
@[expose] def semigroupPow {S : Type*} [Mul S] (s : S) (n : ℕ+) : S :=
  Nat.rec s (fun _ r ↦ r * s) (n.val - 1)

/-- The `1`-st semigroup power of `s` is `s`. -/
@[simp]
theorem semigroupPow_one {S : Type*} [Mul S] (s : S) : semigroupPow s 1 = s :=
  rfl

/-- Successor formula `semigroupPow s (n + 1) = semigroupPow s n * s`. -/
@[simp]
theorem semigroupPow_succ {S : Type*} [Mul S] (s : S) (n : ℕ+) :
    semigroupPow s (n + 1) = semigroupPow s n * s := by
  unfold semigroupPow
  have hn : (n + 1 : ℕ+).val - 1 = (n.val - 1) + 1 := by
    rw [PNat.add_coe, PNat.one_coe, Nat.add_sub_cancel]
    exact (Nat.sub_add_cancel n.pos).symm
  rw [hn]

/-- Additivity of exponents `semigroupPow s (a + b) = semigroupPow s a * semigroupPow s b`
for any semigroup `S`. -/
theorem semigroupPow_add {S : Type*} [Semigroup S] (s : S) (a b : ℕ+) :
    semigroupPow s (a + b) = semigroupPow s a * semigroupPow s b := by
  induction b using PNat.recOn with
  | one => exact semigroupPow_succ s a
  | succ b ih =>
    rw [← add_assoc, semigroupPow_succ, ih, semigroupPow_succ, mul_assoc]

private def powWeightSeq {S : Type*} [Mul S] (ω : S → ℝ) (s : S) : ℕ → ℝ
  | 0 => 1
  | n + 1 => ω (semigroupPow s ⟨n + 1, Nat.succ_pos n⟩)

private theorem powWeightSeq_pnat {S : Type*} [Mul S] (ω : S → ℝ) (s : S) (n : ℕ+) :
    powWeightSeq ω s (n : ℕ) = ω (semigroupPow s n) := by
  have hn : (n : ℕ) = (n.val - 1) + 1 := (Nat.sub_add_cancel n.pos).symm
  have hsub : (⟨(n.val - 1) + 1, Nat.succ_pos _⟩ : ℕ+) = n := PNat.coe_inj.mp hn.symm
  calc powWeightSeq ω s (n : ℕ)
      = powWeightSeq ω s ((n.val - 1) + 1) := congrArg (powWeightSeq ω s) hn
    _ = ω (semigroupPow s ⟨(n.val - 1) + 1, Nat.succ_pos _⟩) := rfl
    _ = ω (semigroupPow s n) := by rw [hsub]

private theorem powWeightSeq_nonneg {S : Type*} [Mul S] {ω : S → ℝ} (hω : IsSemigroupWeight ω)
    (s : S) (n : ℕ) : 0 ≤ powWeightSeq ω s n := by
  cases n with
  | zero => exact zero_le_one
  | succ n => exact (hω.pos _).le

private theorem powWeightSeq_submultiplicative {S : Type*} [Semigroup S] {ω : S → ℝ}
    (hω : IsSemigroupWeight ω) (s : S) : Submultiplicative (powWeightSeq ω s) := by
  intro m n
  cases m with
  | zero => simp [powWeightSeq]
  | succ m =>
    cases n with
    | zero => simp [powWeightSeq]
    | succ n =>
      let a : ℕ+ := ⟨m + 1, Nat.succ_pos m⟩
      let b : ℕ+ := ⟨n + 1, Nat.succ_pos n⟩
      have hm : m + 1 = (a : ℕ) := rfl
      have hn : n + 1 = (b : ℕ) := rfl
      have hmn : m + 1 + (n + 1) = ((a + b : ℕ+) : ℕ) := rfl
      rw [hmn, powWeightSeq_pnat, semigroupPow_add]
      exact (hω.mul_le _ _).trans_eq (by
        rw [← powWeightSeq_pnat ω s a, ← powWeightSeq_pnat ω s b, ← hm, ← hn])

private theorem tendsto_pnat_coe : Tendsto (fun n : ℕ+ ↦ (n : ℕ)) atTop atTop :=
  tendsto_atTop_atTop.2 fun b ↦
    ⟨⟨max b 1, lt_of_lt_of_le Nat.zero_lt_one (le_max_right b 1)⟩,
      fun _ hn ↦ (le_max_left b 1).trans hn⟩

/-- Fekete limit $\lim_{n \to \infty} \omega(s^n)^{1/n}$ for a semigroup weight `ω` on a
semigroup `S` and element `s : S`. -/
def spectralLimit {S : Type*} [Semigroup S] {ω : S → ℝ} (hω : IsSemigroupWeight ω)
    (s : S) : ℝ :=
  (powWeightSeq_submultiplicative hω s).lim

/-- Convergence $\lim_{n \to \infty} \omega(s^n)^{1/n} = \mathrm{spectralLimit}\; h\omega\; s$. -/
theorem tendsto_rpow_spectralLimit {S : Type*} [Semigroup S] {ω : S → ℝ}
    (hω : IsSemigroupWeight ω) (s : S) :
    Tendsto (fun n : ℕ+ ↦ ω (semigroupPow s n) ^ (1 / ((n : ℕ) : ℝ))) atTop
      (𝓝 (spectralLimit hω s)) := by
  unfold spectralLimit
  have ht := ((powWeightSeq_submultiplicative hω s).tendsto_lim
    (powWeightSeq_nonneg hω s)).comp tendsto_pnat_coe
  refine ht.congr fun n ↦ ?_
  dsimp only [Function.comp_def]
  rw [powWeightSeq_pnat ω s n, one_div]

/-- Nonnegativity of `spectralLimit hω s`. -/
theorem spectralLimit_nonneg {S : Type*} [Semigroup S] {ω : S → ℝ} (hω : IsSemigroupWeight ω)
    (s : S) : 0 ≤ spectralLimit hω s :=
  ge_of_tendsto (tendsto_rpow_spectralLimit hω s)
    (Eventually.of_forall fun _ ↦ Real.rpow_nonneg (hω.pos _).le _)

/-- Convergence $\lim_{n \to \infty} \widetilde{\omega}_k(s^n)^{1/n}$ to the `k`-th spectral limit.
-/
theorem tendsto_iterWeight_rpow_spectralLimit {S : Type*} [Semigroup S] {ω : S → ℝ}
    (hω : IsSemigroupWeight ω) (k : ℕ) (s : S) :
    Tendsto (fun n : ℕ+ ↦ iterWeight ω k (semigroupPow s n) ^ (1 / ((n : ℕ) : ℝ))) atTop
      (𝓝 (spectralLimit (iterWeight_isSemigroupWeight hω k) s)) :=
  tendsto_rpow_spectralLimit (iterWeight_isSemigroupWeight hω k) s

private theorem spectralLimit_nextWeight_eq {S : Type*} [Semigroup S] {ω : S → ℝ}
    (hω : IsSemigroupWeight ω) (s : S) :
    spectralLimit (nextWeight_isSemigroupWeight hω) s = spectralLimit hω s := by
  let hω1 := nextWeight_isSemigroupWeight hω
  let ρ := spectralLimit hω s
  let ρ₁ := spectralLimit hω1 s
  have hle : ρ₁ ≤ ρ := by
    refine le_of_tendsto_of_tendsto (tendsto_rpow_spectralLimit hω1 s)
      (tendsto_rpow_spectralLimit hω s) (Eventually.of_forall fun n ↦ ?_)
    exact Real.rpow_le_rpow (hω1.pos _).le (nextWeight_le hω _) (by positivity)
  refine le_antisymm hle ?_
  by_contra hlt
  rw [not_le] at hlt
  let δ : ℝ := (ρ₁ + ρ) / 2
  have hρ₁_nn : 0 ≤ ρ₁ := spectralLimit_nonneg hω1 s
  have hδ_pos : 0 < δ := by
    have hρ_pos : 0 < ρ := lt_of_le_of_lt hρ₁_nn hlt
    exact div_pos (add_pos_of_nonneg_of_pos hρ₁_nn hρ_pos) zero_lt_two
  have hρ₁_lt_δ : ρ₁ < δ := by dsimp only [δ]; linarith
  have hδ_lt_ρ : δ < ρ := by dsimp only [δ]; linarith
  have hev : ∀ᶠ n : ℕ+ in atTop,
      δ < ω (semigroupPow s n) ^ (1 / ((n : ℕ) : ℝ)) :=
    (tendsto_rpow_spectralLimit hω s).eventually (Ioi_mem_nhds hδ_lt_ρ)
  obtain ⟨N, hN⟩ := eventually_atTop.1 hev
  have hstep : ∀ n ≥ N,
      δ * δ ^ (1 / ((n : ℕ) : ℝ)) ≤
        ω s ^ (1 / ((n : ℕ) : ℝ)) *
          nextWeight ω (semigroupPow s n) ^ (1 / ((n : ℕ) : ℝ)) := by
    intro n hn
    have hn1 : N ≤ n + 1 := hn.trans (Nat.le_succ (n : ℕ))
    have hpow : δ < ω (semigroupPow s (n + 1)) ^ (1 / (((n + 1 : ℕ+) : ℕ) : ℝ)) := hN (n + 1) hn1
    have hn1_pos : (0 : ℝ) < (((n + 1 : ℕ+) : ℕ) : ℝ) := by positivity
    have hpow' : δ ^ (((n + 1 : ℕ+) : ℕ) : ℝ) < ω (semigroupPow s (n + 1)) := by
      have hr := Real.rpow_lt_rpow hδ_pos.le hpow hn1_pos
      rwa [← Real.rpow_mul (hω.pos _).le, one_div_mul_cancel hn1_pos.ne', Real.rpow_one] at hr
    have hnext : ω (semigroupPow s (n + 1)) ≤ ω s * nextWeight ω (semigroupPow s n) := by
      rw [semigroupPow_succ, mul_comm (ω s)]
      exact (div_le_iff₀ (hω.pos s)).mp (div_le_nextWeight hω (semigroupPow s n) s)
    have hcomb : δ ^ (((n : ℕ) : ℝ) + 1) ≤ ω s * nextWeight ω (semigroupPow s n) := by
      have hcast : (((n + 1 : ℕ+) : ℕ) : ℝ) = ((n : ℕ) : ℝ) + 1 := by
        rw [PNat.add_coe, PNat.one_coe, Nat.cast_add, Nat.cast_one]
      rw [← hcast]
      exact hpow'.le.trans hnext
    have hn_pos : (0 : ℝ) < ((n : ℕ) : ℝ) := by positivity
    have hcomb' := Real.rpow_le_rpow (by positivity) hcomb (one_div_nonneg.mpr hn_pos.le)
    have hlhs : (δ ^ (((n : ℕ) : ℝ) + 1)) ^ (1 / ((n : ℕ) : ℝ)) =
        δ * δ ^ (1 / ((n : ℕ) : ℝ)) := by
      rw [Real.rpow_add hδ_pos, Real.rpow_one, Real.mul_rpow (by positivity) hδ_pos.le,
        ← Real.rpow_mul hδ_pos.le, mul_one_div_cancel hn_pos.ne', Real.rpow_one]
    have hrhs : (ω s * nextWeight ω (semigroupPow s n)) ^ (1 / ((n : ℕ) : ℝ)) =
        ω s ^ (1 / ((n : ℕ) : ℝ)) *
          nextWeight ω (semigroupPow s n) ^ (1 / ((n : ℕ) : ℝ)) :=
      Real.mul_rpow (hω.pos s).le (hω1.pos _).le
    rw [hlhs, hrhs] at hcomb'
    exact hcomb'
  have hinv_tendsto : Tendsto (fun n : ℕ+ ↦ 1 / ((n : ℕ) : ℝ)) atTop (𝓝 0) := by
    simpa only [one_div, Function.comp_def] using
      tendsto_inv_atTop_zero.comp (tendsto_natCast_atTop_atTop.comp tendsto_pnat_coe)
  have ht_lhs : Tendsto (fun n : ℕ+ ↦ δ * δ ^ (1 / ((n : ℕ) : ℝ))) atTop (𝓝 δ) := by
    have h1 : Tendsto (fun n : ℕ+ ↦ δ ^ (1 / ((n : ℕ) : ℝ))) atTop (𝓝 (δ ^ (0 : ℝ))) :=
      tendsto_const_nhds.rpow hinv_tendsto (Or.inl hδ_pos.ne')
    simpa only [Real.rpow_zero, mul_one] using tendsto_const_nhds.mul h1
  have ht_rhs : Tendsto
      (fun n : ℕ+ ↦
        ω s ^ (1 / ((n : ℕ) : ℝ)) *
          nextWeight ω (semigroupPow s n) ^ (1 / ((n : ℕ) : ℝ))) atTop (𝓝 ρ₁) := by
    have h1 : Tendsto (fun n : ℕ+ ↦ ω s ^ (1 / ((n : ℕ) : ℝ))) atTop (𝓝 (ω s ^ (0 : ℝ))) :=
      tendsto_const_nhds.rpow hinv_tendsto (Or.inl (hω.pos s).ne')
    simpa only [Real.rpow_zero, one_mul] using h1.mul (tendsto_rpow_spectralLimit hω1 s)
  have hle_lim : δ ≤ ρ₁ :=
    le_of_tendsto_of_tendsto ht_lhs ht_rhs (eventually_atTop.2 ⟨N, hstep⟩)
  linarith

/-- Equality of spectral limits for consecutive iterated weights $\widetilde{\omega}_k$ and
$\widetilde{\omega}_{k+1}$. -/
theorem spectralLimit_iterWeight_succ_eq {S : Type*} [Semigroup S] {ω : S → ℝ}
    (hω : IsSemigroupWeight ω) (k : ℕ) (s : S) :
    spectralLimit (iterWeight_isSemigroupWeight hω (k + 1)) s =
      spectralLimit (iterWeight_isSemigroupWeight hω k) s :=
  spectralLimit_nextWeight_eq (iterWeight_isSemigroupWeight hω k) s

/-- Equivalence of convergence $\lim_{n \to \infty} \widetilde{\omega}_k(s^n)^{1/n} = \rho$ and
$\lim_{n \to \infty} \widetilde{\omega}_{k+1}(s^n)^{1/n} = \rho$. -/
theorem tendsto_iterWeight_succ_iff {S : Type*} [Semigroup S] {ω : S → ℝ}
    (hω : IsSemigroupWeight ω) (k : ℕ) (s : S) (ρ : ℝ) :
    Tendsto (fun n : ℕ+ ↦ iterWeight ω k (semigroupPow s n) ^ (1 / ((n : ℕ) : ℝ))) atTop
        (𝓝 ρ) ↔
      Tendsto (fun n : ℕ+ ↦ iterWeight ω (k + 1) (semigroupPow s n) ^ (1 / ((n : ℕ) : ℝ)))
        atTop (𝓝 ρ) := by
  have hk := tendsto_iterWeight_rpow_spectralLimit hω k s
  have hk1 := tendsto_iterWeight_rpow_spectralLimit hω (k + 1) s
  rw [spectralLimit_iterWeight_succ_eq hω k s] at hk1
  constructor
  · intro h
    rwa [← tendsto_nhds_unique hk h]
  · intro h
    rwa [← tendsto_nhds_unique hk1 h]

end SpectralLimit

end Papers.arxiv_2103_14478
