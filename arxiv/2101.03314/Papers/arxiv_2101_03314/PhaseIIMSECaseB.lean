module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yi Wei, Ming-Min Zhao, Min-Jian Zhao,
   Yunlong Cai, "Channel Estimation for IRS-aided Multiuser Communications with Reduced Error
   Propagation", arXiv:2101.03314 (v1), https://arxiv.org/abs/2101.03314. Original paper
   copyright (c) 2021 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2101_03314.AsymptoticMSE
public import Papers.arxiv_2101_03314.MSEComparison
public import Papers.arxiv_2101_03314.MatrixProbabilityLemmas
public import Papers.arxiv_2101_03314.SystemModel
public import Papers.arxiv_2101_03314.TwoPhaseProtocol
public import Papers.arxiv_2101_03314.TwoPhaseScheduling

import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import TauCeti.LinearAlgebra.Matrix.Rank

/-!
# Phase II ($M < N$) Orthogonal-Training Block Pseudoinverse and Exact Finite-$M$ MSEs

This module formalizes the finite-$M$ orthogonal-training analysis in Section IV-B2 (`\eqref{A-15}`,
`\eqref{A-17}`, `\eqref{A-18}`, `\eqref{eq82}`, `\eqref{L6-13}`, `\eqref{E-3}`) of Yi Wei,
Ming-Min Zhao, Min-Jian Zhao, and Yunlong Cai, *"Channel Estimation for IRS-aided Multiuser
Communications with Reduced Error Propagation"* (`arXiv:2101.03314v1`).

We construct the $(\gamma + 1)$-slot IRS reflection pattern `phaseIIOrthPattern`, prove zero column
sums (`sum_phaseIIOrthPattern_eq_zero`), form the stacked system matrices `phaseIISMatCaseB`
($\mathbf{S}_k$) and `phaseIIQMatCaseB` ($\mathbf{Q}_k^{\mathrm{II}} = [\mathbf{S}_k,
\mathbf{1}_{\gamma+1} \otimes \mathbf{I}_M]$), prove block-orthogonality
`phaseIIQMatCaseB_conjTranspose_mul_self` (`\eqref{1200}`) and the explicit Moore–Penrose
pseudoinverse `pinv_phaseIIQMatCaseB` (`\eqref{A-18}`, `\eqref{eq82}`), and establish that
`phaseIISMatCaseB` has injective `mulVec` on any channel in General Linear Position (witnessed by
`vandermondeChannel M N`). We then prove the signal-plus-error decomposition
`phaseIIEstimatorCaseBOrth_eq_add_error` (`\eqref{A-17}`), the exact finite-$M$ direct-channel MSE
`phaseIIDirectErrorCaseB_expected_norm_sq` (`\eqref{L6-13}`), and the exact finite-$M$
scaling-vector MSE decomposition `phaseIIScalingErrorCaseB_decomp` (`\eqref{E-3}`). The asymptotic
Appendix C $\mathbf{G}_\theta^\dagger$ and Proposition 2 analysis is formalized in
`Papers.«arxiv-2101.03314».PhaseIIMSECaseBAsymp`.

## Main declarations

* `Papers.«arxiv-2101.03314».phaseIIOrthPattern`,
  `Papers.«arxiv-2101.03314».sum_phaseIIOrthPattern_eq_zero`,
  `Papers.«arxiv-2101.03314».sum_phaseIIOrthPattern_mul_star`: $(\gamma + 1)$-slot orthogonal-user
  reflection pattern and its column sum/inner-product identities.
* `Papers.«arxiv-2101.03314».phaseIISMatCaseB`, `Papers.«arxiv-2101.03314».phaseIIQMatCaseB`,
  `Papers.«arxiv-2101.03314».phaseIISMatCaseB_mulVec_injective_of_inGeneralLinearPosition`,
  `Papers.«arxiv-2101.03314».phaseIIQMatCaseB_conjTranspose_mul_self`,
  `Papers.«arxiv-2101.03314».phaseIIQMatCaseBPinv`,
  `Papers.«arxiv-2101.03314».pinv_phaseIIQMatCaseB`,
  `Papers.«arxiv-2101.03314».phaseIIQMatCaseBPinv_mul_conjTranspose`,
  `Papers.«arxiv-2101.03314».phaseIIQMatCaseBPinv_mul_errorMat`: stacked system matrices, GLP
  injectivity witness, block orthogonality (`\eqref{1200}`), and exact Moore–Penrose
  pseudoinverse identities (`\eqref{A-18}`, `\eqref{eq82}`).
 * `Papers.«arxiv-2101.03314».phaseIIReceivedCaseBOrth`,
  `Papers.«arxiv-2101.03314».phaseIIEstimatorCaseBOrth`,
  `Papers.«arxiv-2101.03314».phaseIIEstimatorCaseBOrth_eq_add_error`,
  `Papers.«arxiv-2101.03314».phaseIIDirectErrorCaseB_expected_norm_sq`,
  `Papers.«arxiv-2101.03314».phaseIIDirectErrorCaseB_expected_norm_sq_awgn`, and
  `Papers.«arxiv-2101.03314».phaseIIScalingErrorCaseB_decomp`: orthogonal-training LS estimator
  (`\eqref{A-17}`), exact direct-channel MSE (`\eqref{L6-13}`), concrete proper complex AWGN
  evaluation, and exact scaling-vector MSE decomposition (`\eqref{E-3}`).

## Source correspondence

* Section IV-B2 (`IRS_chaEst9_2.tex`, lines 1114–1269, `arXiv:2101.03314v1`):
  * Reflection pattern (line 1129): `phaseIIOrthPattern`,
    `isValidReflectionCoeff_phaseIIOrthPattern`, `sum_phaseIIOrthPattern_eq_zero`,
    `sum_phaseIIOrthPattern_mul_star`.
  * Stacked system and LS estimator (`\eqref{A-15}`, `\eqref{A-17}`, lines 1140–1173):
    `phaseIISMatCaseB`, `phaseIIQMatCaseB`, `phaseIIReceivedCaseBOrth`,
    `phaseIIReceivedCaseBOrth_eq`, `phaseIIEstimatorCaseBOrth`,
    `phaseIIEstimatorCaseBOrth_eq_add_error`, `phaseIIEstimatorCaseBOrth_noiseless`.
  * Block pseudoinverse and finite-$M$ MSEs (`\eqref{A-18}`, `\eqref{eq82}`, `\eqref{L6-13}`,
    `\eqref{E-3}`, lines 1190–1258): `phaseIIQMatCaseB_conjTranspose_mul_self`,
    `pinv_phaseIIQMatCaseB`, `phaseIIQMatCaseBPinv_mul_conjTranspose`,
    `phaseIIQMatCaseBPinv_mul_errorMat`, `phaseIIDirectErrorCaseB_expected_norm_sq`,
    `phaseIIDirectErrorCaseB_expected_norm_sq_awgn`, `phaseIIScalingErrorCaseB_decomp`.

## Formalization notes

None in the finite-$M$ orthogonal-training block pseudoinverse and MSE identities formalized in
this module (see `Papers.«arxiv-2101.03314».PhaseIIMSECaseBAsymp` for the Appendix C weight
erratum in `\eqref{E-8}` and `\eqref{epsilon}`).
-/

@[expose] public section

noncomputable section

open MeasureTheory ProbabilityTheory
open scoped ComplexOrder Matrix ENNReal

namespace Papers.arxiv_2101_03314

/-! ### Phase II Case M < N: Orthogonal Reflection Pattern and Block Pseudoinverse -/

section PhaseIICaseBOrth

/-- Orthogonal-user Phase II reflection pattern $\theta_{n, t}$ over $\gamma + 1$ time slots
for $M < N$: `1` when $n \in [tM, (t+1)M)$ for $t < \gamma$, `-1` in the final slot
$t = \gamma$, and `0` otherwise. -/
def phaseIIOrthPattern (M N : ℕ) (t : Fin (gammaParam M N + 1)) (n : Fin N) : ℂ :=
  if t.1 < gammaParam M N then
    if n.1 / M = t.1 then 1 else 0
  else -1

/-- Definitional unfolding of `phaseIIOrthPattern`. -/
theorem phaseIIOrthPattern_def (M N : ℕ) (t : Fin (gammaParam M N + 1)) (n : Fin N) :
    phaseIIOrthPattern M N t n =
      if t.1 < gammaParam M N then
        if n.1 / M = t.1 then 1 else 0
      else -1 := rfl

/-- Entrywise evaluation of `phaseIIOrthPattern`. -/
@[simp, grind =]
theorem phaseIIOrthPattern_apply (M N : ℕ) (t : Fin (gammaParam M N + 1)) (n : Fin N) :
    phaseIIOrthPattern M N t n =
      if t.1 < gammaParam M N then
        if n.1 / M = t.1 then 1 else 0
      else -1 := rfl

/-- Every entry of `phaseIIOrthPattern` satisfies `IsValidReflectionCoeff`. -/
theorem isValidReflectionCoeff_phaseIIOrthPattern (M N : ℕ)
    (t : Fin (gammaParam M N + 1)) (n : Fin N) :
    IsValidReflectionCoeff (phaseIIOrthPattern M N t n) := by
  dsimp only [phaseIIOrthPattern]
  split_ifs
  · exact isValidReflectionCoeff_of_norm_eq_one norm_one
  · exact isValidReflectionCoeff_zero
  · exact isValidReflectionCoeff_of_norm_eq_one (by simp)

/-- Division bound `n.1 / M < gammaParam M N` for any `1 ≤ M` and `n : Fin N`. -/
theorem div_lt_gammaParam {M N : ℕ} (hM : 1 ≤ M) (n : Fin N) :
    n.1 / M < gammaParam M N := by
  have h1 : n.1 / M ≤ N / M := Nat.div_le_div_right n.2.le
  rw [gammaParam_eq_one_add_div hM N]
  omega

/-- Each IRS element's reflection coefficients sum to zero across the $\gamma + 1$ slots:
$\sum_{t=0}^{\gamma} \theta_{n, t} = 0$. -/
theorem sum_phaseIIOrthPattern_eq_zero {M N : ℕ} (hM : 1 ≤ M) (n : Fin N) :
    ∑ t : Fin (gammaParam M N + 1), phaseIIOrthPattern M N t n = 0 := by
  rw [Fin.sum_univ_castSucc]
  have hlast : phaseIIOrthPattern M N (Fin.last (gammaParam M N)) n = -1 := by
    simp [phaseIIOrthPattern]
  have hcast :
      (∑ j : Fin (gammaParam M N), phaseIIOrthPattern M N j.castSucc n) = 1 := by
    let j₀ : Fin (gammaParam M N) := ⟨n.1 / M, div_lt_gammaParam hM n⟩
    rw [Finset.sum_eq_single j₀]
    · simp [phaseIIOrthPattern, j₀, j₀.2]
    · intro j _ hj
      have hne : n.1 / M ≠ j.1 := fun heq ↦ hj (Fin.ext heq.symm)
      simp [phaseIIOrthPattern, j.2, hne]
    · intro hm; exact absurd (Finset.mem_univ j₀) hm
  rw [hcast, hlast]
  ring

/-- Inner product of columns $n_1, n_2$ of `phaseIIOrthPattern` across the $\gamma + 1$ slots:
`2` when $\lfloor n_1 / M \rfloor = \lfloor n_2 / M \rfloor$, and `1` otherwise. -/
theorem sum_phaseIIOrthPattern_mul_star {M N : ℕ} (hM : 1 ≤ M) (n₁ n₂ : Fin N) :
    ∑ t : Fin (gammaParam M N + 1),
      star (phaseIIOrthPattern M N t n₁) * phaseIIOrthPattern M N t n₂ =
      if n₁.1 / M = n₂.1 / M then 2 else 1 := by
  rw [Fin.sum_univ_castSucc]
  have hlast : star (phaseIIOrthPattern M N (Fin.last (gammaParam M N)) n₁) *
      phaseIIOrthPattern M N (Fin.last (gammaParam M N)) n₂ = 1 := by
    simp [phaseIIOrthPattern]
  rw [hlast]
  by_cases hdiv : n₁.1 / M = n₂.1 / M
  · simp only [hdiv, ↓reduceIte]
    let j₀ : Fin (gammaParam M N) := ⟨n₂.1 / M, div_lt_gammaParam hM n₂⟩
    have hcast :
        (∑ j : Fin (gammaParam M N),
          star (phaseIIOrthPattern M N j.castSucc n₁) *
            phaseIIOrthPattern M N j.castSucc n₂) = 1 := by
      rw [Finset.sum_eq_single j₀]
      · simp [phaseIIOrthPattern, j₀, j₀.2, hdiv]
      · intro j _ hj
        have hne : n₂.1 / M ≠ j.1 := fun heq ↦ hj (Fin.ext heq.symm)
        simp [phaseIIOrthPattern, j.2, hne]
      · intro hm; exact absurd (Finset.mem_univ j₀) hm
    rw [hcast]
    ring
  · simp only [hdiv, ↓reduceIte]
    have hcast :
        (∑ j : Fin (gammaParam M N),
          star (phaseIIOrthPattern M N j.castSucc n₁) *
            phaseIIOrthPattern M N j.castSucc n₂) = 0 := by
      refine Finset.sum_eq_zero fun j _ ↦ ?_
      by_cases h1 : n₁.1 / M = j.1
      · have h2 : n₂.1 / M ≠ j.1 := fun h2 ↦ hdiv (h1.trans h2.symm)
        simp [phaseIIOrthPattern, j.2, h2]
      · simp [phaseIIOrthPattern, j.2, h1]
    rw [hcast, zero_add]

/-- Squared Euclidean norm of each column of `phaseIIOrthPattern` across the $\gamma + 1$
slots equals `2`. -/
theorem sum_phaseIIOrthPattern_mul_star_self {M N : ℕ} (hM : 1 ≤ M) (n : Fin N) :
    ∑ t : Fin (gammaParam M N + 1),
      star (phaseIIOrthPattern M N t n) * phaseIIOrthPattern M N t n = 2 := by
  rw [sum_phaseIIOrthPattern_mul_star hM n n]
  simp

/-- Stacked reflected-channel block matrix $\mathbf{S}_k = [\mathbf{H}_1
\mathrm{diag}(\boldsymbol{\theta}_0); \dots; \mathbf{H}_1 \mathrm{diag}(\boldsymbol{\theta}_\gamma)]
\in \mathbb{C}^{((\gamma+1)M) \times N}$. -/
def phaseIISMatCaseB {M N : ℕ} (H1 : Matrix (Fin M) (Fin N) ℂ) :
    Matrix (Fin (gammaParam M N + 1) × Fin M) (Fin N) ℂ :=
  Matrix.of fun (tm : Fin (gammaParam M N + 1) × Fin M) (n : Fin N) ↦
    H1 tm.2 n * phaseIIOrthPattern M N tm.1 n

/-- Definitional unfolding of `phaseIISMatCaseB`. -/
theorem phaseIISMatCaseB_def {M N : ℕ} (H1 : Matrix (Fin M) (Fin N) ℂ) :
    phaseIISMatCaseB H1 =
      Matrix.of fun (tm : Fin (gammaParam M N + 1) × Fin M) (n : Fin N) ↦
        H1 tm.2 n * phaseIIOrthPattern M N tm.1 n := rfl

/-- Entrywise evaluation of `phaseIISMatCaseB`. -/
@[simp, grind =]
theorem phaseIISMatCaseB_apply {M N : ℕ} (H1 : Matrix (Fin M) (Fin N) ℂ)
    (t : Fin (gammaParam M N + 1)) (m : Fin M) (n : Fin N) :
    phaseIISMatCaseB H1 (t, m) n = H1 m n * phaseIIOrthPattern M N t n := rfl

/-- Stacked Phase II ($M < N$) system matrix $\mathbf{Q}_k^{\mathrm{II}} = [\mathbf{S}_k,
\mathbf{1}_{\gamma+1} \otimes \mathbf{I}_M] \in \mathbb{C}^{((\gamma+1)M) \times (N + M)}$. -/
def phaseIIQMatCaseB {M N : ℕ} (H1 : Matrix (Fin M) (Fin N) ℂ) :
    Matrix (Fin (gammaParam M N + 1) × Fin M) (Fin N ⊕ Fin M) ℂ :=
  Matrix.of fun (tm : Fin (gammaParam M N + 1) × Fin M) (j : Fin N ⊕ Fin M) ↦
    match j with
    | Sum.inl n => phaseIISMatCaseB H1 tm n
    | Sum.inr m' => (1 : Matrix (Fin M) (Fin M) ℂ) tm.2 m'

/-- Definitional unfolding of `phaseIIQMatCaseB`. -/
theorem phaseIIQMatCaseB_def {M N : ℕ} (H1 : Matrix (Fin M) (Fin N) ℂ) :
    phaseIIQMatCaseB H1 =
      Matrix.of fun (tm : Fin (gammaParam M N + 1) × Fin M) (j : Fin N ⊕ Fin M) ↦
        match j with
        | Sum.inl n => phaseIISMatCaseB H1 tm n
        | Sum.inr m' => (1 : Matrix (Fin M) (Fin M) ℂ) tm.2 m' := rfl

private lemma phaseIIQMatCaseB_apply_inl {M N : ℕ} (H1 : Matrix (Fin M) (Fin N) ℂ)
    (t : Fin (gammaParam M N + 1)) (m : Fin M) (n : Fin N) :
    phaseIIQMatCaseB H1 (t, m) (Sum.inl n) = phaseIISMatCaseB H1 (t, m) n := rfl

private lemma phaseIIQMatCaseB_apply_inr {M N : ℕ} (H1 : Matrix (Fin M) (Fin N) ℂ)
    (t : Fin (gammaParam M N + 1)) (m m' : Fin M) :
    phaseIIQMatCaseB H1 (t, m) (Sum.inr m') = (1 : Matrix (Fin M) (Fin M) ℂ) m m' := rfl

/-- When $1 \le M < N$ and $\mathbf{H}_1$ is in General Linear Position (e.g.
`vandermondeChannel M N`), `phaseIISMatCaseB H1` has injective `mulVec` (full column rank $N$). -/
theorem phaseIISMatCaseB_mulVec_injective_of_inGeneralLinearPosition {M N : ℕ}
    (hM : 1 ≤ M) {H1 : Matrix (Fin M) (Fin N) ℂ}
    (hglp : H1.InGeneralLinearPosition) :
    Function.Injective (phaseIISMatCaseB H1).mulVec := by
  change Function.Injective (phaseIISMatCaseB H1).mulVecLin
  rw [← LinearMap.ker_eq_bot, Submodule.eq_bot_iff]
  intro x hx
  have hx' : phaseIISMatCaseB H1 *ᵥ x = 0 := by
    simpa [Matrix.mulVecLin_apply] using LinearMap.mem_ker.mp hx
  ext n
  rw [Pi.zero_apply]
  let t₀ : Fin (gammaParam M N + 1) :=
    ⟨n.1 / M, Nat.lt_succ_of_lt (div_lt_gammaParam hM n)⟩
  let q : ℕ := n.1 / M
  let k : ℕ := min M (N - q * M)
  have hqM_lt : q * M < N := by
    have hdm := Nat.div_add_mod' n.1 M
    have hmod : n.1 % M < M := Nat.mod_lt n.1 hM
    dsimp only [q]
    omega
  have hk_pos : 1 ≤ k := by
    dsimp only [k]
    omega
  have hk_le_M : k ≤ M := min_le_left M (N - q * M)
  let f : Fin k → Fin N := fun i ↦ ⟨q * M + i.1, by
    have hi : i.1 < k := i.2
    have hle : k ≤ N - q * M := min_le_right M (N - q * M)
    omega⟩
  have hf_inj : Function.Injective f := fun i₁ i₂ h ↦
    Fin.ext (by have := congrArg Fin.val h; dsimp only [f] at this; omega)
  have hsub : (H1.submatrix id f).InGeneralLinearPosition :=
    Matrix.inGeneralLinearPosition_submatrix hglp hf_inj
  have hrank : (H1.submatrix id f).rank = k := by
    rw [Matrix.rank_eq_min_of_inGeneralLinearPosition hsub]
    simp [min_eq_right hk_le_M]
  have hinj_sub : Function.Injective (H1.submatrix id f).mulVec :=
    (Matrix.rank_eq_card_iff_mulVec_injective (H1.submatrix id f)).mp (by simpa using hrank)
  let x_sub : Fin k → ℂ := fun i ↦ x (f i)
  have hmul_zero : H1.submatrix id f *ᵥ x_sub = 0 := by
    ext m
    have hm := congrFun hx' (t₀, m)
    rw [Pi.zero_apply, Matrix.mulVec, dotProduct] at hm ⊢
    rw [← hm]
    symm
    have hfilt :
        (∑ n' : Fin N, phaseIISMatCaseB H1 (t₀, m) n' * x n') =
          ∑ n' ∈ Finset.univ.filter (fun n' : Fin N ↦ n'.1 / M = q),
            H1 m n' * x n' := by
      rw [Finset.sum_filter]
      refine Finset.sum_congr rfl fun n' _ ↦ ?_
      have ht0_lt : t₀.1 < gammaParam M N := div_lt_gammaParam hM n
      simp only [phaseIISMatCaseB_apply, phaseIIOrthPattern_apply, ht0_lt, ↓reduceIte, t₀, q]
      split_ifs <;> ring
    rw [hfilt]
    symm
    refine Finset.sum_bij (fun (i : Fin k) _ ↦ f i)
      (fun i _ ↦ ?_) (fun i₁ _ i₂ _ h ↦ hf_inj h) (fun n' hn' ↦ ?_) (fun _ _ ↦ rfl)
    · simp only [Finset.mem_filter, Finset.mem_univ, true_and, f]
      have hiM : i.1 < M := lt_of_lt_of_le i.2 hk_le_M
      rw [Nat.add_comm, Nat.add_mul_div_right i.1 q hM, Nat.div_eq_of_lt hiM, zero_add]
    · simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hn'
      have hdm := Nat.div_add_mod' n'.1 M
      have hmod : n'.1 % M < M := Nat.mod_lt n'.1 hM
      have hrem_lt : n'.1 % M < k := by
        dsimp only [k]
        rw [hn'] at hdm
        omega
      refine ⟨⟨n'.1 % M, hrem_lt⟩, Finset.mem_univ _, ?_⟩
      ext
      dsimp only [f]
      rw [← hn', hdm]
  have hx_sub_zero : x_sub = 0 := by
    apply hinj_sub
    simpa using hmul_zero
  have hmod : n.1 % M < M := Nat.mod_lt n.1 hM
  have hdm := Nat.div_add_mod' n.1 M
  have hrem_lt : n.1 % M < k := by
    dsimp only [k, q]
    omega
  let i₀ : Fin k := ⟨n.1 % M, hrem_lt⟩
  have hfi0 : f i₀ = n := by
    ext
    dsimp only [f, i₀, q]
    exact hdm
  simpa [x_sub, hfi0] using congrFun hx_sub_zero i₀

/-- Block-orthogonality of $\hat{\mathbf{Q}}_k^{\mathrm{II}} = [\hat{\mathbf{S}}_k,
\mathbf{1}_{\gamma+1} \otimes \mathbf{I}_M]$:
$(\hat{\mathbf{Q}}_k^{\mathrm{II}})^H \hat{\mathbf{Q}}_k^{\mathrm{II}} =
\mathrm{diag}(\hat{\mathbf{S}}_k^H \hat{\mathbf{S}}_k, (\gamma+1)\mathbf{I}_M)$. -/
theorem phaseIIQMatCaseB_conjTranspose_mul_self {M N : ℕ} (hM : 1 ≤ M)
    (H1 : Matrix (Fin M) (Fin N) ℂ) :
    (phaseIIQMatCaseB H1)ᴴ * phaseIIQMatCaseB H1 =
      Matrix.fromBlocks ((phaseIISMatCaseB H1)ᴴ * phaseIISMatCaseB H1) 0 0
        (((gammaParam M N + 1 : ℕ) : ℂ) • (1 : Matrix (Fin M) (Fin M) ℂ)) := by
  ext j₁ j₂
  rw [Matrix.mul_apply, Fintype.sum_prod_type]
  rcases j₁ with n₁ | m₁ <;> rcases j₂ with n₂ | m₂
  · simp [Matrix.conjTranspose_apply, phaseIIQMatCaseB_apply_inl, Matrix.mul_apply,
      Fintype.sum_prod_type]
  · simp only [Matrix.conjTranspose_apply, phaseIIQMatCaseB_apply_inl,
      phaseIIQMatCaseB_apply_inr, phaseIISMatCaseB_apply, star_mul,
      Matrix.fromBlocks_apply₁₂, Matrix.zero_apply]
    have hswap :
        (∑ t : Fin (gammaParam M N + 1), ∑ m : Fin M,
          star (phaseIIOrthPattern M N t n₁) * star (H1 m n₁) *
            (1 : Matrix (Fin M) (Fin M) ℂ) m m₂) =
        ∑ m : Fin M, star (H1 m n₁) * (1 : Matrix (Fin M) (Fin M) ℂ) m m₂ *
          star (∑ t : Fin (gammaParam M N + 1), phaseIIOrthPattern M N t n₁) := by
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun m _ ↦ ?_
      rw [star_sum, Finset.mul_sum]
      refine Finset.sum_congr rfl fun t _ ↦ ?_
      ring
    rw [hswap, sum_phaseIIOrthPattern_eq_zero hM n₁]
    simp
  · simp only [Matrix.conjTranspose_apply, phaseIIQMatCaseB_apply_inl,
      phaseIIQMatCaseB_apply_inr, phaseIISMatCaseB_apply,
      Matrix.fromBlocks_apply₂₁, Matrix.zero_apply]
    have hswap :
        (∑ t : Fin (gammaParam M N + 1), ∑ m : Fin M,
          star ((1 : Matrix (Fin M) (Fin M) ℂ) m m₁) *
            (H1 m n₂ * phaseIIOrthPattern M N t n₂)) =
        ∑ m : Fin M, star ((1 : Matrix (Fin M) (Fin M) ℂ) m m₁) * H1 m n₂ *
          (∑ t : Fin (gammaParam M N + 1), phaseIIOrthPattern M N t n₂) := by
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun m _ ↦ ?_
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun t _ ↦ ?_
      ring
    rw [hswap, sum_phaseIIOrthPattern_eq_zero hM n₂]
    simp
  · simp only [Matrix.conjTranspose_apply, phaseIIQMatCaseB_apply_inr,
      Matrix.fromBlocks_apply₂₂, Matrix.smul_apply, Matrix.one_apply, smul_eq_mul]
    have hm : ∀ _ : Fin (gammaParam M N + 1),
        (∑ m : Fin M,
          star (if m = m₁ then (1 : ℂ) else 0) * (if m = m₂ then (1 : ℂ) else 0)) =
          if m₁ = m₂ then 1 else 0 := by
      intro _
      rw [Finset.sum_eq_single m₁]
      · by_cases h : m₁ = m₂
        · subst h; simp
        · simp [h]
      · intro m _ hm; simp [hm]
      · intro hmem; exact absurd (Finset.mem_univ m₁) hmem
    rw [Finset.sum_congr rfl fun t _ ↦ hm t]
    by_cases h : m₁ = m₂ <;> simp [h]

/-- When $1 \le M$ and `phaseIISMatCaseB H1` has injective `mulVec`, the block system matrix
`phaseIIQMatCaseB H1` also has injective `mulVec`. -/
theorem phaseIIQMatCaseB_mulVec_injective {M N : ℕ} (hM : 1 ≤ M)
    {H1 : Matrix (Fin M) (Fin N) ℂ}
    (hS : Function.Injective (phaseIISMatCaseB H1).mulVec) :
    Function.Injective (phaseIIQMatCaseB H1).mulVec := by
  rw [← Matrix.isUnit_conjTranspose_mul_self_iff_mulVec_injective,
    phaseIIQMatCaseB_conjTranspose_mul_self hM]
  have hS_unit : IsUnit ((phaseIISMatCaseB H1)ᴴ * phaseIISMatCaseB H1) :=
    (Matrix.isUnit_conjTranspose_mul_self_iff_mulVec_injective _).mpr hS
  have hg_ne : (((gammaParam M N + 1 : ℕ) : ℂ)) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hI_unit : IsUnit ((((gammaParam M N + 1 : ℕ) : ℂ)) •
      (1 : Matrix (Fin M) (Fin M) ℂ)) := by
    rw [Matrix.isUnit_iff_isUnit_det, Matrix.det_smul, Matrix.det_one, mul_one]
    exact (IsUnit.mk0 _ hg_ne).pow (Fintype.card (Fin M))
  have h0 : (0 : Matrix (Fin M) (Fin N) ℂ) *
      ((phaseIISMatCaseB H1)ᴴ * phaseIISMatCaseB H1)⁻¹ *
      (0 : Matrix (Fin N) (Fin M) ℂ) = 0 := by simp
  have hschur : IsUnit ((((gammaParam M N + 1 : ℕ) : ℂ)) •
      (1 : Matrix (Fin M) (Fin M) ℂ) -
      (0 : Matrix (Fin M) (Fin N) ℂ) *
        ((phaseIISMatCaseB H1)ᴴ * phaseIISMatCaseB H1)⁻¹ *
        (0 : Matrix (Fin N) (Fin M) ℂ)) := by
    rwa [h0, sub_zero]
  exact (inv_fromBlocks_of_isUnit hS_unit hschur).1

/-- Explicit Moore–Penrose block pseudoinverse of $\hat{\mathbf{Q}}_k^{\mathrm{II}} =
[\hat{\mathbf{S}}_k, \mathbf{1}_{\gamma+1} \otimes \mathbf{I}_M]$:
$(\hat{\mathbf{Q}}_k^{\mathrm{II}})^\dagger = [\hat{\mathbf{S}}_k^\dagger;
\frac{1}{\gamma+1}(\mathbf{1}_{\gamma+1}^T \otimes \mathbf{I}_M)]$. -/
def phaseIIQMatCaseBPinv {M N : ℕ} (H1_hat : Matrix (Fin M) (Fin N) ℂ) :
    Matrix (Fin N ⊕ Fin M) (Fin (gammaParam M N + 1) × Fin M) ℂ :=
  Matrix.of fun (j : Fin N ⊕ Fin M) (tm : Fin (gammaParam M N + 1) × Fin M) ↦
    match j with
    | Sum.inl n => (phaseIISMatCaseB H1_hat).pinv n tm
    | Sum.inr m' =>
      (((gammaParam M N + 1 : ℕ) : ℂ)⁻¹) * (1 : Matrix (Fin M) (Fin M) ℂ) m' tm.2

/-- Definitional unfolding of `phaseIIQMatCaseBPinv`. -/
theorem phaseIIQMatCaseBPinv_def {M N : ℕ} (H1_hat : Matrix (Fin M) (Fin N) ℂ) :
    phaseIIQMatCaseBPinv H1_hat =
      Matrix.of fun (j : Fin N ⊕ Fin M) (tm : Fin (gammaParam M N + 1) × Fin M) ↦
        match j with
        | Sum.inl n => (phaseIISMatCaseB H1_hat).pinv n tm
        | Sum.inr m' =>
          (((gammaParam M N + 1 : ℕ) : ℂ)⁻¹) * (1 : Matrix (Fin M) (Fin M) ℂ) m' tm.2 := rfl

/-- Explicit Moore–Penrose pseudoinverse formula $(\hat{\mathbf{Q}}_k^{\mathrm{II}})^\dagger =
\mathrm{phaseIIQMatCaseBPinv}(\hat{\mathbf{H}}_1)$ when $1 \le M$ and $\hat{\mathbf{S}}_k$
has injective `mulVec`. -/
theorem pinv_phaseIIQMatCaseB {M N : ℕ} (hM : 1 ≤ M)
    {H1_hat : Matrix (Fin M) (Fin N) ℂ}
    (hS : Function.Injective (phaseIISMatCaseB H1_hat).mulVec) :
    (phaseIIQMatCaseB H1_hat).pinv = phaseIIQMatCaseBPinv H1_hat := by
  have hQ_inj := phaseIIQMatCaseB_mulVec_injective hM hS
  have hS_unit : IsUnit ((phaseIISMatCaseB H1_hat)ᴴ * phaseIISMatCaseB H1_hat) :=
    (Matrix.isUnit_conjTranspose_mul_self_iff_mulVec_injective _).mpr hS
  have hg_ne : (((gammaParam M N + 1 : ℕ) : ℂ)) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hI_unit : IsUnit ((((gammaParam M N + 1 : ℕ) : ℂ)) •
      (1 : Matrix (Fin M) (Fin M) ℂ)) := by
    rw [Matrix.isUnit_iff_isUnit_det, Matrix.det_smul, Matrix.det_one, mul_one]
    exact (IsUnit.mk0 _ hg_ne).pow (Fintype.card (Fin M))
  rw [Matrix.pinv_eq_of_mulVec_injective hQ_inj,
    phaseIIQMatCaseB_conjTranspose_mul_self hM,
    inv_fromBlocks_zero_offdiag hS_unit hI_unit,
    inv_smul_matrix hg_ne, inv_one]
  rw [phaseIIQMatCaseBPinv_def]
  ext j tm
  rcases j with n | m' <;> rcases tm with ⟨t, m⟩
  · simp only [Matrix.mul_apply, Fintype.sum_sum_type, Matrix.fromBlocks_apply₁₁,
      Matrix.fromBlocks_apply₁₂, Matrix.zero_apply, zero_mul, Finset.sum_const_zero, add_zero,
      Matrix.conjTranspose_apply, Matrix.of_apply]
    simp_rw [phaseIIQMatCaseB_apply_inl]
    have hpinv := congrFun (congrFun (Matrix.pinv_eq_of_mulVec_injective hS) n) (t, m)
    rw [Matrix.mul_apply] at hpinv
    exact hpinv.symm
  · simp only [Matrix.mul_apply, Fintype.sum_sum_type, Matrix.fromBlocks_apply₂₁,
      Matrix.fromBlocks_apply₂₂, Matrix.zero_apply, zero_mul, Finset.sum_const_zero, zero_add,
      Matrix.conjTranspose_apply, Matrix.smul_apply, Matrix.one_apply, smul_eq_mul,
      Matrix.of_apply]
    simp_rw [phaseIIQMatCaseB_apply_inr]
    rw [Finset.sum_eq_single m']
    · by_cases hm : m' = m
      · subst hm; simp
      · simp [hm, Ne.symm hm]
    · intro k _ hk; simp [hk.symm]
    · intro hmem; exact absurd (Finset.mem_univ m') hmem

/-- Block covariance identity:
$(\hat{\mathbf{Q}}_k^{\mathrm{II}})^\dagger ((\hat{\mathbf{Q}}_k^{\mathrm{II}})^\dagger)^H =
\mathrm{diag}((\hat{\mathbf{S}}_k^H \hat{\mathbf{S}}_k)^{-1}, \frac{1}{\gamma+1}\mathbf{I}_M)$. -/
theorem phaseIIQMatCaseBPinv_mul_conjTranspose {M N : ℕ} (hM : 1 ≤ M)
    {H1_hat : Matrix (Fin M) (Fin N) ℂ}
    (hS : Function.Injective (phaseIISMatCaseB H1_hat).mulVec) :
    phaseIIQMatCaseBPinv H1_hat * (phaseIIQMatCaseBPinv H1_hat)ᴴ =
      Matrix.fromBlocks ((phaseIISMatCaseB H1_hat)ᴴ * phaseIISMatCaseB H1_hat)⁻¹ 0 0
        (((((gammaParam M N + 1 : ℕ) : ℝ)⁻¹ : ℝ) : ℂ) • (1 : Matrix (Fin M) (Fin M) ℂ)) := by
  have hS_unit : IsUnit ((phaseIISMatCaseB H1_hat)ᴴ * phaseIISMatCaseB H1_hat) :=
    (Matrix.isUnit_conjTranspose_mul_self_iff_mulVec_injective _).mpr hS
  have hS_det : IsUnit ((phaseIISMatCaseB H1_hat)ᴴ * phaseIISMatCaseB H1_hat).det :=
    (Matrix.isUnit_iff_isUnit_det _).mp hS_unit
  have hherm : ((phaseIISMatCaseB H1_hat)ᴴ * phaseIISMatCaseB H1_hat)⁻¹.IsHermitian :=
    (Matrix.isHermitian_conjTranspose_mul_self (phaseIISMatCaseB H1_hat)).inv
  have hpinv_prod :
      (phaseIISMatCaseB H1_hat).pinv * (phaseIISMatCaseB H1_hat).pinvᴴ =
        ((phaseIISMatCaseB H1_hat)ᴴ * phaseIISMatCaseB H1_hat)⁻¹ := by
    rw [Matrix.pinv_eq_of_mulVec_injective hS, Matrix.conjTranspose_mul,
      Matrix.conjTranspose_conjTranspose, hherm.eq,
      Matrix.mul_assoc (((phaseIISMatCaseB H1_hat)ᴴ * phaseIISMatCaseB H1_hat)⁻¹)
        (phaseIISMatCaseB H1_hat)ᴴ _,
      ← Matrix.mul_assoc (phaseIISMatCaseB H1_hat)ᴴ (phaseIISMatCaseB H1_hat) _,
      ← Matrix.mul_assoc (((phaseIISMatCaseB H1_hat)ᴴ * phaseIISMatCaseB H1_hat)⁻¹)
        ((phaseIISMatCaseB H1_hat)ᴴ * phaseIISMatCaseB H1_hat) _,
      Matrix.nonsing_inv_mul _ hS_det, Matrix.one_mul]
  have hpinv_sum :
      ∀ (n' : Fin N) (m : Fin M),
        (∑ t : Fin (gammaParam M N + 1), (phaseIISMatCaseB H1_hat).pinv n' (t, m)) = 0 := by
    intro n' m
    rw [Matrix.pinv_eq_of_mulVec_injective hS]
    simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, phaseIISMatCaseB_apply, star_mul]
    have hcomm :
        (∑ t : Fin (gammaParam M N + 1),
          ∑ k : Fin N, ((phaseIISMatCaseB H1_hat)ᴴ * phaseIISMatCaseB H1_hat)⁻¹ n' k *
            (star (phaseIIOrthPattern M N t k) * star (H1_hat m k))) =
        ∑ k : Fin N,
          ((phaseIISMatCaseB H1_hat)ᴴ * phaseIISMatCaseB H1_hat)⁻¹ n' k *
            star (H1_hat m k) *
            star (∑ t : Fin (gammaParam M N + 1), phaseIIOrthPattern M N t k) := by
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      rw [star_sum, Finset.mul_sum]
      refine Finset.sum_congr rfl fun t _ ↦ ?_
      ring
    rw [hcomm]
    refine Finset.sum_eq_zero fun k _ ↦ ?_
    rw [sum_phaseIIOrthPattern_eq_zero hM k]
    simp
  have hg_ne : (((gammaParam M N + 1 : ℕ) : ℂ)) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  ext j₁ j₂
  rw [Matrix.mul_apply, Fintype.sum_prod_type]
  rcases j₁ with n₁ | m₁ <;> rcases j₂ with n₂ | m₂
  · simp only [phaseIIQMatCaseBPinv_def, Matrix.of_apply, Matrix.conjTranspose_apply,
      Matrix.fromBlocks_apply₁₁]
    rw [← hpinv_prod, Matrix.mul_apply, Fintype.sum_prod_type]
    rfl
  · simp only [phaseIIQMatCaseBPinv_def, Matrix.of_apply, Matrix.conjTranspose_apply,
      Matrix.fromBlocks_apply₁₂, Matrix.zero_apply, star_mul]
    have hswap :
        (∑ t : Fin (gammaParam M N + 1), ∑ m : Fin M,
          (phaseIISMatCaseB H1_hat).pinv n₁ (t, m) *
            (star ((1 : Matrix (Fin M) (Fin M) ℂ) m₂ m) *
              star (((gammaParam M N + 1 : ℕ) : ℂ)⁻¹))) =
        ∑ m : Fin M,
          star ((1 : Matrix (Fin M) (Fin M) ℂ) m₂ m) *
            star (((gammaParam M N + 1 : ℕ) : ℂ)⁻¹) *
            ∑ t : Fin (gammaParam M N + 1), (phaseIISMatCaseB H1_hat).pinv n₁ (t, m) := by
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun m _ ↦ ?_
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun t _ ↦ ?_
      ring
    rw [hswap]
    simp_rw [hpinv_sum n₁, mul_zero, Finset.sum_const_zero]
  · simp only [phaseIIQMatCaseBPinv_def, Matrix.of_apply, Matrix.conjTranspose_apply,
      Matrix.fromBlocks_apply₂₁, Matrix.zero_apply]
    have hswap :
        (∑ t : Fin (gammaParam M N + 1), ∑ m : Fin M,
          (((gammaParam M N + 1 : ℕ) : ℂ)⁻¹ * (1 : Matrix (Fin M) (Fin M) ℂ) m₁ m) *
            star ((phaseIISMatCaseB H1_hat).pinv n₂ (t, m))) =
        ∑ m : Fin M,
          (((gammaParam M N + 1 : ℕ) : ℂ)⁻¹ * (1 : Matrix (Fin M) (Fin M) ℂ) m₁ m) *
            star (∑ t : Fin (gammaParam M N + 1), (phaseIISMatCaseB H1_hat).pinv n₂ (t, m)) := by
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun m _ ↦ ?_
      rw [star_sum, Finset.mul_sum]
    rw [hswap]
    simp_rw [hpinv_sum n₂, star_zero, mul_zero, Finset.sum_const_zero]
  · simp only [phaseIIQMatCaseBPinv_def, Matrix.of_apply, Matrix.conjTranspose_apply,
      Matrix.fromBlocks_apply₂₂, Matrix.smul_apply, Matrix.one_apply, smul_eq_mul, star_mul]
    have hstar : star (((gammaParam M N + 1 : ℕ) : ℂ)⁻¹) =
        ((gammaParam M N + 1 : ℕ) : ℂ)⁻¹ := by
      simp
    rw [hstar]
    have hm : ∀ _ : Fin (gammaParam M N + 1),
        (∑ m : Fin M,
          ((gammaParam M N + 1 : ℕ) : ℂ)⁻¹ * (if m₁ = m then (1 : ℂ) else 0) *
            (star (if m₂ = m then (1 : ℂ) else 0) *
              ((gammaParam M N + 1 : ℕ) : ℂ)⁻¹)) =
          if m₁ = m₂ then ((gammaParam M N + 1 : ℕ) : ℂ)⁻¹ *
            ((gammaParam M N + 1 : ℕ) : ℂ)⁻¹ else 0 := by
      intro _
      rw [Finset.sum_eq_single m₁]
      · by_cases h : m₁ = m₂
        · subst h; simp
        · simp [h, Ne.symm h]
      · intro m _ hm; simp [hm.symm]
      · intro hmem; exact absurd (Finset.mem_univ m₁) hmem
    rw [Finset.sum_congr rfl fun t _ ↦ hm t]
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    by_cases h : m₁ = m₂
    · subst h
      simp only [↓reduceIte, mul_one]
      push_cast
      field_simp [hg_ne]
    · simp [h]

/-- Error-coupling product identity:
$(\hat{\mathbf{Q}}_k^{\mathrm{II}})^\dagger \Delta\mathbf{S}_k =
[\hat{\mathbf{S}}_k^\dagger \Delta\mathbf{S}_k; \mathbf{0}_{M \times N}]$. -/
theorem phaseIIQMatCaseBPinv_mul_errorMat {M N : ℕ} (hM : 1 ≤ M)
    (H1_hat ΔH1 : Matrix (Fin M) (Fin N) ℂ) :
    phaseIIQMatCaseBPinv H1_hat * phaseIISMatCaseB ΔH1 =
      Matrix.of fun (j : Fin N ⊕ Fin M) (n : Fin N) ↦
        match j with
        | Sum.inl n' => ((phaseIISMatCaseB H1_hat).pinv * phaseIISMatCaseB ΔH1) n' n
        | Sum.inr _ => 0 := by
  ext j n
  rw [Matrix.mul_apply, Fintype.sum_prod_type]
  rcases j with n' | m'
  · simp [phaseIIQMatCaseBPinv_def, Matrix.mul_apply, Fintype.sum_prod_type]
  · simp only [phaseIIQMatCaseBPinv_def, Matrix.of_apply, phaseIISMatCaseB_apply]
    have hswap :
        (∑ t : Fin (gammaParam M N + 1), ∑ m : Fin M,
          ((gammaParam M N + 1 : ℕ) : ℂ)⁻¹ * (1 : Matrix (Fin M) (Fin M) ℂ) m' m *
            (ΔH1 m n * phaseIIOrthPattern M N t n)) =
        ∑ m : Fin M,
          ((gammaParam M N + 1 : ℕ) : ℂ)⁻¹ * (1 : Matrix (Fin M) (Fin M) ℂ) m' m *
            ΔH1 m n * ∑ t : Fin (gammaParam M N + 1), phaseIIOrthPattern M N t n := by
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun m _ ↦ ?_
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun t _ ↦ ?_
      ring
    rw [hswap, sum_phaseIIOrthPattern_eq_zero hM n]
    simp

/-! ### Phase II Case M < N: Received Signal, LS Estimator, and Exact Finite-M MSEs -/

/-- Stacked Phase II ($M < N$) received signal $\mathbf{y}_k^{\mathrm{II}} \in
\mathbb{C}^{(\gamma+1)M}$ for user $u \in \mathrm{Fin}(K - 1)$ under orthogonal training. -/
def phaseIIReceivedCaseBOrth {K M N : ℕ} (hK : 1 ≤ K) (h_d : Fin K → Fin M → ℂ)
    (H : Fin K → Matrix (Fin M) (Fin N) ℂ) (p : ℝ)
    (n_II : (Fin (gammaParam M N + 1) × Fin M) → ℂ)
    (u : Fin (K - 1)) : (Fin (gammaParam M N + 1) × Fin M) → ℂ :=
  phaseIIReceivedVec hK h_d H p (fun u' _ ↦ if u' = u then 1 else 0)
    (phaseIIOrthPattern M N) (fun t m ↦ n_II (t, m))

/-- Definitional unfolding of `phaseIIReceivedCaseBOrth`. -/
theorem phaseIIReceivedCaseBOrth_def {K M N : ℕ} (hK : 1 ≤ K) (h_d : Fin K → Fin M → ℂ)
    (H : Fin K → Matrix (Fin M) (Fin N) ℂ) (p : ℝ)
    (n_II : (Fin (gammaParam M N + 1) × Fin M) → ℂ)
    (u : Fin (K - 1)) :
    phaseIIReceivedCaseBOrth hK h_d H p n_II u =
      phaseIIReceivedVec hK h_d H p (fun u' _ ↦ if u' = u then 1 else 0)
        (phaseIIOrthPattern M N) (fun t m ↦ n_II (t, m)) := rfl

/-- Compact matrix-vector form of the Phase II ($M < N$) orthogonal-training received signal:
$\mathbf{y}_k^{\mathrm{II}} = \sqrt{p}\,\mathbf{Q}_k^{\mathrm{II}}[\boldsymbol{\mu}_k;
\mathbf{h}_{d,k}] + \mathbf{n}_k^{\mathrm{II}}$. -/
theorem phaseIIReceivedCaseBOrth_eq {K M N : ℕ} (hK : 1 ≤ K) (h_d : Fin K → Fin M → ℂ)
    (H : Fin K → Matrix (Fin M) (Fin N) ℂ) (μ : Fin (K - 1) → Fin N → ℂ)
    (u : Fin (K - 1))
    (h_scaled : IsScaledReflectedChannel (H ⟨0, hK⟩) (H ⟨u.1 + 1, by omega⟩) (μ u))
    (p : ℝ) (n_II : (Fin (gammaParam M N + 1) × Fin M) → ℂ) :
    phaseIIReceivedCaseBOrth hK h_d H p n_II u =
      (Real.sqrt p : ℂ) •
        (phaseIIQMatCaseB (H ⟨0, hK⟩) *ᵥ Sum.elim (μ u) (h_d ⟨u.1 + 1, by omega⟩)) +
        n_II := by
  ext ⟨t, m⟩
  simp only [phaseIIReceivedCaseBOrth, phaseIIReceivedVec_apply, receivedSignalCompact_apply,
    Pi.add_apply, Pi.smul_apply, smul_eq_mul]
  congr 1
  have hK_eq : K = (K - 1) + 1 := (Nat.sub_add_cancel hK).symm
  let e : Fin ((K - 1) + 1) ≃ Fin K := finCongr hK_eq.symm
  rw [← Equiv.sum_comp e, Fin.sum_univ_succ]
  have he0 : e 0 = ⟨0, hK⟩ := Fin.ext rfl
  have hesucc : ∀ u' : Fin (K - 1), e u'.succ = ⟨u'.1 + 1, by omega⟩ := fun _ ↦ Fin.ext rfl
  simp only [he0, phaseIIPilotFull_zero, mul_zero, zero_mul, zero_add, hesucc,
    phaseIIPilotFull_succ]
  rw [Finset.sum_eq_single u]
  · simp only [↓reduceIte, mul_one]
    congr 1
    have hH : H ⟨u.1 + 1, by omega⟩ = H ⟨0, hK⟩ * Matrix.diagonal (μ u) := h_scaled
    have hsum1 :
        (∑ n : Fin N, phaseIIQMatCaseB (H ⟨0, hK⟩) (t, m) (Sum.inl n) *
          Sum.elim (μ u) (h_d ⟨u.1 + 1, by omega⟩) (Sum.inl n)) =
        ((H ⟨0, hK⟩ * Matrix.diagonal (phaseIIOrthPattern M N t)) *ᵥ μ u) m := by
      simp only [Matrix.mulVec, dotProduct, Matrix.mul_diagonal, Sum.elim_inl,
        phaseIIQMatCaseB_apply_inl, phaseIISMatCaseB_apply]
    have hsum2 :
        (∑ m' : Fin M, phaseIIQMatCaseB (H ⟨0, hK⟩) (t, m) (Sum.inr m') *
          Sum.elim (μ u) (h_d ⟨u.1 + 1, by omega⟩) (Sum.inr m')) =
        h_d ⟨u.1 + 1, by omega⟩ m := by
      rw [Finset.sum_eq_single m]
      · simp [phaseIIQMatCaseB_apply_inr]
      · intro m' _ hm'; simp [phaseIIQMatCaseB_apply_inr, hm'.symm]
      · intro hmem; exact absurd (Finset.mem_univ m) hmem
    have hrhs :
        (phaseIIQMatCaseB (H ⟨0, hK⟩) *ᵥ Sum.elim (μ u) (h_d ⟨u.1 + 1, by omega⟩)) (t, m) =
        h_d ⟨u.1 + 1, by omega⟩ m +
          ((H ⟨0, hK⟩ * Matrix.diagonal (phaseIIOrthPattern M N t)) *ᵥ μ u) m := by
      rw [Matrix.mulVec, dotProduct, Fintype.sum_sum_type, hsum1, hsum2, add_comm]
    rw [hH, mul_diagonal_mulVec_comm, hrhs]
  · intro u' _ hu'
    simp [hu']
  · intro hmem
    exact absurd (Finset.mem_univ u) hmem

/-- Phase II ($M < N$) orthogonal-training least-squares estimator:
$[\hat{\boldsymbol{\mu}}_k; \hat{\mathbf{h}}_{d,k}] =
\frac{1}{\sqrt{p}} (\hat{\mathbf{Q}}_k^{\mathrm{II}})^\dagger \mathbf{y}_k^{\mathrm{II}}$. -/
def phaseIIEstimatorCaseBOrth {M N : ℕ} (p : ℝ) (H1_hat : Matrix (Fin M) (Fin N) ℂ)
    (y_II : (Fin (gammaParam M N + 1) × Fin M) → ℂ) : (Fin N ⊕ Fin M) → ℂ :=
  ((Real.sqrt p : ℂ)⁻¹) • ((phaseIIQMatCaseB H1_hat).pinv *ᵥ y_II)

/-- Definitional unfolding of `phaseIIEstimatorCaseBOrth`. -/
theorem phaseIIEstimatorCaseBOrth_def {M N : ℕ} (p : ℝ) (H1_hat : Matrix (Fin M) (Fin N) ℂ)
    (y_II : (Fin (gammaParam M N + 1) × Fin M) → ℂ) :
    phaseIIEstimatorCaseBOrth p H1_hat y_II =
      ((Real.sqrt p : ℂ)⁻¹) • ((phaseIIQMatCaseB H1_hat).pinv *ᵥ y_II) := rfl

/-- Scaled multiuser reflected-channel tuple $\mathbf{H}_k = \mathbf{H}_1
\mathrm{diag}(\boldsymbol{\mu}_k)$ across $k \in \mathrm{Fin}\,K$. -/
def phaseIICaseBChannel {K M N : ℕ} (H1 : Matrix (Fin M) (Fin N) ℂ)
    (μ : Fin (K - 1) → Fin N → ℂ) : Fin K → Matrix (Fin M) (Fin N) ℂ :=
  fun k ↦ if hk : k.1 = 0 then H1 else H1 * Matrix.diagonal (μ ⟨k.1 - 1, by omega⟩)

/-- Definitional unfolding of `phaseIICaseBChannel`. -/
theorem phaseIICaseBChannel_def {K M N : ℕ} (H1 : Matrix (Fin M) (Fin N) ℂ)
    (μ : Fin (K - 1) → Fin N → ℂ) :
    phaseIICaseBChannel H1 μ =
      fun k ↦ if hk : k.1 = 0 then H1 else H1 * Matrix.diagonal (μ ⟨k.1 - 1, by omega⟩) := rfl

/-- Exact signal-plus-error decomposition of `phaseIIEstimatorCaseBOrth`:
$[\hat{\boldsymbol{\mu}}_k; \hat{\mathbf{h}}_{d,k}] =
[\boldsymbol{\mu}_k; \mathbf{h}_{d,k}] +
(\hat{\mathbf{Q}}_k^{\mathrm{II}})^\dagger \Delta\mathbf{S}_k \boldsymbol{\mu}_k +
\frac{1}{\sqrt{p}} (\hat{\mathbf{Q}}_k^{\mathrm{II}})^\dagger \mathbf{n}_k^{\mathrm{II}}$
when $\mathbf{H}_1 = \hat{\mathbf{H}}_1 + \Delta\mathbf{H}_1$. -/
theorem phaseIIEstimatorCaseBOrth_eq_add_error {K M N : ℕ} (hK : 1 ≤ K) (hM : 1 ≤ M)
    {p : ℝ} (hp : 0 < p) {H1_hat : Matrix (Fin M) (Fin N) ℂ}
    (hS : Function.Injective (phaseIISMatCaseB H1_hat).mulVec)
    (ΔH1 : Matrix (Fin M) (Fin N) ℂ) (μ : Fin (K - 1) → Fin N → ℂ)
    (h_d : Fin K → Fin M → ℂ) (n_II : (Fin (gammaParam M N + 1) × Fin M) → ℂ)
    (u : Fin (K - 1)) :
    let H := phaseIICaseBChannel (H1_hat + ΔH1) μ
    let y_II := phaseIIReceivedCaseBOrth hK h_d H p n_II u
    phaseIIEstimatorCaseBOrth p H1_hat y_II =
      Sum.elim (μ u) (h_d ⟨u.1 + 1, by omega⟩) +
        (phaseIIQMatCaseB H1_hat).pinv *ᵥ (phaseIISMatCaseB ΔH1 *ᵥ μ u) +
        ((Real.sqrt p : ℂ)⁻¹) • ((phaseIIQMatCaseB H1_hat).pinv *ᵥ n_II) := by
  dsimp only
  have hp_ne : (Real.sqrt p : ℂ) ≠ 0 :=
    Complex.ofReal_ne_zero.mpr (Real.sqrt_pos.mpr hp).ne'
  have hH0 : phaseIICaseBChannel (H1_hat + ΔH1) μ ⟨0, hK⟩ = H1_hat + ΔH1 := by
    simp [phaseIICaseBChannel]
  have hscaled : IsScaledReflectedChannel
      (phaseIICaseBChannel (H1_hat + ΔH1) μ ⟨0, hK⟩)
      (phaseIICaseBChannel (H1_hat + ΔH1) μ ⟨u.1 + 1, by omega⟩) (μ u) := by
    rw [isScaledReflectedChannel_def, hH0]
    simp [phaseIICaseBChannel]
  have hrec := phaseIIReceivedCaseBOrth_eq hK h_d (phaseIICaseBChannel (H1_hat + ΔH1) μ)
    μ u hscaled p n_II
  rw [hH0] at hrec
  have hQ_inj := phaseIIQMatCaseB_mulVec_injective hM hS
  have hQ_pinv : (phaseIIQMatCaseB H1_hat).pinv * phaseIIQMatCaseB H1_hat = 1 := by
    rw [Matrix.pinv_eq_of_mulVec_injective hQ_inj, Matrix.mul_assoc,
      Matrix.nonsing_inv_mul _ ((Matrix.isUnit_iff_isUnit_det _).mp
        ((Matrix.isUnit_conjTranspose_mul_self_iff_mulVec_injective _).mpr hQ_inj))]
  have hsplit :
      phaseIIQMatCaseB (H1_hat + ΔH1) *ᵥ Sum.elim (μ u) (h_d ⟨u.1 + 1, by omega⟩) =
        phaseIIQMatCaseB H1_hat *ᵥ Sum.elim (μ u) (h_d ⟨u.1 + 1, by omega⟩) +
          phaseIISMatCaseB ΔH1 *ᵥ μ u := by
    ext ⟨t, m⟩
    rw [Pi.add_apply, Matrix.mulVec, dotProduct, Fintype.sum_sum_type, Matrix.mulVec, dotProduct,
      Fintype.sum_sum_type, Matrix.mulVec, dotProduct]
    simp only [phaseIIQMatCaseB_apply_inl, phaseIIQMatCaseB_apply_inr, phaseIISMatCaseB_apply,
      Matrix.add_apply, Sum.elim_inl, Sum.elim_inr, add_mul, Finset.sum_add_distrib]
    ring
  rw [phaseIIEstimatorCaseBOrth, hrec, Matrix.mulVec_add, Matrix.mulVec_smul, hsplit,
    Matrix.mulVec_add, smul_add, smul_smul, inv_mul_cancel₀ hp_ne, one_smul,
    Matrix.mulVec_mulVec, hQ_pinv, Matrix.one_mulVec]

/-- In the noiseless case (`ΔH1 = 0`, `n_II = 0`), `phaseIIEstimatorCaseBOrth` recovers both
$\boldsymbol{\mu}_u$ and $\mathbf{h}_{d,u}$ exactly. -/
theorem phaseIIEstimatorCaseBOrth_noiseless {K M N : ℕ} (hK : 1 ≤ K) (hM : 1 ≤ M)
    {p : ℝ} (hp : 0 < p) {H1 : Matrix (Fin M) (Fin N) ℂ}
    (hS : Function.Injective (phaseIISMatCaseB H1).mulVec)
    (μ : Fin (K - 1) → Fin N → ℂ) (h_d : Fin K → Fin M → ℂ) (u : Fin (K - 1)) :
    let H : Fin K → Matrix (Fin M) (Fin N) ℂ := fun k ↦
      if hk : k.1 = 0 then H1 else H1 * Matrix.diagonal (μ ⟨k.1 - 1, by omega⟩)
    phaseIIEstimatorCaseBOrth p H1 (phaseIIReceivedCaseBOrth hK h_d H p 0 u) =
      Sum.elim (μ u) (h_d ⟨u.1 + 1, by omega⟩) := by
  have h := phaseIIEstimatorCaseBOrth_eq_add_error hK hM hp hS 0 μ h_d 0 u
  dsimp only at h
  have hΔ : phaseIISMatCaseB (0 : Matrix (Fin M) (Fin N) ℂ) = 0 := by
    ext ⟨t, m⟩ n
    simp [phaseIISMatCaseB]
  have hH_eq : (fun k : Fin K ↦
      if hk : k.1 = 0 then H1 else H1 * Matrix.diagonal (μ ⟨k.1 - 1, by omega⟩)) =
      phaseIICaseBChannel (H1 + 0) μ := by
    ext k m n
    simp [phaseIICaseBChannel]
  dsimp only
  rw [hH_eq]
  simpa [hΔ] using h

/-- Phase II ($M < N$) direct-channel estimation error $\Delta\mathbf{h}_{d,k} =
\hat{\mathbf{h}}_{d,k} - \mathbf{h}_{d,k} \in \mathbb{C}^M$. -/
def phaseIIDirectErrorCaseB {K M N : ℕ} (hK : 1 ≤ K) (p : ℝ)
    (H1_hat ΔH1 : Matrix (Fin M) (Fin N) ℂ) (μ : Fin (K - 1) → Fin N → ℂ)
    (h_d : Fin K → Fin M → ℂ) (n_II : (Fin (gammaParam M N + 1) × Fin M) → ℂ)
    (u : Fin (K - 1)) : Fin M → ℂ :=
  let H := phaseIICaseBChannel (H1_hat + ΔH1) μ
  let y_II := phaseIIReceivedCaseBOrth hK h_d H p n_II u
  fun m ↦ phaseIIEstimatorCaseBOrth p H1_hat y_II (Sum.inr m) - h_d ⟨u.1 + 1, by omega⟩ m

private lemma phaseIIDirectErrorCaseB_eq_noise {K M N : ℕ} (hK : 1 ≤ K) (hM : 1 ≤ M)
    {p : ℝ} (hp : 0 < p) {H1_hat : Matrix (Fin M) (Fin N) ℂ}
    (hS : Function.Injective (phaseIISMatCaseB H1_hat).mulVec)
    (ΔH1 : Matrix (Fin M) (Fin N) ℂ) (μ : Fin (K - 1) → Fin N → ℂ)
    (h_d : Fin K → Fin M → ℂ) (n_II : (Fin (gammaParam M N + 1) × Fin M) → ℂ)
    (u : Fin (K - 1)) (m : Fin M) :
    phaseIIDirectErrorCaseB hK p H1_hat ΔH1 μ h_d n_II u m =
      (((Real.sqrt p : ℂ) * ((gammaParam M N + 1 : ℕ) : ℂ))⁻¹) *
        ∑ t : Fin (gammaParam M N + 1), n_II (t, m) := by
  dsimp only [phaseIIDirectErrorCaseB]
  rw [phaseIIEstimatorCaseBOrth_eq_add_error hK hM hp hS ΔH1 μ h_d n_II u]
  simp only [Pi.add_apply, Sum.elim_inr, Pi.smul_apply, smul_eq_mul]
  rw [add_assoc (h_d ⟨u.1 + 1, by omega⟩ m), add_sub_cancel_left,
    pinv_phaseIIQMatCaseB hM hS, Matrix.mulVec_mulVec,
    phaseIIQMatCaseBPinv_mul_errorMat hM]
  have herr0 : ((Matrix.of fun (j : Fin N ⊕ Fin M) (n : Fin N) ↦
      match j with
      | Sum.inl n' => ((phaseIISMatCaseB H1_hat).pinv * phaseIISMatCaseB ΔH1) n' n
      | Sum.inr _ => 0) *ᵥ μ u) (Sum.inr m) = 0 := by
    simp [Matrix.mulVec, dotProduct]
  rw [herr0, zero_add]
  rw [Matrix.mulVec, dotProduct, Fintype.sum_prod_type]
  have hterm :
      (∑ t : Fin (gammaParam M N + 1), ∑ m' : Fin M,
        phaseIIQMatCaseBPinv H1_hat (Sum.inr m) (t, m') * n_II (t, m')) =
      ((gammaParam M N + 1 : ℕ) : ℂ)⁻¹ * ∑ t : Fin (gammaParam M N + 1), n_II (t, m) := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun t _ ↦ ?_
    rw [Finset.sum_eq_single m]
    · simp [phaseIIQMatCaseBPinv_def]
    · intro m' _ hm'; simp [phaseIIQMatCaseBPinv_def, hm'.symm]
    · intro hmem; exact absurd (Finset.mem_univ m) hmem
  rw [hterm, mul_inv, mul_assoc]

/-- Exact Phase II Case $M < N$ direct-channel MSE:
$\mathbb{E}[\|\Delta\mathbf{h}_{d,k}\|^2] = \frac{M\sigma^2}{p(\gamma + 1)} =
\mathrm{mseDirectK\_2P\_caseB}(M, N, p, \sigma^2)$. -/
theorem phaseIIDirectErrorCaseB_expected_norm_sq {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {K M N : ℕ} (hK : 1 ≤ K) (hM : 1 ≤ M) {p σSq : ℝ} (hp : 0 < p)
    {H1_hat : Matrix (Fin M) (Fin N) ℂ}
    (hS : Function.Injective (phaseIISMatCaseB H1_hat).mulVec)
    (ΔH1 : Matrix (Fin M) (Fin N) ℂ) (μ : Fin (K - 1) → Fin N → ℂ)
    (h_d : Fin K → Fin M → ℂ)
    {n_II : Ω → (Fin (gammaParam M N + 1) × Fin M) → ℂ}
    (hn : IsWhiteNoiseVec P n_II σSq) (u : Fin (K - 1)) :
    ∫ ω, ∑ m : Fin M,
      ‖phaseIIDirectErrorCaseB hK p H1_hat ΔH1 μ h_d (n_II ω) u m‖ ^ 2 ∂P =
      mseDirectK_2P_caseB M N p σSq := by
  let c : ℂ := ((Real.sqrt p : ℂ) * ((gammaParam M N + 1 : ℕ) : ℂ))⁻¹
  let a : Fin M → (Fin (gammaParam M N + 1) × Fin M) → ℂ :=
    fun m tm ↦ if tm.2 = m then c else 0
  have hlin : ∀ ω m, phaseIIDirectErrorCaseB hK p H1_hat ΔH1 μ h_d (n_II ω) u m =
      ∑ tm : Fin (gammaParam M N + 1) × Fin M, a m tm * n_II ω tm := by
    intro ω m
    rw [phaseIIDirectErrorCaseB_eq_noise hK hM hp hS ΔH1 μ h_d (n_II ω) u m]
    conv_rhs => rw [Fintype.sum_prod_type, Finset.sum_comm]
    rw [Finset.sum_eq_single m]
    · rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun t _ ↦ ?_
      simp [a, c]
    · intro m' _ hm'
      refine Finset.sum_eq_zero fun t _ ↦ ?_
      simp [a, hm']
    · intro hmem; exact absurd (Finset.mem_univ m) hmem
  have hint_prod : ∀ m : Fin M,
      Integrable (fun ω ↦
        (∑ tm : Fin (gammaParam M N + 1) × Fin M, a m tm * n_II ω tm) *
          star (∑ tm : Fin (gammaParam M N + 1) × Fin M, a m tm * n_II ω tm)) P := by
    intro m
    have hexp : ∀ ω,
        (∑ tm : Fin (gammaParam M N + 1) × Fin M, a m tm * n_II ω tm) *
          star (∑ tm : Fin (gammaParam M N + 1) × Fin M, a m tm * n_II ω tm) =
        ∑ tm₁, ∑ tm₂, (a m tm₁ * star (a m tm₂)) * (n_II ω tm₁ * star (n_II ω tm₂)) := by
      intro ω
      rw [star_sum, Finset.sum_mul]
      refine Finset.sum_congr rfl fun tm₁ _ ↦ ?_
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun tm₂ _ ↦ ?_
      rw [star_mul]
      ring
    simp_rw [hexp]
    refine MeasureTheory.integrable_finsetSum Finset.univ fun tm₁ _ ↦ ?_
    exact MeasureTheory.integrable_finsetSum Finset.univ fun tm₂ _ ↦
      (hn.integrable_mul_star tm₁ tm₂).const_mul _
  have hterm : ∀ m : Fin M,
      (fun ω ↦ ‖phaseIIDirectErrorCaseB hK p H1_hat ΔH1 μ h_d (n_II ω) u m‖ ^ 2) =
        fun ω ↦ RCLike.re
          ((∑ tm, a m tm * n_II ω tm) * star (∑ tm, a m tm * n_II ω tm)) := by
    intro m; ext ω
    rw [hlin ω m]
    simp only [RCLike.re_eq_complex_re, Complex.star_def, Complex.mul_conj,
      Complex.ofReal_re, Complex.normSq_eq_norm_sq]
  have hint : ∀ m : Fin M,
      Integrable (fun ω ↦ ‖phaseIIDirectErrorCaseB hK p H1_hat ΔH1 μ h_d (n_II ω) u m‖ ^ 2) P := by
    intro m
    rw [hterm m]
    exact (hint_prod m).re
  rw [MeasureTheory.integral_finsetSum Finset.univ (fun m _ ↦ hint m)]
  have hentry : ∀ m : Fin M,
      ∫ ω, ‖phaseIIDirectErrorCaseB hK p H1_hat ΔH1 μ h_d (n_II ω) u m‖ ^ 2 ∂P =
        σSq / (p * ((gammaParam M N : ℝ) + 1)) := by
    intro m
    rw [hterm m, integral_re (hint_prod m), hn.integral_sum_mul_star_sum (a m) (a m)]
    have hsum_a : (∑ tm : Fin (gammaParam M N + 1) × Fin M, a m tm * star (a m tm)) =
        (c * star c) * ((gammaParam M N + 1 : ℕ) : ℂ) := by
      rw [Fintype.sum_prod_type, Finset.sum_comm, Finset.sum_eq_single m]
      · simp [a, Finset.sum_const, nsmul_eq_mul, mul_comm]
      · intro m' _ hm'
        refine Finset.sum_eq_zero fun t _ ↦ ?_
        simp [a, hm']
      · intro hmem; exact absurd (Finset.mem_univ m) hmem
    rw [hsum_a]
    have hp0 : (p : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hp.ne'
    have hsqrt0 : (Real.sqrt p : ℂ) ≠ 0 :=
      Complex.ofReal_ne_zero.mpr (Real.sqrt_pos.mpr hp).ne'
    have hg0 : ((gammaParam M N : ℂ) + 1) ≠ 0 := by
      exact_mod_cast (by positivity : (0 : ℝ) < (gammaParam M N : ℝ) + 1).ne'
    have hcsq : c * star c = ((p : ℂ) * ((gammaParam M N : ℂ) + 1) *
        ((gammaParam M N : ℂ) + 1))⁻¹ := by
      dsimp only [c]
      push_cast
      have hsqrt : (Real.sqrt p : ℂ) * (Real.sqrt p : ℂ) = (p : ℂ) := by
        exact_mod_cast Real.mul_self_sqrt hp.le
      have hconj : star (((Real.sqrt p : ℂ) * ((gammaParam M N : ℂ) + 1))⁻¹) =
          ((Real.sqrt p : ℂ) * ((gammaParam M N : ℂ) + 1))⁻¹ := by
        simp [Complex.conj_ofReal]
      rw [hconj]
      field_simp [hsqrt0, hg0]
      rw [← hsqrt]
      ring
    rw [hcsq]
    have hval : (σSq : ℂ) * (((p : ℂ) * ((gammaParam M N : ℂ) + 1) *
        ((gammaParam M N : ℂ) + 1))⁻¹ * ((gammaParam M N + 1 : ℕ) : ℂ)) =
        ((σSq / (p * ((gammaParam M N : ℝ) + 1)) : ℝ) : ℂ) := by
      push_cast
      field_simp [hp0, hg0]
    rw [hval, RCLike.re_eq_complex_re, Complex.ofReal_re]
  simp_rw [hentry, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  rw [mseDirectK_2P_caseB_def]
  ring

/-- Concrete proper complex AWGN evaluation of the Phase II ($M < N$) direct-channel MSE over
`Measure.pi (fun _ : Fin (gammaParam M N + 1) ↦ awgnMeasure M σSq)`. -/
theorem phaseIIDirectErrorCaseB_expected_norm_sq_awgn {K M N : ℕ} (hK : 1 ≤ K) (hM : 1 ≤ M)
    {p σSq : ℝ} (hp : 0 < p) (hσ : 0 ≤ σSq) {H1_hat : Matrix (Fin M) (Fin N) ℂ}
    (hS : Function.Injective (phaseIISMatCaseB H1_hat).mulVec)
    (ΔH1 : Matrix (Fin M) (Fin N) ℂ) (μ : Fin (K - 1) → Fin N → ℂ)
    (h_d : Fin K → Fin M → ℂ) (u : Fin (K - 1)) :
    ∫ ω, ∑ m : Fin M,
      ‖phaseIIDirectErrorCaseB hK p H1_hat ΔH1 μ h_d (fun tm ↦ ω tm.1 tm.2) u m‖ ^ 2
      ∂(Measure.pi fun _ : Fin (gammaParam M N + 1) ↦ awgnMeasure M σSq) =
      mseDirectK_2P_caseB M N p σSq :=
  phaseIIDirectErrorCaseB_expected_norm_sq
    (P := Measure.pi fun _ : Fin (gammaParam M N + 1) ↦ awgnMeasure M σSq)
    (n_II := fun ω tm ↦ ω tm.1 tm.2)
    hK hM hp hS ΔH1 μ h_d
    (isWhiteNoiseVec_pi_awgnMeasure (ι := Fin (gammaParam M N + 1)) M hσ) u

/-- Error covariance matrix $\mathbf{R}_{k,b} =
\hat{\mathbf{S}}_k^\dagger \Delta\mathbf{S}_k \boldsymbol{\mu}_k \boldsymbol{\mu}_k^H
\Delta\mathbf{S}_k^H (\hat{\mathbf{S}}_k^\dagger)^H$. -/
def caseBRkB {M N : ℕ} (H1_hat ΔH1 : Matrix (Fin M) (Fin N) ℂ) (μ_u : Fin N → ℂ) :
    Matrix (Fin N) (Fin N) ℂ :=
  (phaseIISMatCaseB H1_hat).pinv * phaseIISMatCaseB ΔH1 *
    Matrix.vecMulVec μ_u (star μ_u) * (phaseIISMatCaseB ΔH1)ᴴ *
    (phaseIISMatCaseB H1_hat).pinvᴴ

/-- Definitional unfolding of `caseBRkB`. -/
theorem caseBRkB_def {M N : ℕ} (H1_hat ΔH1 : Matrix (Fin M) (Fin N) ℂ) (μ_u : Fin N → ℂ) :
    caseBRkB H1_hat ΔH1 μ_u =
      (phaseIISMatCaseB H1_hat).pinv * phaseIISMatCaseB ΔH1 *
        Matrix.vecMulVec μ_u (star μ_u) * (phaseIISMatCaseB ΔH1)ᴴ *
        (phaseIISMatCaseB H1_hat).pinvᴴ := rfl

/-- Phase II ($M < N$) scaling-vector estimation error $\Delta\boldsymbol{\mu}_k =
\hat{\boldsymbol{\mu}}_k - \boldsymbol{\mu}_k \in \mathbb{C}^N$. -/
def phaseIIScalingErrorCaseB {K M N : ℕ} (hK : 1 ≤ K) (p : ℝ)
    (H1_hat ΔH1 : Matrix (Fin M) (Fin N) ℂ) (μ : Fin (K - 1) → Fin N → ℂ)
    (h_d : Fin K → Fin M → ℂ) (n_II : (Fin (gammaParam M N + 1) × Fin M) → ℂ)
    (u : Fin (K - 1)) : Fin N → ℂ :=
  let H := phaseIICaseBChannel (H1_hat + ΔH1) μ
  let y_II := phaseIIReceivedCaseBOrth hK h_d H p n_II u
  fun n ↦ phaseIIEstimatorCaseBOrth p H1_hat y_II (Sum.inl n) - μ u n

private lemma phaseIIScalingErrorCaseB_eq_add {K M N : ℕ} (hK : 1 ≤ K) (hM : 1 ≤ M)
    {p : ℝ} (hp : 0 < p) {H1_hat : Matrix (Fin M) (Fin N) ℂ}
    (hS : Function.Injective (phaseIISMatCaseB H1_hat).mulVec)
    (ΔH1 : Matrix (Fin M) (Fin N) ℂ) (μ : Fin (K - 1) → Fin N → ℂ)
    (h_d : Fin K → Fin M → ℂ) (n_II : (Fin (gammaParam M N + 1) × Fin M) → ℂ)
    (u : Fin (K - 1)) :
    phaseIIScalingErrorCaseB hK p H1_hat ΔH1 μ h_d n_II u =
      (((phaseIISMatCaseB H1_hat).pinv * phaseIISMatCaseB ΔH1) *ᵥ μ u) +
        ((Real.sqrt p : ℂ)⁻¹) • ((phaseIISMatCaseB H1_hat).pinv *ᵥ n_II) := by
  ext n
  dsimp only [phaseIIScalingErrorCaseB]
  rw [phaseIIEstimatorCaseBOrth_eq_add_error hK hM hp hS ΔH1 μ h_d n_II u]
  simp only [Pi.add_apply, Sum.elim_inl, Pi.smul_apply, smul_eq_mul]
  rw [add_assoc (μ u n), add_sub_cancel_left, pinv_phaseIIQMatCaseB hM hS,
    Matrix.mulVec_mulVec, phaseIIQMatCaseBPinv_mul_errorMat hM]
  congr 1

/-- Exact Phase II Case $M < N$ scaling-vector MSE decomposition:
$\mathbb{E}[\|\Delta\boldsymbol{\mu}_k\|^2] =
\frac{\sigma^2}{p} \mathbb{E}[\mathrm{tr}((\hat{\mathbf{S}}_k^H \hat{\mathbf{S}}_k)^{-1})] +
\mathbb{E}[\mathrm{tr}(\hat{\mathbf{S}}_k^\dagger \Delta\mathbf{S}_k \boldsymbol{\mu}_k
\boldsymbol{\mu}_k^H \Delta\mathbf{S}_k^H (\hat{\mathbf{S}}_k^\dagger)^H)]$. -/
theorem phaseIIScalingErrorCaseB_decomp {Ω_H Ω_N : Type*}
    [MeasurableSpace Ω_H] [MeasurableSpace Ω_N]
    {P_H : Measure Ω_H} {P_N : Measure Ω_N}
    [IsProbabilityMeasure P_H] [IsProbabilityMeasure P_N]
    {K M N : ℕ} (hK : 1 ≤ K) (hM : 1 ≤ M) {p σSq : ℝ} (hp : 0 < p)
    {H1_hat ΔH1 : Ω_H → Matrix (Fin M) (Fin N) ℂ}
    {μ : Ω_H → Fin (K - 1) → Fin N → ℂ} {h_d : Ω_H → Fin K → Fin M → ℂ}
    (hS : ∀ᵐ ω₁ ∂P_H, Function.Injective (phaseIISMatCaseB (H1_hat ω₁)).mulVec)
    (hH1_meas : ∀ m n, AEMeasurable (fun ω₁ ↦ H1_hat ω₁ m n) P_H)
    (hΔ_meas : ∀ m n, AEMeasurable (fun ω₁ ↦ ΔH1 ω₁ m n) P_H)
    (u : Fin (K - 1))
    (hμ_meas : ∀ n, AEMeasurable (fun ω₁ ↦ μ ω₁ u n) P_H)
    (h_int_gram : Integrable
      (fun ω₁ ↦ (((phaseIISMatCaseB (H1_hat ω₁))ᴴ * phaseIISMatCaseB (H1_hat ω₁))⁻¹).trace.re)
      P_H)
    (h_int_Rk : Integrable
      (fun ω₁ ↦ (caseBRkB (H1_hat ω₁) (ΔH1 ω₁) (μ ω₁ u)).trace.re) P_H)
    {n_II : Ω_N → (Fin (gammaParam M N + 1) × Fin M) → ℂ}
    (hn : IsWhiteNoiseVec P_N n_II σSq) :
    ∫ ω : Ω_H × Ω_N, ∑ n : Fin N,
      ‖phaseIIScalingErrorCaseB hK p (H1_hat ω.1) (ΔH1 ω.1) (μ ω.1) (h_d ω.1)
        (n_II ω.2) u n‖ ^ 2 ∂(P_H.prod P_N) =
      (σSq / p) *
        ∫ ω₁, (((phaseIISMatCaseB (H1_hat ω₁))ᴴ * phaseIISMatCaseB (H1_hat ω₁))⁻¹).trace.re
          ∂P_H +
      ∫ ω₁, (caseBRkB (H1_hat ω₁) (ΔH1 ω₁) (μ ω₁ u)).trace.re ∂P_H := by
  let L := (gammaParam M N + 1) * M
  let e : Fin (gammaParam M N + 1) × Fin M ≃ Fin L := finProdFinEquiv
  let S_fin : Ω_H → Matrix (Fin L) (Fin N) ℂ :=
    fun ω₁ ↦ (phaseIISMatCaseB (H1_hat ω₁)).submatrix e.symm id
  have hS_fin_inj : ∀ᵐ ω₁ ∂P_H, Function.Injective (S_fin ω₁).mulVec := by
    filter_upwards [hS] with ω₁ hω₁ x₁ x₂ hx
    apply hω₁
    ext tm
    have htm := congrFun hx (e tm)
    simpa [S_fin, Matrix.mulVec, dotProduct, Equiv.sum_comp e.symm] using htm
  have hS_fin_meas : ∀ idx n, AEMeasurable (fun ω₁ ↦ S_fin ω₁ idx n) P_H := by
    intro idx n
    simp only [S_fin, Matrix.submatrix_apply, id_eq]
    exact (hH1_meas (e.symm idx).2 n).mul_const _
  have hS_fin_pinv_meas := aemeasurable_pinv_of_ae_mulVec_injective P_H hS_fin_inj hS_fin_meas
  have hpinv_eq_ae : ∀ᵐ ω₁ ∂P_H, ∀ n tm,
      (phaseIISMatCaseB (H1_hat ω₁)).pinv n tm = (S_fin ω₁).pinv n (e tm) := by
    filter_upwards [hS, hS_fin_inj] with ω₁ hω₁ hfin n tm
    rw [Matrix.pinv_eq_of_mulVec_injective hω₁,
      Matrix.pinv_eq_of_mulVec_injective hfin]
    have hgram : (S_fin ω₁)ᴴ * S_fin ω₁ =
        (phaseIISMatCaseB (H1_hat ω₁))ᴴ * phaseIISMatCaseB (H1_hat ω₁) := by
      ext n₁ n₂
      simp only [S_fin, Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.submatrix_apply,
        id_eq]
      exact Equiv.sum_comp e.symm
        (fun tm ↦ star (phaseIISMatCaseB (H1_hat ω₁) tm n₁) *
          phaseIISMatCaseB (H1_hat ω₁) tm n₂)
    rw [hgram]
    simp [S_fin, Matrix.mul_apply, Matrix.conjTranspose_apply]
  have hSpinv_meas : ∀ n tm,
      AEMeasurable (fun ω₁ ↦ (phaseIISMatCaseB (H1_hat ω₁)).pinv n tm) P_H := by
    intro n tm
    refine (hS_fin_pinv_meas n (e tm)).congr ?_
    filter_upwards [hpinv_eq_ae] with ω₁ hω₁
    exact (hω₁ n tm).symm
  let a : Ω_H → Fin N → ℂ :=
    fun ω₁ ↦ ((phaseIISMatCaseB (H1_hat ω₁)).pinv * phaseIISMatCaseB (ΔH1 ω₁)) *ᵥ μ ω₁ u
  let B : Ω_H → Matrix (Fin N) (Fin L) ℂ :=
    fun ω₁ ↦ ((Real.sqrt p : ℂ)⁻¹) • (S_fin ω₁).pinv
  let w : Ω_N → Fin L → ℂ := fun ω₂ idx ↦ n_II ω₂ (e.symm idx)
  have ha_meas : ∀ n, AEMeasurable (fun ω₁ ↦ a ω₁ n) P_H := by
    intro n
    simp only [a, Matrix.mulVec, dotProduct, Matrix.mul_apply, Fintype.sum_prod_type]
    refine Finset.aemeasurable_fun_sum Finset.univ fun n' _ ↦ ?_
    refine (Finset.aemeasurable_fun_sum Finset.univ fun t _ ↦ ?_).mul (hμ_meas n')
    refine Finset.aemeasurable_fun_sum Finset.univ fun m _ ↦ ?_
    exact (hSpinv_meas n (t, m)).mul ((hΔ_meas m n').mul_const _)
  have hB_meas : ∀ n idx, AEMeasurable (fun ω₁ ↦ B ω₁ n idx) P_H :=
    fun n idx ↦ (hS_fin_pinv_meas n idx).const_mul _
  have ha_norm_eq : ∀ ω₁, ∑ n : Fin N, ‖a ω₁ n‖ ^ 2 =
      (caseBRkB (H1_hat ω₁) (ΔH1 ω₁) (μ ω₁ u)).trace.re := by
    intro ω₁
    rw [sum_norm_sq_mulVec_eq_trace]
    simp only [caseBRkB_def, Matrix.conjTranspose_mul, Matrix.mul_assoc]
  have ha_int_sq : Integrable (fun ω₁ ↦ ∑ n : Fin N, ‖a ω₁ n‖ ^ 2) P_H := by
    simpa only [ha_norm_eq] using h_int_Rk
  have hcsq : ((Real.sqrt p : ℂ)⁻¹) * star ((Real.sqrt p : ℂ)⁻¹) =
      ((p⁻¹ : ℝ) : ℂ) := by
    have hsqrt : (Real.sqrt p : ℂ) * (Real.sqrt p : ℂ) = (p : ℂ) := by
      exact_mod_cast Real.mul_self_sqrt hp.le
    have hconj : star ((Real.sqrt p : ℂ)⁻¹) = (Real.sqrt p : ℂ)⁻¹ := by
      simp [Complex.conj_ofReal]
    rw [hconj, ← mul_inv, hsqrt]
    push_cast
    rfl
  have hB_trace_eq : (fun ω₁ ↦ (B ω₁ * (B ω₁)ᴴ).trace.re) =ᵐ[P_H]
      fun ω₁ ↦ p⁻¹ *
        (((phaseIISMatCaseB (H1_hat ω₁))ᴴ * phaseIISMatCaseB (H1_hat ω₁))⁻¹).trace.re := by
    filter_upwards [hS_fin_inj] with ω₁ hfin
    have hgram : (S_fin ω₁)ᴴ * S_fin ω₁ =
        (phaseIISMatCaseB (H1_hat ω₁))ᴴ * phaseIISMatCaseB (H1_hat ω₁) := by
      ext n₁ n₂
      simp only [S_fin, Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.submatrix_apply,
        id_eq]
      exact Equiv.sum_comp e.symm
        (fun tm ↦ star (phaseIISMatCaseB (H1_hat ω₁) tm n₁) *
          phaseIISMatCaseB (H1_hat ω₁) tm n₂)
    have hBB : B ω₁ * (B ω₁)ᴴ =
        ((p⁻¹ : ℝ) : ℂ) • (((phaseIISMatCaseB (H1_hat ω₁))ᴴ * phaseIISMatCaseB (H1_hat ω₁))⁻¹) := by
      dsimp only [B]
      rw [Matrix.conjTranspose_smul, Matrix.smul_mul, Matrix.mul_smul, smul_smul,
        RCLike.star_def]
      rw [show (starRingEnd ℂ) ((Real.sqrt p : ℂ)⁻¹) = star ((Real.sqrt p : ℂ)⁻¹) from rfl]
      rw [hcsq, pinv_mul_pinv_conjTranspose_of_mulVec_injective hfin, hgram]
    rw [hBB, Matrix.trace_smul, smul_eq_mul, Complex.mul_re, Complex.ofReal_re,
      Complex.ofReal_im, zero_mul, sub_zero]
  have hB_int_sq : Integrable (fun ω₁ ↦ (B ω₁ * (B ω₁)ᴴ).trace.re) P_H :=
    (h_int_gram.const_mul _).congr hB_trace_eq.symm
  have hw_white : IsWhiteNoiseVec P_N w σSq := by
    refine ⟨fun idx ↦ hn.integrable _, fun idx ↦ hn.integral_eq_zero _,
      fun idx₁ idx₂ ↦ hn.integrable_mul_star _ _, fun idx₁ idx₂ ↦ ?_⟩
    rw [hn.integral_mul_star]
    by_cases h : idx₁ = idx₂
    · subst h; simp
    · have hne : e.symm idx₁ ≠ e.symm idx₂ := fun heq ↦ h (e.symm.injective heq)
      simp [h, hne]
  have hS_prod : ∀ᵐ ω : Ω_H × Ω_N ∂(P_H.prod P_N),
      Function.Injective (phaseIISMatCaseB (H1_hat ω.1)).mulVec ∧
        ∀ n tm, (phaseIISMatCaseB (H1_hat ω.1)).pinv n tm = (S_fin ω.1).pinv n (e tm) :=
    MeasureTheory.Measure.quasiMeasurePreserving_fst.tendsto_ae (hS.and hpinv_eq_ae)
  have hsplit : (fun ω : Ω_H × Ω_N ↦ ∑ n : Fin N,
      ‖phaseIIScalingErrorCaseB hK p (H1_hat ω.1) (ΔH1 ω.1) (μ ω.1) (h_d ω.1)
        (n_II ω.2) u n‖ ^ 2) =ᵐ[P_H.prod P_N]
      fun ω ↦ ∑ n : Fin N, ‖a ω.1 n + (B ω.1 *ᵥ w ω.2) n‖ ^ 2 := by
    filter_upwards [hS_prod] with ω ⟨hω, hpinv_ω⟩
    refine Finset.sum_congr rfl fun n _ ↦ ?_
    rw [phaseIIScalingErrorCaseB_eq_add hK hM hp hω (ΔH1 ω.1) (μ ω.1) (h_d ω.1)
      (n_II ω.2) u]
    dsimp only [a, B, w]
    rw [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    congr 2
    rw [Matrix.smul_mulVec, Pi.smul_apply, smul_eq_mul]
    congr 1
    rw [Matrix.mulVec, dotProduct, Matrix.mulVec, dotProduct]
    congr 1
    symm
    calc ∑ i : Fin L, (S_fin ω.1).pinv n i * n_II ω.2 (e.symm i)
        = ∑ i : Fin L,
            (phaseIISMatCaseB (H1_hat ω.1)).pinv n (e.symm i) * n_II ω.2 (e.symm i) := by
          refine Finset.sum_congr rfl fun idx _ ↦ ?_
          rw [hpinv_ω n (e.symm idx), e.apply_symm_apply]
      _ = ∑ tm : Fin (gammaParam M N + 1) × Fin M,
            (phaseIISMatCaseB (H1_hat ω.1)).pinv n tm * n_II ω.2 tm :=
          Equiv.sum_comp e.symm
            (fun tm ↦ (phaseIISMatCaseB (H1_hat ω.1)).pinv n tm * n_II ω.2 tm)
  rw [MeasureTheory.integral_congr_ae hsplit,
    expected_add_mulVec_whiteNoise_norm_sq ha_meas hB_meas ha_int_sq hB_int_sq hw_white,
    MeasureTheory.integral_congr_ae hB_trace_eq]
  simp_rw [ha_norm_eq]
  rw [MeasureTheory.integral_const_mul, ← mul_assoc, div_eq_mul_inv]

end PhaseIICaseBOrth

end Papers.arxiv_2101_03314
